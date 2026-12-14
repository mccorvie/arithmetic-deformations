module

public import Masullo.GeneralBases.Sec6
import Masullo.GeneralBases.Sec6_Imports
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # The GB direct image on the underlying presheaf

We use the formula for the inverse image in GB Definition 6.1.1 as
an explicit equation, since its body is not exposed by Sec6.
-/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris Crystalline
open scoped AlgebraicGeometry Pointwise
attribute [local instance] HasDerivedCategory.standard hasModuleSheafify hasZariskiModuleSheafify
  inverseImage_leftAdjoint ModuleCat.hasLimitsOfSize
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
universe u

/-- A localization of a thickening restricts its closed open to the
basic open of the residue. Adapted from GB Sec6 using Object.principal. -/
public theorem closedOpen_cocontinuous (H : Situation.{u}) :
    (closedOpen H).IsCocontinuous (zariski H) (Opens.grothendieckTopology H.X.carrier) := by
  constructor
  intro T S hS
  rw [Opens.mem_grothendieckTopology] at hS
  rw [zariski, GrothendieckTopology.mem_sInf]
  intro J hJ
  apply hJ T
  intro p
  let π := T.D.augmentation.toRingHom
  have hπ : Function.Surjective (PrimeSpectrum.comap π) := by
    apply (PrimeSpectrum.isHomeomorph_comap π ?_ ?_).surjective
    · intro x
      obtain ⟨y, hy⟩ := T.D.surjective x
      exact ⟨1, Nat.zero_lt_one, y, hy.trans (pow_one x).symm⟩
    · change RingHom.ker T.D.augmentation.toRingHom ≤ nilradical T.D.B
      rw [T.D.ker_eq]
      obtain ⟨n, hn⟩ := T.factorial_bound
      intro x hx
      refine mem_nilradical.mpr ⟨n, ?_⟩
      rw [← T.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx, ← Ideal.mem_bot, ← hn]
      exact Submodule.smul_mem_pointwise_smul _ _ _
        (T.D.B.dividedPowers.dpow_mem_pdFiltration_of_le le_rfl hx)
  obtain ⟨q, rfl⟩ := hπ p
  let x := T.chart.U.2.fromSpec q
  have hx : x ∈ (closedOpen H).obj T := by
    change x ∈ (T.chart.U.1 : Set H.X)
    rw [← T.chart.U.2.range_fromSpec]
    exact Set.mem_range_self q
  obtain ⟨V, a, ha, hxa⟩ := hS x hx
  obtain ⟨v, hv, hxv⟩ := T.chart.U.2.exists_basicOpen_le ⟨x, hxa⟩ hx
  obtain ⟨b, hb⟩ := T.D.surjective v
  obtain ⟨W,f,hf,hr,hl,_⟩ := T.principal b
  have hWV : W.chart.U.1 ≤ V := by
    let := f.ring.toAlgebra
    have hu : IsUnit (f.ring b) := IsLocalization.Away.algebraMap_isUnit b
    have hu' := hu.map W.D.augmentation
    rw [f.aug_comm, hb] at hu'
    have he := H.X.basicOpen_of_isUnit hu'
    rw [Scheme.basicOpen_res] at he
    exact (he.ge.trans inf_le_right).trans hv
  refine ⟨W, f, ?_, hf, ?_⟩
  · exact S.downward_closed ha (homOfLE hWV)
  · rw [hr]
    have hq := SetLike.ext_iff.mp (T.chart.U.2.fromSpec_preimage_basicOpen v) q
    change q ∈ PrimeSpectrum.basicOpen (T.D.augmentation b)
    rw [hb]
    exact hq.mp hxv

private def sheafifiedRestrictionAdjunction {C D A : Type*}
    [Category* C] [Category* D] [Category* A] (G : C ⥤ D)
    (J : GrothendieckTopology C) (J₀ : GrothendieckTopology D)
    [HasWeakSheafify J A] [G.IsCocontinuous J J₀]
    [∀ P : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension P] :
    (sheafToPresheaf J₀ A ⋙ (Functor.whiskeringLeft _ _ _).obj G.op ⋙ presheafToSheaf J A) ⊣
      G.sheafPushforwardCocontinuous A J J₀ :=
  ((G.op.ranAdjunction A).comp (sheafificationAdjunction J A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J₀ A) (Functor.FullyFaithful.id _) (Iso.refl _)
    (G.sheafPushforwardCocontinuousCompSheafToPresheafIso A J J₀).symm

variable (H : Situation.{u})
local notation "JX" => Opens.grothendieckTopology H.X.carrier

/-- The defining equation at GB Sec6, Definition 6.1.1. -/
@[expose] public def InverseFormula : Prop :=
  inverseImage H =
    sheafToPresheaf (JX) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙
      (Functor.whiskeringLeft _ _ _).obj (closedOpen H).op ⋙ presheafToSheaf (zariski H) _

/-- The object formula in GB Sec6 for the inclusion of a nonnegative complex. -/
@[expose] public def PlusFormula : Prop :=
  ∀ K : CochainComplex (Sheaf (JX) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ,
    DerivedCategory.Plus.ι.obj ((toDerivedPlus _).obj K) =
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)

/-- Identify the GB right adjoint on presheaves via its adjunction. -/
public def directImageIso (h : InverseFormula H) :
    let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
    (inverseImage H).rightAdjoint ⋙ sheafToPresheaf (JX) A ≅
      sheafToPresheaf (zariski H) A ⋙ (closedOpen H).op.ran := by
  intro A
  let G := closedOpen H
  have : G.IsCocontinuous (zariski H) (JX) := closedOpen_cocontinuous H
  let adj : inverseImage H ⊣ G.sheafPushforwardCocontinuous A (zariski H) (JX) := by
    rw [show inverseImage H = _ from h]
    exact sheafifiedRestrictionAdjunction G _ _
  exact Functor.isoWhiskerRight
    ((Adjunction.ofIsLeftAdjoint (inverseImage H)).rightAdjointUniq adj) _ ≪≫
    G.sheafPushforwardCocontinuousCompSheafToPresheafIso A (zariski H) (JX)

/-- Sheafification and restriction preserve monomorphisms, hence the
chosen GB direct image carries injectives to injectives. -/
public theorem directImage_injectives (h : InverseFormula H) :
    (inverseImage H).rightAdjoint.PreservesInjectiveObjects := by
  have : PreservesFiniteLimits (inverseImage H) := by
    rw [show inverseImage H = _ from h]
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Adjunction.ofIsLeftAdjoint (inverseImage H))


/-- Direct image by right Kan extension along the closed open.
This computes the right adjoint with an explicit object formula. -/
@[expose] public def closedPush :
    Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⥤
      Sheaf (JX) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) :=
  have := closedOpen_cocontinuous H
  (closedOpen H).sheafPushforwardCocontinuous _ (zariski H) (JX)

/-- The inverse image in this adjunction is the formula of GB Definition 6.1.1. -/
public def closedAdj :
    let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
    (sheafToPresheaf (JX) A ⋙ (Functor.whiskeringLeft _ _ _).obj (closedOpen H).op ⋙
      presheafToSheaf (zariski H) _) ⊣ closedPush H :=
  have := closedOpen_cocontinuous H
  sheafifiedRestrictionAdjunction _ _ _

/-- The explicit direct image is right adjoint. -/
public theorem closedPush_right : (closedPush H).IsRightAdjoint := (closedAdj H).isRightAdjoint

/-- The explicit direct image preserves injectives by exact sheafification. -/
public theorem closedPush_inj : (closedPush H).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (closedAdj H)

/-- Sections of the explicit direct image over all opens at once. -/
public def closedPushIso :
    let A := ModuleCat.{u+1} Γ(H.S.scheme, ⊤)
    closedPush H ⋙ sheafToPresheaf (JX) A ≅
      sheafToPresheaf (zariski H) A ⋙ (closedOpen H).op.ran :=
  have := closedOpen_cocontinuous H
  (closedOpen H).sheafPushforwardCocontinuousCompSheafToPresheafIso _ _ _

end Masullo.ADIV.CoefficientReduction
