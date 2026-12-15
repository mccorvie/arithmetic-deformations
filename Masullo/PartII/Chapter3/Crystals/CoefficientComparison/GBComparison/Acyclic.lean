module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Flasque
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects

/-! # Acyclicity for the large base modules on the Zariski site -/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
universe u
attribute [local instance] ModuleCat.hasLimitsOfSize HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  ModuleCat.forget₂PreservesColimitsOfSize

variable {X : TopCat.{u}} {A : Type u} [CommRing A]
local notation "J" => Opens.grothendieckTopology X
variable [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u+1} A)] [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}]

/-- The underlying abelian sheaf depends additively on the module sheaf. -/
public theorem underlying_additive :
    (sheafCompose (J) (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})).Additive :=
  ⟨by intros; rfl⟩

attribute [local instance] underlying_additive

/-- Forgetting the base module on sheaves is exact, also for coefficients
one universe above the opens. For colimits use coextension from ℤ. -/
public theorem underlying_exact :
    (sheafCompose (J) (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})).PreservesHomology := by
  let U := forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1}
  let S := sheafCompose (J) U
  have : PreservesFiniteLimits (S ⋙ sheafToPresheaf (J) AddCommGrpCat.{u+1}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (J) (ModuleCat.{u+1} A) ⋙
      (Functor.whiskeringRight _ _ _).obj U))
  have : PreservesFiniteLimits S := preservesFiniteLimits_of_reflects_of_preserves _
    (sheafToPresheaf (J) AddCommGrpCat.{u+1})
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{u+1} (Int.castRingHom A)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{u+1} ℤ) AddCommGrpCat.{u+1}))
  have : U.IsLeftAdjoint := adj.isLeftAdjoint
  let e : Sheaf.composeAndSheafify (J) U ≅ S :=
    Functor.isoWhiskerLeft S (asIso (sheafificationAdjunction (J) AddCommGrpCat.{u+1}).counit)
  have : S.IsLeftAdjoint := ((Sheaf.adjunction (J) (Adjunction.ofIsLeftAdjoint U)).ofNatIsoLeft e).isLeftAdjoint
  exact inferInstanceAs S.PreservesHomology

/-- Adapted from the free Yoneda argument on the crystalline site in GB Sec6_Zariski. -/
private theorem injective_restrict_surjective (P : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u+1} A))
    [Injective P] {U V : Opens X} (i : U ⟶ V) [Mono i] : Function.Surjective (P.obj.map i.op) := by
  let q := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u+1} A)
  have : q.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
  have : Injective P.obj := q.injective_obj_of_injective inferInstance
  let M := P.obj.obj (op U)
  let j : Presheaf.freeYoneda U M ⟶ Presheaf.freeYoneda V M := {
    app W := Sigma.map' (fun (g : W.unop ⟶ U) ↦ g ≫ i) (fun _ ↦ 𝟙 M)
    naturality := by
      intros
      apply Sigma.hom_ext
      intro g
      simp [Presheaf.freeYoneda, Category.assoc] }
  have (W : (Opens X)ᵒᵖ) : Mono (j.app W) := MonoCoprod.mono_map'_of_injective
    (fun _ ↦ M) (fun (g : W.unop ⟶ U) ↦ g ≫ i) (fun _ _ h ↦ (cancel_mono i).1 h)
  have : Mono j := NatTrans.mono_of_mono_app _
  let α : Presheaf.freeYoneda U M ⟶ P.obj := Presheaf.freeYonedaHomEquiv.symm (𝟙 M)
  let β := Injective.factorThru α j
  let k := Presheaf.freeYonedaHomEquiv β
  have hk : k ≫ P.obj.map i.op = 𝟙 M := by
    have hj : j ≫ β = α := Injective.comp_factorThru _ _
    change (Sigma.ι (fun _ : V ⟶ V ↦ M) (𝟙 V) ≫ β.app (op V)) ≫ P.obj.map i.op = 𝟙 M
    refine (Category.assoc _ _ _).trans ((Sigma.ι _ (𝟙 V) ≫= (β.naturality i.op).symm).trans ?_)
    let b₀ : (∐ fun _ : U ⟶ V ↦ M) ⟶ M := β.app (op U)
    change Sigma.ι _ (𝟙 V) ≫ Sigma.map' (fun t : V ⟶ V ↦ i ≫ t) (fun _ ↦ 𝟙 M) ≫ b₀ = _
    rw [Sigma.ι_comp_map'_assoc, Category.id_comp, Category.comp_id]
    have e := congrArg (fun n : Presheaf.freeYoneda U M ⟶ P.obj ↦ Presheaf.freeYonedaHomEquiv n) hj
    rw [show Presheaf.freeYonedaHomEquiv α = 𝟙 M from Equiv.apply_symm_apply _ _] at e
    change Sigma.ι _ (𝟙 U) ≫ Sigma.map' (fun t : U ⟶ U ↦ t ≫ i) (fun _ ↦ 𝟙 M) ≫ b₀ = 𝟙 M at e
    simpa only [Sigma.ι_comp_map'_assoc, Category.id_comp] using e
  exact fun x ↦ ⟨k x, congrArg (fun g : M ⟶ M ↦ g x) hk⟩

variable [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u+1} A))]

private theorem acyclicFlasque (M : Sheaf (J) (ModuleCat.{u+1} A))
    (hM : ∀ {U V}, ∀ i : U ⟶ V, Function.Surjective (M.obj.map i)) :
    (sheafToPresheaf (J) (ModuleCat.{u+1} A)).rightAcyclic M := by
  let U := sheafCompose (J) (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})
  have : U.PreservesHomology := underlying_exact
  have := U.preservesFiniteLimits_of_preservesHomology
  have := U.preservesFiniteColimits_of_preservesHomology
  let P := sheafToPresheaf (J) (ModuleCat.{u+1} A)
  let I : ObjectProperty (Sheaf (J) (ModuleCat.{u+1} A)) :=
    fun Y => TopCat.Sheaf.IsFlasque (X := X) (U.obj Y)
  refine Functor.le_rightAcyclic P I ?_ ?_ M ?_
  · intro Y
    obtain ⟨p⟩ := EnoughInjectives.presentation Y
    have := p.injective
    refine ⟨p.J, ⟨fun {W V} i => ?_⟩, p.f, p.mono⟩
    exact (AddCommGrpCat.epi_iff_surjective _).mpr (injective_restrict_surjective p.J i.unop)
  · intro S hS h₁ h₂
    let S' : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u+1} X) := S.map U
    have hS' : S'.ShortExact := hS.map_of_exact U
    have : S'.X₁.IsFlasque := h₁
    have : S'.X₂.IsFlasque := h₂
    refine ⟨flasque_quotient hS', ?_⟩
    have h := ((Functor.preservesFiniteLimits_tfae P).out 2 4 rfl rfl).mpr
      inferInstance S ⟨hS.exact, hS.mono_f⟩
    refine { exact := h.1, mono_f := h.2, epi_g := ?_ }
    apply (NatTrans.epi_iff_epi_app _).mpr
    intro W
    exact (ModuleCat.epi_iff_surjective _).mpr
      ((AddCommGrpCat.epi_iff_surjective _).mp (flasque_epi hS' W.unop))
  · exact ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).mpr (hM i)⟩

/-- A quasi-isomorphism from a bounded below flasque complex to a
bounded below injective complex remains so on the underlying presheaves. -/
public theorem sections_quasiIso {K L : CochainComplex (Sheaf (J) (ModuleCat.{u+1} A)) ℤ}
    [K.IsStrictlyGE 0] [L.IsStrictlyGE 0] [∀ n, Injective (L.X n)]
    (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ n, ∀ {U V}, ∀ i : U ⟶ V, Function.Surjective ((K.X n).obj.map i)) :
    QuasiIso (((sheafToPresheaf (J) _).mapHomologicalComplex _).map f) := by
  let P := sheafToPresheaf (J) (ModuleCat.{u+1} A)
  exact P.quasiIso_mapHomologicalComplex_of_rightAcyclic f ⟨0,inferInstance⟩ ⟨0,inferInstance⟩
    (fun n => acyclicFlasque (K.X n) (hK n)) (fun n => P.rightAcyclic_of_injective _)

end Masullo.ADIV.CoefficientReduction
