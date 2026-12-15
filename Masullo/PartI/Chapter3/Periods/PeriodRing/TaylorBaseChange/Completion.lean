module

public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import StacksFrontier.Homology.DerivedComplete.CechReflection
import Masullo.PartI.Chapter1.TaylorModel.BaseResolution
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.RingTheory.Regular.Flat

/-!
# Passing from the Taylor fibre to derived completion

Complete, Theorem I.3.5.3.1, p. 102. We use the universal property of derived
completion to pass to the completed extension. This argument works for any
finitely generated ideal containing the image of h.
-/

noncomputable section
namespace Masullo.ADII.Hab.TaylorBaseChange

open CategoryTheory Limits Pretriangulated HomologicalComplex
  CochainComplex.DerivedExtensionScalars DerivedCompletion Descent

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "t₀" => algebraMap S Sh h
local notation "D" => DerivedCategory (ModuleCat Sh)

section Fibre

private theorem flat_special_fibre (P : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (hp : ∀ i, Module.Flat Sh (P.X i))
    (hz : IsZero (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars completedBaseAug).mapHomologicalComplex (.up ℤ)).obj P))) :
    IsIso (t₀ • 𝟙 (DerivedCategory.Q.obj P)) := by
  let U := ModuleCat.restrictScalars.{0} (algebraMap ℤ Sh)
  let a := (U.mapHomologicalComplex (.up ℤ)).map (t₀ • 𝟙 P)
  let b := (reductionProjection.mapHomologicalComplex (.up ℤ)).app P
  let s := ShortComplex.mk a b (by ext i : 1; exact parameter_reduction_zero _)
  have hs : s.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    have := hp i
    exact reduction_shortExact _ (Module.Flat.isSMulRegular_of_isRegular completed_parameter_regular)
  have ha : IsIso (DerivedCategory.Q.map a) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hs)).mp hz
  have hq : QuasiIso (t₀ • 𝟙 P) :=
    (quasiIso_map_iff_of_preservesHomology _ U).mp
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ha)
  rw [← DerivedCategory.Q.map_id, ← Functor.map_smul]
  infer_instance

-- Invertibility of h is detected by vanishing of the derived special fibre.
private theorem special_fibre {W : D}
    (hz : IsZero ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.obj W)) :
    IsIso (t₀ • 𝟙 W) := by
  let F := totalDerivedExtensionScalars.{0,0,0} completedBaseAug
  obtain ⟨P, p, hP, hp, hq, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage W)
  let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso W
  have := F.comparison_isIso_of_kFlat P hP
  have h₀ := hz.of_iso ((asIso (F.comparison.app P)).symm ≪≫ F.functor.mapIso e)
  have hi := flat_special_fibre P hp h₀
  rw [← isIso_comp_right_iff _ e.hom, Linear.smul_comp, Category.id_comp] at hi
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id]
  exact hi

private theorem orthogonal {W Z : D} (hw : IsIso (t₀ • 𝟙 W))
    (hz : IsDerivedCompleteAt Z t₀) (v : W ⟶ Z) : v = 0 :=
  DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hz
    ⟨fun _ _ e => (cancel_epi _).mp e,
      fun g => ⟨inv (t₀ • 𝟙 W) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩ v

private theorem precomp_of_special_fibre {X Y Z : D} (u : X ⟶ Y)
    (hu : IsIso ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.map u))
    (hz : IsDerivedCompleteAt Z t₀) :
    Function.Bijective (fun v : Y ⟶ Z => u ≫ v) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle u
  let F := totalDerivedExtensionScalars.{0,0,0} completedBaseAug
  have hw : IsIso (t₀ • 𝟙 W) :=
    special_fibre ((Triangle.isZero₃_iff_isIso₁ _ (F.functor.map_distinguished _ hd)).mpr hu)
  constructor
  · intro a b he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (a - b)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [orthogonal hw hz k, comp_zero]))
  · intro a
    have hi : IsIso (t₀ • 𝟙 (W⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor D (-1 : ℤ)).map_id, ← Functor.map_smul]
      infer_instance
    obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) a
      (orthogonal hi hz _)
    exact ⟨b, hb.symm⟩

end Fibre

section Reflection

variable {B : Type} [CommRing B]

private theorem extension_precomp (g : Sh →+* B) {X Y : D} (u : X ⟶ Y)
    (hu : IsIso ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.map u))
    (Z : DerivedCategory (ModuleCat.{0} B)) (hz : IsDerivedCompleteAt Z (g t₀)) :
    let F := totalDerivedExtensionScalars.{0,0,0} g
    Function.Bijective (fun v : F.functor.obj Y ⟶ Z => F.functor.map u ≫ v) := by
  intro F
  have hr : IsDerivedCompleteAt ((ModuleCat.restrictScalars g).mapDerivedCategory.obj Z) t₀ :=
    (isIso_oneSubSmulShift_derived_restrictScalars_iff Sh B g Z t₀).mpr hz
  let e := F.adjunction.homEquiv
  apply (Function.Bijective.of_comp_iff' (e X Z).bijective _).mp
  have he : (e X Z ∘ fun v => F.functor.map u ≫ v) =
      ((fun v => u ≫ v) ∘ e Y Z) := funext fun v => F.adjunction.homEquiv_naturality_left u v
  rw [he]
  exact (precomp_of_special_fibre u hu hr).comp (e Y Z).bijective

private theorem reflection_iso {n : ℕ} (b : Fin n → B)
    {X Y : DerivedCategory (ModuleCat.{0} B)} (v : X ⟶ Y)
    (hv : ∀ Z, IsDerivedComplete (Ideal.span (Set.range b)) Z →
      Function.Bijective (fun a : Y ⟶ Z => v ≫ a)) :
    IsIso ((derivedCompletionFunctor B b).map v) := by
  let F := derivedCompletionFunctor B b
  let η := derivedCompletionUnit B b
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection B b
  have test (Z) (hz : IsDerivedComplete (Ideal.span (Set.range b)) Z) :
      Function.Bijective (fun a : F.obj Y ⟶ Z => F.map v ≫ a) := by
    apply (Function.Bijective.of_comp_iff' (he X Z hz) _).mp
    have h : (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a) = fun a => v ≫ η.app Y ≫ a :=
      funext fun a => by rw [← Category.assoc, ← η.naturality, Category.assoc]; rfl
    change Function.Bijective (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a)
    rw [h]
    exact (hv Z hz).comp (he Y Z hz)
  obtain ⟨w, hw : F.map v ≫ _ = 𝟙 _⟩ := (test _ (hc X)).surjective (𝟙 _)
  refine ⟨w, hw, (test _ (hc Y)).injective ?_⟩
  change F.map v ≫ w ≫ F.map v = F.map v ≫ 𝟙 _
  rw [← Category.assoc, hw, Category.id_comp, Category.comp_id]

/-- Reconstruction: Complete, Theorem I.3.5.3.1, p. 102, lines 7913–7919.
A map over Ŝ inducing a derived equivalence at q = 1 becomes invertible
after derived extension and completion along any finite family generating
an ideal containing the image of h. -/
public theorem isIso_completed_extension (g : Sh →+* B) {n : ℕ} (b : Fin n → B)
    (hg : g t₀ ∈ Ideal.span (Set.range b)) {X Y : D} (u : X ⟶ Y)
    (hu : IsIso ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.map u)) :
    IsIso ((derivedCompletionFunctor B b).map
      ((totalDerivedExtensionScalars.{0,0,0} g).functor.map u)) :=
  reflection_iso b _ (fun Z hz => extension_precomp g u hu Z (hz _ hg))

end Reflection
end Masullo.ADII.Hab.TaylorBaseChange
