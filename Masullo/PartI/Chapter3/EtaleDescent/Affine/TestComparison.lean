module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestProjection
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.LocalVanish
import Masullo.PartI.Chapter3.EtaleDescent.Affine.EpiFactor
import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestExact

/-! Theorem I.3.2.1.4, p. 84. Recognizing a comparison of complexes on charts. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite HomologicalComplex

universe u
variable {C : Type u} [Category.{0} C] {B : Type} [CommRing B]
    (J : GrothendieckTopology C)
local notation "upN" => ComplexShape.up ℕ

/-- Detection in the first possible nonzero degree is local on the site. -/
theorem jointlyInjective_of_tests (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ)
    (h : ∀ (X : C) (S : Sieve X), S ∈ J X →
      ∃ T : SiteTest X, T.Refines S ∧ T.Satisfies K) :
    JointlyInjectiveOnHomology J K := by
  intro n hvan X S hS x hx
  obtain ⟨T, hT, hK⟩ := h X S hS
  exact T.detects K hK n hvan x (fun i => hx _ _ (hT i))

variable [HasSheafify J (ModuleCat.{0} B)]
    [∀ P : Cᵒᵖ ⥤ ModuleCat.{0} B, Presheaf.IsLocallyInjective J (toSheafify J P)]

/-- Paper: Theorem I.3.2.1.4, p. 84. If both complexes satisfy descent for
common refinements of every covering sieve, a comparison that is an
isomorphism on cohomology sheaves is a quasi-isomorphism on sections. -/
theorem quasiIso_of_common_tests
    {K L : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ} (f : K ⟶ L)
    (hf : QuasiIso (((presheafToSheaf J (ModuleCat.{0} B)).mapHomologicalComplex upN).map f))
    (h : ∀ (X : C) (S : Sieve X), S ∈ J X → ∃ T : SiteTest X,
      T.Refines S ∧ T.Satisfies K ∧ T.Satisfies L) :
    QuasiIso f := by
  obtain ⟨M, i, p, rfl, hi, hp⟩ := epiFactorization f
  let F := presheafToSheaf J (ModuleCat.{0} B)
  have hi' : QuasiIso ((F.mapHomologicalComplex upN).map i) :=
    quasiIso_map_of_preservesHomology i F
  rw [Functor.map_comp, quasiIso_iff_comp_left] at hf
  rw [quasiIso_iff_comp_left]
  apply quasiIso_of_quasiIso_sheafification J p hf
  apply jointlyInjective_of_tests J
  intro X S hS
  obtain ⟨T, hT, hK, hL⟩ := h X S hS
  exact ⟨T, hT, T.satisfies_kernel p ((T.satisfies_iff_of_quasiIso i hi).mp hK) hL⟩

end Masullo.ADII.Descent
