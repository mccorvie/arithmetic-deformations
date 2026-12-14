module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartTests
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.DiagonalTotal
import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestComparison

/-! Theorem I.3.2.1.4, p. 84. Tests on the small étale basis. -/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine

variable {Y : smoothSchemes.FullSubcategory}
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainProducts

/-- The cochains satisfy the affine tests on the small étale site of any smooth scheme. -/
theorem chartTest_cochains (X : Y.obj.AffineEtale)
    (U : AffineHypercover (Scheme.Spec.obj (op ((chartRings Y).obj (op X)).obj))) :
    (chartTest X U).Satisfies (chartComplex Y cochains) :=
  ⟨augmentFamilies cochains ((chartRings Y).obj (op X)) U,
    chartTest_augmentation_π X U cochains, affine_additive_descent _ U⟩

/-- A sheafwise comparison into a complex satisfying the same tests is a
quasi-isomorphism on every chart. -/
theorem quasiIso_chart_of_tests
    {L : CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} Sh) ℕ}
    (f : chartComplex Y cochains ⟶ L)
    (hf : QuasiIso (((presheafToSheaf (Scheme.AffineEtale.topology Y.obj)
      (ModuleCat.{0} Sh)).mapHomologicalComplex upN).map f))
    (hL : ∀ (X : Y.obj.AffineEtale)
      (U : AffineHypercover (Scheme.Spec.obj (op ((chartRings Y).obj (op X)).obj))),
        (chartTest X U).Satisfies L) :
    QuasiIso f := by
  apply quasiIso_of_common_tests (Scheme.AffineEtale.topology Y.obj) f hf
  intro X S hS
  obtain ⟨U, hu⟩ := exists_chartTest_refines X S hS
  exact ⟨chartTest X U, hu, chartTest_cochains X U, hL X U⟩

end Masullo.ADII.Descent.EtaleNerve
