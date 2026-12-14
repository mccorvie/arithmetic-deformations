module

public import Masullo.ArithmeticDeformations.II.Sec7i_BarCovers
import Masullo.ArithmeticDeformations.II.Sec7h_TotalSections

/-! ADII v1, Theorem 7.3.1, p. 16. The base comparison suffices for globalization. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine Higher Higher.IAlgebra
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard

variable {M : DiscreteModel} (T : Totalization M)

private theorem bar_cover_comparison
    (h : ∀ X : Covered, QuasiIso (normalizeMap (BarCovers.fromBase.app (op X)))) :
    Nonempty (baseScheme.op ⋙ BarAffine.value T ⋙ underlying ⋙ DerivedCategory.Q ≅
      coverDiagram ⋙ normalization ⋙ (Qh)) := by
  obtain ⟨W, l, r, hl, hr⟩ := BarCovers.on_covers T ((BarCovers.baseComparison_weak_iff T).mpr h)
  obtain ⟨P, a, b, ha, hb⟩ := T.comparison
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  let H := underlying ⋙ Q
  have hL : IsIso (Functor.whiskerRight l H) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hl Y)
  have hR : IsIso (Functor.whiskerRight r H) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hr Y)
  have hA : IsIso (Functor.whiskerRight a Q) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha Y)
  have hB : IsIso (Functor.whiskerRight b Q) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hb Y)
  let e := asIso (Functor.whiskerRight l H) ≪≫ (asIso (Functor.whiskerRight r H)).symm
  let d := asIso (Functor.whiskerRight a Q) ≪≫ (asIso (Functor.whiskerRight b Q)).symm
  exact ⟨e ≪≫ Functor.isoWhiskerLeft coverDiagram d⟩

/-- Paper: Theorem 7.3.1, p. 16. The comparison from the affine bar
construction to its hypercover values yields the algebra on all smooth
schemes, its affine agreement, and its comparison with étale cohomology. -/
theorem globalModel_of_bar_comparison
    (h : ∀ X : Covered, QuasiIso (normalizeMap (BarCovers.fromBase.app (op X)))) :
    Nonempty (GlobalModel T) := by
  refine ⟨⟨BarAffine.value T,
    BarCovers.on_covers T ((BarCovers.baseComparison_weak_iff T).mpr h),
    BarAffine.affineAgreement T, ?_⟩⟩
  intro Y
  obtain ⟨U⟩ := exists_cover Y
  obtain ⟨d⟩ := bar_cover_comparison T h
  obtain ⟨e⟩ := etaleSections_hypercover Y U
  exact ⟨d.app (op ⟨Y, U⟩) ≪≫ e⟩

end Masullo.ADII.Descent
