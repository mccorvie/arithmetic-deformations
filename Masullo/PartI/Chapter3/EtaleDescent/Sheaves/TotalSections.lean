module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Core
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartResolution
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.DiagonalShape

/-! Theorem I.3.2.1.4, p. 84. Computing small étale sections on any affine hypercover. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII.Affine EtaleNerve

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] cochainProducts HasDerivedCategory.standard

/-- Paper: Theorem I.3.2.1.4, p. 84. The normalized diagonal on a given
affine étale hypercover computes the derived global sections of the
sheafified affine cochains on the small étale site. -/
theorem etaleSections_hypercover (Y : smoothSchemes.FullSubcategory)
    (U : AffineHypercover Y.obj) :
    Nonempty ((Qh).obj (sections U) ≅ etaleSections Y cochains) := by
  obtain ⟨I, α, hI, hα, ⟨e⟩⟩ := exists_chart_resolution Y cochains
  obtain ⟨d⟩ := iso_total_resolution α hI hα U
  exact ⟨diagonalShapeIso U.U ≪≫ d ≪≫ e.symm⟩

end Masullo.ADII.Descent
