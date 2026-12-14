module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartCochains
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartInjective
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.InjectiveTotal

/-! Theorem I.3.2.1.4, p. 84. Resolution comparison on the small étale site. -/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "upN" => ComplexShape.up ℕ
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] cochainProducts HasDerivedCategory.standard

variable {Y : smoothSchemes.FullSubcategory}
    {I : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ}
    (α : chartComplex Y cochains ⟶ ((restrictCharts Y Sh).mapHomologicalComplex upN).obj I)
    (hI : ∀ n, Injective (I.X n))
    (hα : QuasiIso (((presheafToSheaf (Scheme.AffineEtale.topology Y.obj)
       (ModuleCat.{0} Sh)).mapHomologicalComplex upN).map α))

private theorem isIso_map {K L : CochainComplex (ModuleCat.{0} Sh) ℕ}
    (f : K ⟶ L) (hf : QuasiIso f) : IsIso ((Qh).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr hf)

include hI hα

/-- Comparison with the injective resolution is objectwise on affines. -/
theorem quasiIso_chart_resolution (T : Y.obj.AffineEtaleᵒᵖ) :
    QuasiIso ((chartComparison α).app T) := by
  have : QuasiIso α := quasiIso_chart_of_tests α hα fun X U =>
    chartTest_satisfies_injective X U I hI
  exact HomologicalComplex.quasiIso_map_of_preservesHomology α
    ((evaluation _ (ModuleCat.{0} Sh)).obj T)

/-- The total of cochains over any hypercover agrees with sections of the
chosen injective resolution at the terminal object. -/
theorem iso_total_resolution (U : AffineHypercover Y.obj) :
    Nonempty ((Qh).obj ((additiveTotal Sh).obj (U.U.rightOp ⋙ onFamilies cochains)) ≅
      (Qh).obj (baseSections I)) := by
  have := isIso_map _ (quasiIso_affine_total α U (quasiIso_chart_resolution α hI hα))
  have := isIso_map _ (quasiIso_injective_total I U hI)
  exact ⟨asIso ((Qh).map ((additiveTotal Sh).map (affineComparison α U))) ≪≫
    (asIso ((Qh).map (totalAugmentation (sectionsAugmentation I U)))).symm⟩

end Masullo.ADII.Descent.EtaleNerve
