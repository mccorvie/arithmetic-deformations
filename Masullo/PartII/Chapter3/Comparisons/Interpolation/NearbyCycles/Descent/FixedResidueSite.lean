module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueComparison
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryCoefficient
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResiduePresentation

/-! Complete II.3.8.4.1. The sectionwise comparison for the actual
unit of sheafification of a presheaf, after reduction. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

open FixedRecovery ArcResolution LiftConstants

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u+1}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u+1})]
    {M N : Cᵒᵖ ⥤ AddCommGrpCat.{u+1}}
    (I : InjectiveResolution ((presheafToSheaf J _).obj M))
    (S : SimplexCategory ⥤ Cᵒᵖ) (a : SimplexCategory)
    {m : ℕ} {π : M ⟶ N}

/-- The target of the presentation is an acyclic sheaf on the chosen
simplex. No acyclicity is assumed of the integral sheaf. -/
public theorem site (hπ : Presents m π) (hN : Presheaf.IsSheaf J N)
    (h : ∀ n : ℕ, 0 < n → IsZero
      ((((sheafSections J AddCommGrpCat.{u+1}).obj (S.obj a)).rightDerived n).obj ⟨N, hN⟩)) :
    QuasiIso ((modCoefficients m).map ((recover J M I S).app a)) := by
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{u+1}).obj (S.obj a)
  exact compare (sheafificationAdjunction J _) E (N := ⟨N, hN⟩) I (π := π) (w := hπ.zero)
    (FixedRecovery.unit J M I) (unit_zero J M I) hπ.exact h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
