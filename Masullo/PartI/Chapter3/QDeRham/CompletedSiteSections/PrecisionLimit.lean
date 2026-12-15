module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Embedded
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Localization
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.OpenRestriction

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 8.2.1, p. 18, lines 1107–1120 and 1151–1160.

The two precision limits are computed by `LabelledOpen.precision_limit`.
Combining them with the simplex comparison and removal of labels reduces the
multiplicative site calculation to the homotopy limit over affine opens. -/

public section
noncomputable section
namespace Masullo.ADII.Site.LabelledOpen

open CategoryTheory Opposite Masullo.ADII.Affine Descent Higher Higher.IAlgebra
open Higher.IAlgebra.Precision

local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Precs" => (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. For any proposed value, computing the
homotopy limit of the finite site diagram is equivalent to computing that
of the completed coefficient algebras over the labelled opens and simplices. -/
theorem completed_limit_iff (Y : SmSch) (M : DiscreteModel) (A : IAlgebra) :
    IsHomotopyLimit weakEquivalences (finiteDiagram Y ⋙ M.embed) A ↔
      IsHomotopyLimit weakEquivalences (Functor.uncurry.obj (completed Y) ⋙ M.embed) A := by
  let e := (CategoryTheory.prod.associativity (LabelledOpen Y) SimplexCategory Precs).trans
    (indexEquivalence Y).symm
  exact (OpenRestriction.homotopyLimit_iff weakEquivalences e _ _ (Iso.refl _) A).trans
    (product_limit_iff weakEquivalences _ (precision_limit M Y) A)

-- Recurry before applying the chosen embedding. Keeping this comparison
-- general avoids unfolding the functor of completed presentations.
private theorem uncurry_limit_iff {C D J K : Type*} [Category* C] [Category* D]
    [Category* J] [Category* K] (W : MorphismProperty D) (X : J ⥤ K ⥤ C) (L : C ⥤ D)
    {B : J ⥤ D} (h : IsHomotopyLimit (diagramEquivalences W J)
      (X ⋙ (Functor.whiskeringRight K _ _).obj L).flip B) (A : D) :
    IsHomotopyLimit W (Functor.uncurry.obj X ⋙ L) A ↔ IsHomotopyLimit W B A := by
  let e : (Functor.curry.obj (Functor.uncurry.obj X ⋙ L)).flip ≅
      (X ⋙ (Functor.whiskeringRight _ _ _).obj L).flip :=
    (flipFunctor _ _ _).mapIso (((Functor.whiskeringRight _ _ _).obj
      ((Functor.whiskeringRight _ _ _).obj L)).mapIso
        (Functor.currying.unitIso.app X).symm)
  have h' := (OpenRestriction.homotopyLimit_iff (diagramEquivalences W J)
    CategoryTheory.Equivalence.refl (Functor.curry.obj (Functor.uncurry.obj X ⋙ L)).flip
    _ e B).mpr h
  exact product_limit_iff W _ h' A

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The finite site and the affine-open
algebra diagram have exactly the same homotopy-limit objects. -/
theorem finite_limit_iff (Y : SmSch) {M : DiscreteModel} (T : Totalization M) (A : IAlgebra) :
    IsHomotopyLimit weakEquivalences (finiteDiagram Y ⋙ M.embed) A ↔
      IsHomotopyLimit weakEquivalences (affineRings Y ⋙ algebraFunctor T) A := by
  obtain ⟨B, hB, hA⟩ := successive_limits Y T A
  exact (completed_limit_iff Y M A).trans
    ((uncurry_limit_iff weakEquivalences (completed Y) M.embed hB A).trans hA)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The multiplicative sections formula
follows from the affine-open comparison for the global model of Theorem 7.3.1. -/
theorem algebra_sections_of_affine_limit {M : DiscreteModel} {T : Totalization M}
    (G : GlobalModel T) (Y : SmSch)
    (h : IsHomotopyLimit weakEquivalences (affineRings Y ⋙ algebraFunctor T)
      (G.value.obj (op Y))) :
    IsHomotopyLimit weakEquivalences (finiteDiagram Y ⋙ M.embed) (G.value.obj (op Y)) :=
  (finite_limit_iff Y T _).mpr h

end Masullo.ADII.Site.LabelledOpen
