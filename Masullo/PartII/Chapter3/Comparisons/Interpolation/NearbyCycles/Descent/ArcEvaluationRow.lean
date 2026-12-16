module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal
public import Mathlib.Algebra.Homology.Functor

import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete II.3.8.4.1. Horizontal rows of the simple-complex
augmentation can be computed by first evaluating the coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology
open scoped Simplicial
universe u

open Generic
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
  {K : CochainComplex V ℕ} {D : SimplexCategory ⥤ CochainComplex V ℕ}

/-- Evaluation of alternating cochains is alternating cochains of the
evaluated coefficients. -/
public def evaluateRow (D : SimplexCategory ⥤ CochainComplex V ℕ) (n : ℕ) :
    (doubleComplex D).flip.X n ≅
      (alternatingCofaceMapComplex _).obj (D ⋙ eval V (.up ℕ) n) :=
  (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (eval V (.up ℕ) n)).app D

/-- The augmentation in one coefficient degree is still restriction to
the first simplex under this identification. -/
public theorem evaluateRow_zero (a : (Functor.const SimplexCategory).obj K ⟶ D) (n : ℕ) :
    (rowAugmentation a n ≫ (evaluateRow D n).hom).f 0 = (a.app ⦋0⦌).f n := by
  rw [comp_f, rowAugmentation_f_zero]
  exact Category.comp_id _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
