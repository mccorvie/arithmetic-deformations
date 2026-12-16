module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionColumns

/-! Complete II.3.8.4.1. Evaluating descent at each index of a
cosimplicial system of nonnegative complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
universe u

open CategoryTheory Limits Generic ArcHigher HomologicalComplex
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "N" => ComplexShape.up ℕ
universe v

variable {W : Type (u+1)} [Category.{u} W] [HasColimits W]
    (F : W ⥤ SimplexCategory ⥤ CochainComplex AddCommGrpCat.{v} ℕ) (a : Arrow W)

/-- Evaluation at one cosimplicial degree. -/
@[expose] public def level (j : SimplexCategory) :
    W ⥤ CochainComplex AddCommGrpCat.{v} ℕ :=
  F ⋙ (evaluation _ _).obj j

/-- The family of Čech augmentations for the evaluated functors. -/
@[expose] public def edges : F.obj a.left ⟶ (a.cechConerve ⋙ F).flip ⋙ totalCochains _ where
  app j := totalAugmentation (aug (level F j) a)
  naturality j k θ := square (F := level F j) (G := level F k)
    (Functor.whiskerLeft F ((evaluation _ _).map θ)) a

/-- The inclusion of a summand intertwines the total cochain map and the
map on the individual cochain complex. -/
public theorem summand {D E : SimplexCategory ⥤ CochainComplex AddCommGrpCat.{v} ℕ}
    (g : D ⟶ E) (j k n : ℕ) (h : j + k = n) :
    (doubleComplex D).ιTotal N j k n h ≫ ((totalCochains _).map g).f n =
      (g.app ⦋j⦌).f k ≫ (doubleComplex E).ιTotal N j k n h :=
  HomologicalComplex₂.ιTotal_map _ _ ((AlgebraicTopology.alternatingCofaceMapComplex _).map g)
    N j k n h

/-- Descent for every level gives a quasi-isomorphism after totalizing
the corresponding augmentation maps. -/
public theorem edges_quasi (h : ∀ j, Descends (level F j) a) :
    QuasiIso ((totalCochains _).map (edges F a)) :=
  TorsionTotal.total_map _ h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
