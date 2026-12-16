module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeDiagram
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeSwap

/-! Complete II.3.8.4.1. Compatibility of iterated total cochains with
Čech augmentation in either direction. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
universe u

open CategoryTheory Limits Generic ArcHigher HomologicalComplex
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "N" => ComplexShape.up ℕ
universe v

open ValuativeSwap
variable {W : Type (u+1)} [Category.{u} W] [HasColimits W]
    (F : W ⥤ SimplexCategory ⥤ CochainComplex AddCommGrpCat.{v} ℕ) (a : Arrow W)

/-- The swap is sign-free on the augmentation and carries it to the
totalization of the individual Čech augmentations. -/
public theorem exchange :
    totalAugmentation (aug (F ⋙ totalCochains _) a) ≫ (swap (a.cechConerve ⋙ F)).hom =
      (totalCochains _).map (edges F a) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [comp_f, totalAugmentation_f]
  apply HomologicalComplex₂.total.hom_ext (K := doubleComplex (F.obj a.left)) N
  intro j k h
  let D := a.cechConerve ⋙ F
  let g := F.map (a.augmentedCechConerve.hom.app ⦋0⦌)
  change _ ≫ (((totalCochains _).map g).f n ≫
      (doubleComplex (D ⋙ totalCochains _)).ιTotal N 0 n n (Nat.zero_add n)) ≫ _ = _
  erw [Category.assoc, ← Category.assoc, summand g, Category.assoc,
    ι_swap_zero D, summand (edges F a)]
  change _ = (totalAugmentation (aug (level F ⦋j⦌) a)).f k ≫ _
  rw [totalAugmentation_f]
  exact (Category.assoc _ _ _).symm

/-- A functor of total cochains has descent for a covering map if every
cosimplicial level has descent for that map. -/
public theorem total_descends (h : ∀ j, Descends (level F j) a) :
    Descends (F ⋙ totalCochains _) a := by
  unfold Descends
  rw [← quasiIso_iff_comp_right _ (swap (a.cechConerve ⋙ F)).hom, exchange]
  exact edges_quasi F a h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
