module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeExchange
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeArrow
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder

/-! Complete II.3.8.4.1. v-descent of the Čech comparison target for a
fixed morphism under arbitrary change of scalars. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
universe u

open CategoryTheory Limits Generic ArcHigher HomologicalComplex
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "N" => ComplexShape.up ℕ

open ValuativeArrow ValuativeUnder ValuativeDetection
variable {B C : CommRingCat.{u}} (f : B ⟶ C)
    (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

/-- The cosimplicial object of coefficients on the base-changed Čech diagram. -/
@[expose] public def diagram :
    Under B ⥤ SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  change f ⋙ CosimplicialObject.cechConerve ⋙
    (Functor.whiskeringRight _ _ _).obj F

/-- Total cochains on the Čech diagram of each base change. -/
@[expose] public def target : Under B ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  diagram f F ⋙ totalCochains _

/-- The comparison map with source the cochains of each algebra. -/
@[expose] public def compare : Under.forget B ⋙ F ⟶ target f F where
  app R := totalAugmentation (aug F ((change f).obj R))
  naturality R S a := by
    let q := (change f).map a
    symm
    refine totalAugmentation_naturality _ _ (F.map a.right)
      (Functor.whiskerRight (Arrow.mapCechConerve q) F) ?_
    apply NatTrans.ext
    funext j
    have e := NatTrans.congr_app (Arrow.mapAugmentedCechConerve q).w j
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map e.symm).trans (F.map_comp _ _))

/-- Each cochain level satisfies v-descent since its formation is a base change. -/
public theorem level_descent (h : DescentAll F) (j : SimplexCategory) :
    VDescent (level (diagram f F) j) :=
  ValuativeUnder.base (term f j) (toTerm f j) (term_pushout f j)
    (ValuativeUnder.forget B h)

/-- The right side of the Čech comparison satisfies v-descent as a functor
on base algebras. The morphism defining the diagram is arbitrary. -/
public theorem target_descent (h : DescentAll F) : VDescent (target f F) := by
  intro R S a ha
  exact total_descends (diagram f F) (Arrow.mk a)
    (fun j ↦ level_descent f F h j R S a ha)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
