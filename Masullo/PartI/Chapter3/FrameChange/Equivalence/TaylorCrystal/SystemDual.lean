module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.System
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DualRestriction

/-! Complete I.3.5.6.1. Dual of the cartesian system on framed tests. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System

open TauCeti CategoryTheory ModuleCat MixedTest
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
    (S : System F p) {X Y Z : (framed F p).FullSubcategory}


/-- Transport a functional to the target module, expressed over the target ring. -/
@[expose] def pushDual (f : X ⟶ Y) (y : (Module.Dual X.obj.test.B (S.obj X))) : (Module.Dual Y.obj.test.B (S.obj Y)) :=
  dualMove f.hom.map (S.move f) (S.cartesian f) y

theorem pushDual_move (f : X ⟶ Y) (y : (Module.Dual X.obj.test.B (S.obj X))) (x : S.obj X) :
    S.pushDual f y (S.move f x) = f.hom.map (y x) :=
  dualMove_apply f.hom.map (S.move f) (S.cartesian f) y x

theorem pushDual_comp (f : X ⟶ Y) (g : Y ⟶ Z) (y : (Module.Dual X.obj.test.B (S.obj X))) :
    S.pushDual (f ≫ g) y = S.pushDual g (S.pushDual f y) := by
  apply dualMove_ext (f ≫ g).hom.map (S.move (f ≫ g)) (S.cartesian (f ≫ g))
  intro x
  refine (S.pushDual_move (f ≫ g) y x).trans (Eq.symm ?_)
  refine (congrArg (S.pushDual g (S.pushDual f y)) (S.move_comp f g x)).trans ?_
  exact (S.pushDual_move g (S.pushDual f y) (S.move f x)).trans
    (congrArg g.hom.map (S.pushDual_move f y x))

theorem pushDual_id (X : (framed F p).FullSubcategory) (y : (Module.Dual X.obj.test.B (S.obj X))) :
    S.pushDual (𝟙 X) y = y := by
  apply LinearMap.ext
  intro x
  exact (congrArg (S.pushDual (𝟙 X) y) (S.move_id X x).symm).trans (S.pushDual_move (𝟙 X) y x)

/-- The dual remains finite projective and cartesian at every test. -/
@[expose] def dual : System F p where
  obj X := ModuleCat.of X.obj.test.B (Module.Dual X.obj.test.B (S.obj X))
  finite X := by
    have := S.finite X
    have := S.projective X
    exact inferInstanceAs (Module.Finite X.obj.test.B (Module.Dual X.obj.test.B (S.obj X)))
  projective X := by
    have := S.finite X
    have := S.projective X
    exact inferInstanceAs (Module.Projective X.obj.test.B (Module.Dual X.obj.test.B (S.obj X)))
  move f := dualMove f.hom.map (S.move f) (S.cartesian f)
  cartesian f := by
    rename_i X Y
    have := S.finite X
    have := S.projective X
    exact dualMove_cartesian f.hom.map (S.move f) (S.cartesian f)
  move_comp f g y := S.pushDual_comp f g y
  move_id X y := S.pushDual_id X y

/-- Evaluation on transported vectors is the scalar extension of evaluation. -/
theorem dual_move (f : X ⟶ Y) (φ : (Module.Dual X.obj.test.B (S.obj X))) (x : S.obj X) :
    (show (Module.Dual Y.obj.test.B (S.obj Y)) from S.dual.move f φ) (S.move f x) = f.hom.map (φ x) :=
  S.pushDual_move f φ x

end Masullo.ADII.Scholze.TaylorCrystal.System
