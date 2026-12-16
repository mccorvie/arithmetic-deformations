module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Equalizer

/-! Complete I.3.5.6.1. Finite projective cartesian modules on the
full subcategory of tests with a chosen source-frame point. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open TauCeti CategoryTheory ModuleCat MixedTest Opposite

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}

/-- The data used for descent of a finite projective cartesian module.
Restrictions are linear into the module viewed by restriction of scalars. -/
structure System (F : ZFrame d R) (p : ℕ) [Fact p.Prime] where
  obj : ∀ X : (framed F p).FullSubcategory, ModuleCat.{0} X.obj.test.B
  finite : ∀ X, Module.Finite X.obj.test.B (obj X)
  projective : ∀ X, Module.Projective X.obj.test.B (obj X)
  move : ∀ {X Y : (framed F p).FullSubcategory} (f : X ⟶ Y), obj X ⟶ (restrictScalars f.hom.map).obj (obj Y)
  cartesian : ∀ {X Y : (framed F p).FullSubcategory} (f : X ⟶ Y),
    IsIso (((extendRestrictScalarsAdj f.hom.map).homEquiv _ _).symm (move f))
  move_comp : ∀ {X Y Z : (framed F p).FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj X),
    move (f ≫ g) x = move g (move f x)
  move_id : ∀ X (x : obj X), move (𝟙 X) x = x

/-- The cartesian system attached to the Taylor action. -/
@[expose] def system (p : ℕ) [Fact p.Prime] (M : QObj F) : System F p where
  obj X := (extendScalars X.obj.lift).obj M.M
  finite X := ((finiteCartesian p M).2 (op (op X))).1
  projective X := ((finiteCartesian p M).2 (op (op X))).2
  move f := res M f
  cartesian f := by
    rw [res_adjoint]
    rename_i X Y
    exact Iso.isIso_hom (((extendScalarsComp X.obj.lift f.hom.map).app M.M).symm ≪≫
      (pdTaylorIso (endpoints f)).app M)
  move_comp f g x := move_comp M f g x
  move_id X x := congrArg (fun h => h x) (res_id M X)

end Masullo.ADII.Scholze.TaylorCrystal
