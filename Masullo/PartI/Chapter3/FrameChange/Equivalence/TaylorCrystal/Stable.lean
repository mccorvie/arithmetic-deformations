module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SystemDual

/-! Complete I.3.5.6.1. Effectiveness of the equalizer from generation
by invariant sections and descent for scalars. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System

open TauCeti CategoryTheory ModuleCat MixedTest
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  (S : System F p) {X : PDChart R p} {Y : (framed F p).FullSubcategory}
  (u : X ⟶ Y.obj)

/-- The invariant vectors over a specified cover. -/
@[expose] def stable : Set (S.obj Y) :=
  {x | ∀ ⦃T : (framed F p).FullSubcategory⦄ (f g : Y ⟶ T),
    u ≫ f.hom = u ≫ g.hom → (show S.obj T from S.move f x) = S.move g x}

/-- Invariants form a module over the base test. -/
@[expose] def fixed : Submodule X.test.B ((restrictScalars u.map).obj (S.obj Y)) where
  carrier := S.stable u
  zero_mem' := by
    intro T f g _
    exact (map_zero (S.move f).hom).trans (map_zero (S.move g).hom).symm
  add_mem' := by
    intro x y hx hy T f g h
    exact (map_add (S.move f).hom x y).trans
      ((congrArg₂ (· + ·) (hx f g h) (hy f g h)).trans (map_add (S.move g).hom x y).symm)
  smul_mem' := by
    intro r x hx T f g h
    have he : f.hom.map (u.map r) = g.hom.map (u.map r) :=
      congrArg (fun z => PDChart.Hom.map z r) h
    have hf (a : Y ⟶ T) :
        (show S.obj T from S.move a (u.map r • (show S.obj Y from x))) =
          a.hom.map (u.map r) • (show S.obj T from S.move a x) :=
      map_smul (S.move a).hom (u.map r) x
    exact (hf f).trans ((congrArg₂ (· • ·) he (hx f g h)).trans (hf g).symm)

theorem invariant_pairing {x : S.obj Y} (hx : x ∈ S.stable u)
    {y : Module.Dual Y.obj.test.B (S.obj Y)} (hy : y ∈ S.dual.stable u)
    {T : (framed F p).FullSubcategory} (f g : Y ⟶ T) (h : u ≫ f.hom = u ≫ g.hom) :
    f.hom.map (y x) = g.hom.map (y x) := by
  have hw : S.pushDual f y = S.pushDual g y := hy f g h
  exact (S.pushDual_move f y x).symm.trans
    ((congrArg₂ (fun (v : Module.Dual T.obj.test.B (S.obj T)) (z : S.obj T) => v z)
      hw (hx f g h)).trans (S.pushDual_move g y x))

end Masullo.ADII.Scholze.TaylorCrystal.System
