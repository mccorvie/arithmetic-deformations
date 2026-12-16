module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTensorSquare

/-! Complete II.3.8.4.1. Systems of tensor terms and their
coefficient maps on the category of punctured covers. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

/-- Identity on both rings. -/
@[expose] public def Arrow.refl (X : Cover.{u} p) : Arrow X X :=
  ⟨RingHom.id _, RingHom.id _, rfl, rfl⟩

/-- Composition of compatible squares. -/
@[expose] public def Arrow.trans (i : Arrow X Y) (j : Arrow Y Z) : Arrow X Z where
  i := j.i.comp i.i
  m := j.m.comp i.m
  param := by rw [RingHom.comp_apply, i.param, j.param]
  comm := by
    change j.m.comp (i.m.comp (algebraMap X.R X.S)) = _
    rw [i.comm]
    change (j.m.comp (algebraMap Y.R Y.S)).comp i.i = _
    rw [j.comm]
    rfl

/-- The two maps to the overlap coincide as arrows of covers. -/
public theorem Cube.trans {i : Arrow X Y} {j : Arrow X Z} {l : Arrow Y W} {r : Arrow Z W}
    {a b : X.R} (h : Cube i j l r a b) : i.trans l = j.trans r := by
  obtain ⟨x, y, c⟩ := h.model
  unfold Arrow.trans
  congr 1
  · exact c.comm
  · exact h.comm

/-- One degree of a functorial complex of algebras. Extension of
coefficients on the term is a generated square whenever it is so
on the covering ring. -/
public structure Terms (p : ℕ) where
  B : Cover.{u} p → Type u
  [ring : ∀ X, CommRing (B X)]
  [action : ∀ X, Algebra X.R (B X)]
  map : ∀ {X Y : Cover.{u} p}, Arrow X Y → B X →+* B Y
  scalar : ∀ {X Y : Cover.{u} p} (i : Arrow X Y),
    (map i).comp (algebraMap X.R (B X)) = (algebraMap Y.R (B Y)).comp i.i
  refl : ∀ X, map (Arrow.refl X) = RingHom.id _
  comp : ∀ {X Y Z : Cover.{u} p} (i : Arrow X Y) (j : Arrow Y Z),
    (map j).comp (map i) = map (i.trans j)
  base : ∀ {X Y : Cover.{u} p} (i : Arrow X Y),
    SpanSquare (algebraMap X.R X.S) i.i (algebraMap Y.R Y.S) i.m →
    SpanSquare (algebraMap X.R (B X)) i.i (algebraMap Y.R (B Y)) (map i)

attribute [local instance] Terms.ring Terms.action

/-- The initial term in degree zero is the covering algebra. -/
@[expose] public def Terms.start (p : ℕ) : Terms.{u} p where
  B X := X.S
  map i := i.m
  scalar i := i.comm
  refl _ := rfl
  comp _ _ := rfl
  base _ h := h

/-- One more tensor factor, taken on the right. -/
@[expose] public def Terms.next (T : Terms.{u} p) : Terms.{u} p where
  B X := T.B X ⊗[X.R] X.S
  map i := mapRingHom i.i (T.map i) i.m (T.scalar i) i.comm
  scalar := by
    intro X Y i
    refine RingHom.ext fun r ↦ ?_
    change mapRingHom i.i (T.map i) i.m (T.scalar i) i.comm
      ((algebraMap X.R (T.B X) r) ⊗ₜ[X.R] (1 : X.S)) =
        (algebraMap Y.R (T.B Y) (i.i r)) ⊗ₜ[Y.R] (1 : Y.S)
    rw [mapRingHom_tmul, map_one, show T.map i (algebraMap X.R (T.B X) r) =
        algebraMap Y.R (T.B Y) (i.i r) from RingHom.congr_fun (T.scalar i) r]
  refl := by
    intro X
    refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a b => rw [mapRingHom_tmul, T.refl]; rfl
  comp := by
    intro X Y Z i j
    refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a b =>
      rw [RingHom.comp_apply, mapRingHom_tmul, mapRingHom_tmul, mapRingHom_tmul, ← T.comp]
      rfl
  base i h := (T.base i h).tensor h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
