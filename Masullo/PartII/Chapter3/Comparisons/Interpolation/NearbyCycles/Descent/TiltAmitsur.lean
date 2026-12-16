module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurLower

/-! Complete II.3.8.4.1. The finite Amitsur estimate in all
nonnegative degrees, including arbitrary positive parameter powers. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action Row.ring
variable (D : Degree.{u} p) {q : ℕ}

private theorem kill_constant (X : Cover.{u} p) (x : X.R) :
    first X.R X.S (algebraMap X.R X.S x) = 0 := by
  rw [first_apply, sub_eq_zero]
  exact RingHom.congr_fun (includeLeftRingHom_comp_algebraMap
    (R := X.R) (A := X.S) (B := X.S)) x

/-- At degree zero, compatible coefficients give closed corrections,
and the augmentation estimate supplies the remaining congruence. -/
public theorem start_ready (p : ℕ) [Fact p.Prime] : (Degree.start.{u} p).Ready := by
  refine (Degree.start p).ready (fun X ↦ LinearMap.range (Algebra.linearMap X.R X.S)) ?_ ?_
  · rintro X Y Z W i j l r a b c _ ⟨z, rfl⟩
    obtain ⟨x, y, m⟩ := c.model
    obtain ⟨u, v, e⟩ := m.split z
    refine ⟨algebraMap Y.R Y.S u, algebraMap Z.R Z.S v, kill_constant Y u, kill_constant Z v, ?_⟩
    change l.m (algebraMap Y.R Y.S u) - r.m (algebraMap Z.R Z.S v) = algebraMap W.R W.S z
    rw [show l.m (algebraMap Y.R Y.S u) = algebraMap W.R W.S (l.i u)
        from RingHom.congr_fun l.comm u,
      show r.m (algebraMap Z.R Z.S v) = algebraMap W.R W.S (r.i v)
        from RingHom.congr_fun r.comm v, ← map_sub, e]
  · intro W k hk e he
    exact W.equalizer_pow hk e he

variable {D} in
/-- A boundary on the overlap is the difference of two boundaries,
since its primitive splits. The chain identity makes both closed. -/
public theorem Degree.Estimate.next_ready [Fact p.Prime] (h : D.Estimate) : D.next.Ready := by
  refine D.next.ready (fun X ↦ LinearMap.range (D.δ X)) ?_ ?_
  · rintro X Y Z W i j l r a b c _ ⟨z, rfl⟩
    obtain ⟨u, v, e⟩ := (D.T.charts c).split z
    refine ⟨D.δ Y u, D.δ Z v, D.closed _ _, D.closed _ _, ?_⟩
    change D.T.next.map l (D.δ Y u) - D.T.next.map r (D.δ Z v) = D.δ W z
    erw [← D.natural, ← D.natural, ← map_sub, e]
    rfl
  · intro W k hk e he
    exact h W k hk e he

/-- In every degree of the augmented Amitsur complex of a punctured
arc cover in characteristic p, a cocycle modulo d^(3q) admits
primitives up to arbitrarily small fractional Frobenius loss. -/
public theorem amitsur_estimate (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (amitsur.{u} p n).Estimate := by
  induction n with
  | zero => exact (Degree.start p).estimate (start_ready p)
  | succ n ih => exact (amitsur p n).next.estimate ih.next_ready

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
