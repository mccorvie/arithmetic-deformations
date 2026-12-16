module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRow

/-! Complete II.3.8.4.1. Transport, scaling and correction
of local primitives. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action
attribute [local instance] Row.ring

variable {p : ℕ} [hp : Fact p.Prime] {X Y Z W : Row.{u} p}
    {z : X.X.A} {t q : ℕ} {x : X.B}

/-- A local solution is still a solution over the overlap. -/
public theorem Solves.map (h : Solves X z t q x) (u : Link X Y) :
    Solves Y (u.h.g z) t q (u.l x) := by
  have he := map_dvd u.h.g h
  rw [map_pow, u.map_a, map_sub, ← u.natural, map_mul, map_pow, u.map_a, map_pow] at he
  exact he

include hp in
/-- Increase both the scale and the denominator to accommodate a
correction from the preceding cochain degree. -/
public theorem Solves.scale (h : Solves X z t q x) (r s : ℕ) :
    Solves X z (s + t*p^r) (q*p^r) (X.b ^ s * x ^ p^r) := by
  have he := TiltSpread.raise p X.X.charA h r
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc] at he
  unfold Solves
  rw [X.linear_pow, X.power, pow_add, mul_assoc, ← mul_sub]
  exact dvd_mul_of_dvd_right he _

/-- Subtracting a cocycle and a multiple of the precision leaves the
prescribed differential unchanged to that precision. -/
public theorem Solves.adjust (h : Solves X z t q x) {y : X.B} (hy : X.δ y = 0) (w : X.B) :
    Solves X z t q (x - y - X.b ^ (3*q) * w) := by
  unfold Solves
  rw [map_sub, map_sub, hy, sub_zero, X.linear_pow, sub_right_comm]
  exact dvd_sub h (dvd_mul_right _ _)

/-- Subtracting two primitives of the same cochain produces a cocycle
modulo the current precision. -/
public theorem Solves.diff (h : Solves X z t q x) {y : X.B} (h' : Solves X z t q y) :
    X.a ^ (3*q) ∣ X.δ (x-y) := by
  unfold Solves at h h'
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h h'

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
