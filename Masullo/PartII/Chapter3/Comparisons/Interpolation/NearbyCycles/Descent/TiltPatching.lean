module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPatch

/-! Complete II.3.8.4.1. Binary descent with an arbitrarily small
fractional loss even after correction in the preceding degree. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action
attribute [local instance] Row.ring

variable {p : ℕ} [hp : Fact p.Prime] {X Y Z W : Row.{u} p}
    {z : X.X.A} {t q : ℕ} {x : X.B}

variable {i : Link X Y} {j : Link X Z} {a : Link Y W} {b : Link Z W}

private theorem budget {K t s q r : ℕ} (hQ : 12*K < q) (ht : t*(4*K) < q)
    (hs : s*(4*K) < r) (hr : 0 < r) : (3+(s+t*r))*K < q*r := by
  have h₁ := hQ.trans_le (Nat.le_mul_of_pos_right q hr)
  have h₂ := Nat.mul_lt_mul_of_pos_right ht hr
  have h₃ := hs.trans_le (Nat.le_mul_of_pos_left r (by omega : 0 < q))
  rw [Nat.mul_right_comm t (4*K) r, Nat.mul_left_comm (t*r) 4 K] at h₂
  rw [Nat.mul_left_comm s 4 K] at h₃
  rw [Nat.add_mul, Nat.add_mul]
  omega

include hp in
/-- A binary patch descends arbitrary-precision boundaries. The costs
of both local solutions, the overlap correction and the joint valuation
test fit inside the loss allowed at the original scale. -/
public theorem Patch.approx (ch : Patch i j a b)
    (hY : Approx p Y.X.d Y.X.U (i.h.g z)) (hZ : Approx p Z.X.d Z.X.U (j.h.g z)) :
    Approx p X.X.d X.X.U z := by
  intro K
  obtain ⟨k, t, hq, ht, hy, hz⟩ := sync Y.X.stable Z.X.stable Y.X.charA Z.X.charA hY hZ
    (4*K) (12*K)
  obtain ⟨y, hy⟩ := Y.witness hy
  obtain ⟨w, hw⟩ := Z.witness hz
  obtain ⟨r, s, x, hs, hi, hj⟩ := ch.patch hy hw (by omega) (4*K)
  have he := budget hq ht hs (pow_pos hp.out.pos r)
  rw [← pow_add] at hi hj he
  exact descend ch.target he hi hj

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
