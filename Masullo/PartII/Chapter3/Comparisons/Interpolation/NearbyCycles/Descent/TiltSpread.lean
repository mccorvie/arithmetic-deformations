module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTwoOrders
import TauCeti.RingTheory.IntegralClosure.PRootClosure
import Mathlib.Algebra.Ring.GeomSum

/-! Complete II.3.8.4.1. Valuation bounds after taking powers. Intermediate
charts need not be perfect, reduced or complete. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

open TauCeti
variable {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S}

private theorem large (p : ℕ) [h : Fact p.Prime] (n : ℕ) : n ≤ p ^ n :=
  (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left h.out.two_le _)

private theorem clear {x y : R} {m r : ℕ} (h : d ^ m * x = d ^ m * y) (e : m ≤ r) :
    (d * x) ^ r = (d * y) ^ r := by
  rw [mul_pow, mul_pow, ← sub_eq_zero, ← mul_sub]
  obtain ⟨a, ha⟩ := pow_dvd_pow d e
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow x y r
  rw [ha, hb, mul_mul_mul_comm, mul_sub, h, sub_self, zero_mul]

local notation "U" => Localization.Away d
local notation "j" => algebraMap R (U)

private theorem localized (p : ℕ) [Fact p.Prime] {x : R} {n : ℕ}
    (hf : ArcUntilt.Covers d f) (hx : f d ^ n ∣ f x) :
    ∃ (k : ℕ) (y : R), j ((d ^ 2 * x) ^ p ^ k) = j (d ^ (n * p ^ k) * y) := by
  let s := IsLocalization.Away.invSelf d (S := U)
  have hs : s * j d = 1 := (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf d)
  let w := j (d * x) * s ^ n
  have hw : w * j d ^ n = j (d * x) := by
    dsimp only [w]
    rw [mul_assoc, ← mul_pow, hs, one_pow, mul_one]
  have h1 : f d ^ (n+1) ∣ f (d*x) := by
    rw [pow_succ', map_mul]
    exact mul_dvd_mul_left _ hx
  have hi := TiltBound.integral hf h1 w hw (IsLocalization.Away.algebraMap_isUnit _)
  obtain ⟨k, hk⟩ := mem_awayCompleteIntegralClosure.mp
    (show w ∈ awayCompleteIntegralClosure d (U) from integralClosure_le_awayCompleteIntegralClosure hi)
  obtain ⟨a, ha⟩ := hk (p^k)
  rw [Algebra.smul_def, map_pow] at ha
  refine ⟨k, d ^ (p ^ k - k) * a, ?_⟩
  have he : j (d ^ (p ^ k - k) * a) = (j d * w) ^ p ^ k := by
    rw [map_mul, ha, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (large p k), mul_pow (j d) w]
  rw [map_mul, he, map_pow, map_pow, pow_mul, ← mul_pow, mul_comm (j d ^ n), mul_assoc, hw,
    ← map_mul, ← mul_assoc, sq]

/-- Divisibility reflects after taking a power and paying three powers
of the parameter. The exponent can absorb arbitrary parameter torsion. -/
public theorem reflect (p : ℕ) [Fact p.Prime] {x : R} {n : ℕ}
    (hf : ArcUntilt.Covers d f) (hx : f d ^ n ∣ f x) :
    ∃ k : ℕ, d ^ (n * p ^ k) ∣ (d ^ 3 * x) ^ p ^ k := by
  obtain ⟨k, y, hy⟩ := localized p hf hx
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq d hy
  have h := clear hm ((large p m).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.le_add_left m k)))
  refine ⟨k + (k+m), ?_⟩
  have hd : d ^ (n * p ^ (k + (k+m))) ∣ (d * (d ^ (n * p ^ k) * y)) ^ p ^ (k+m) := by
    rw [pow_add, ← Nat.mul_assoc, pow_mul]
    exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  rw [← h] at hd
  apply hd.trans
  rw [pow_add p k (k+m), pow_mul]
  apply pow_dvd_pow_of_dvd
  rw [show d ^ 3 * x = d * (d ^ 2 * x) by rw [← mul_assoc, ← pow_succ'], mul_pow d (d ^ 2 * x)]
  exact mul_dvd_mul_right (dvd_pow_self d (pow_ne_zero k (Fact.out : p.Prime).ne_zero)) _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
