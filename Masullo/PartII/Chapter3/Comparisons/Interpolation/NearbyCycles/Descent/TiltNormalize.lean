module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltClosed

/-! Complete II.3.8.4.1. Removing a scale-dependent denominator by
valuation bounds and killing the remaining parameter torsion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]
    {d : R} {f : R →+* S}

private theorem cancel {A : Type*} [CommRing A] [IsReduced A] {a x : A} {k n : ℕ}
    (h : a ^ (k+n) ∣ a ^ k * x) : a ^ n ∣ a * x := by
  obtain ⟨b, hb⟩ := h
  rw [pow_add, mul_assoc] at hb
  have hz : a ^ k * (x - a ^ n * b) = 0 := by rw [mul_sub, hb, sub_self]
  have he : a * (x - a ^ n * b) = 0 := by
    refine IsReduced.eq_zero _ ⟨k+1, ?_⟩
    rw [mul_pow, pow_succ a, pow_succ' (_ - _), mul_mul_mul_comm, hz, zero_mul]
  rw [mul_sub, sub_eq_zero] at he
  exact ⟨a * b, he.trans (mul_left_comm _ _ _)⟩

include hp in
/-- A lift with denominator d^k to precision k+1+n produces a lift
with fixed denominator d³ to precision n. The initial exponent k
may be arbitrarily large. -/
public theorem normalize (hf : ArcUntilt.Covers d f) {k n : ℕ} {x : R} {y : S}
    (hx : f d ^ (k+1+n) ∣ f x - f d ^ k * y) :
    ∃ w, f d ^ n ∣ f w - f d ^ 3 * y := by
  have hd : f d ^ k ∣ f x := by
    have h0 : f d ^ k ∣ f x - f d ^ k * y :=
      (pow_dvd_pow _ (by omega : k ≤ k+1+n)).trans hx
    simpa only [sub_add_cancel] using dvd_add h0 (dvd_mul_right (f d ^ k) y)
  have h1 : f d ^ (k+2) ∣ f (d ^ 2 * x) := by
    rw [map_mul, map_pow, pow_add, mul_comm (f d ^ k)]
    exact mul_dvd_mul_left _ hd
  obtain ⟨w, hw⟩ := bound (p := p) hf h1
  have he : f d ^ (k+1) * f w = f d ^ 3 * f x := by
    rw [← map_pow, ← map_mul, ← hw, map_mul, map_mul, map_pow, ← mul_assoc, ← pow_succ']
  have h2 : f d ^ (k+1+n) ∣ f d ^ (k+1) * (f w - f d ^ 2 * y) := by
    rw [mul_sub, he, ← mul_assoc, ← pow_add, show k+1+2 = 3+k by omega, pow_add _ 3 k,
      mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right hx _
  have hred : IsReduced S := by
    apply (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr
    intro z hz
    exact (PerfectRing.bijective_frobenius (R := S) (p := p)).injective
      (hz.trans (zero_pow hp.out.ne_zero).symm)
  refine ⟨d * w, ?_⟩
  have hc := cancel h2
  rw [mul_sub, ← mul_assoc, ← pow_succ'] at hc
  rw [map_mul]
  exact hc


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
