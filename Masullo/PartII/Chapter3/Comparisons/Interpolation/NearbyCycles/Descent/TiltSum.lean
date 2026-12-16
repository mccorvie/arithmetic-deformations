module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPivot

/-! Complete II.3.8.4.1. Addition of approximations and a
power argument that clears torsion in intermediate rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

include hp in
/-- A lift modulo the cube of the parameter gives an approximation. -/
public theorem direct {x : R} (h : f d ^ 3 ∣ f x - z) : Good p d f z := by
  exact ⟨0, 0, by simp, x, by simpa only [pow_zero, pow_one, one_mul, Nat.mul_one] using h⟩

include hp in
/-- Approximations are stable under addition after a common change of
scale. This also applies to rings with nilpotents. -/
public theorem Good.add (hs : (p : S) = 0) {y : S}
    (h : Good p d f z) (h' : Good p d f y) : Good p d f (z+y) := by
  obtain ⟨k, t, ht, ⟨x, hx⟩, w, hw⟩ := synchronize hs hs h h'
  refine ⟨k, t, by omega, x+w, ?_⟩
  rcases subsingleton_or_nontrivial S with he | he
  · exact ⟨0, Subsingleton.elim _ _⟩
  let : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hs
  rw [map_add, add_pow_char_pow, mul_add, add_sub_add_comm]
  exact dvd_add hx hw

include hp in
/-- Any fixed loss from a failure of cancellation can be absorbed
in the exponent by increasing the Frobenius power. -/
public theorem cancel_power (hs : (p : S) = 0) {a b c : S} {m n : ℕ}
    (h : a ^ (m+n) ∣ a ^ m * (b - c)) :
    a ^ (n*p^m) ∣ (a*b) ^ p^m - (a*c) ^ p^m := by
  obtain ⟨v, hv⟩ := h
  have hz : a ^ m * (b - c - a ^ n * v) = 0 := by
    rw [mul_sub, hv, pow_add, mul_assoc, sub_self]
  have he : m ≤ p ^ m :=
    (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hp.out.two_le _)
  have hw : (a * (b - c - a ^ n * v)) ^ p^m = 0 := by
    obtain ⟨u, hu⟩ := pow_dvd_pow a he
    obtain ⟨w, hw⟩ := dvd_pow_self (b - c - a ^ n * v) (pow_ne_zero m hp.out.ne_zero)
    rw [mul_pow, hu, hw, mul_mul_mul_comm, hz, zero_mul]
  rcases subsingleton_or_nontrivial S with h0 | h0
  · exact ⟨0, Subsingleton.elim _ _⟩
  let : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hs
  rw [mul_sub, mul_sub, sub_pow_char_pow, sub_eq_zero, sub_pow_char_pow] at hw
  rw [hw, pow_mul]
  exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
