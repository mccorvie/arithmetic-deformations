module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltScale

/-! Complete II.3.8.4.1. Reflecting divisibility by any factor
of a power of d with arbitrarily small fractional loss. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


variable {R S : Type u} [CommRing R] [CommRing S] {d a b : R} {f : R →+* S}
    {p : ℕ} [hp : Fact p.Prime]

include hp in
private theorem clear {x y : R} {m : ℕ} (h : d ^ m * x = d ^ m * y) :
    (d*x) ^ p^m = (d*y) ^ p^m := by
  have he : m ≤ p ^ m :=
    (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hp.out.two_le _)
  obtain ⟨a, ha⟩ := pow_dvd_pow d he
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow x y (p^m)
  rw [mul_pow, mul_pow, ← sub_eq_zero, ← mul_sub, ha, hc, mul_mul_mul_comm,
    mul_sub, h, sub_self, zero_mul]

private theorem factor (p : ℕ) [h : Fact p.Prime] (hf : ArcUntilt.Covers d f)
    {n : ℕ} (hb : f d ^ n ∣ f b) (K : ℕ) :
    ∃ k t : ℕ, (1+t)*K < p^k ∧ d ^ (n*p^k) ∣ d ^ t * b ^ p^k := by
  let e := 4*K
  have he : f d ^ (n*p^e) ∣ f (b ^ p^e) := by
    rw [map_pow, pow_mul]
    exact pow_dvd_pow_of_dvd hb _
  obtain ⟨r, hr⟩ := TiltSpread.reflect p hf he
  refine ⟨e+r, 3*p^r, ?_, ?_⟩
  · rw [pow_add]
    have hq : 4*K < p^e := (Nat.lt_two_pow_self (n := e)).trans_le
      (Nat.pow_le_pow_left h.out.two_le _)
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hq (pow_pos h.out.pos r))
    rw [Nat.mul_right_comm 4 K]
    apply Nat.mul_le_mul_right
    have := pow_pos h.out.pos r
    omega
  · rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc, ← pow_add p e r] at hr
    exact hr

private theorem scaled {n : ℕ} (ha : a ∣ d ^ n) (hb : f a ∣ f b)
    (hf : ArcUntilt.Covers d f) (p : ℕ) [Fact p.Prime] (K : ℕ) :
    ∃ k t : ℕ, (1+t)*K < p^k ∧ ∃ w, d ^ (n*p^k) * (d^t * b ^ p^k) =
      d ^ (n*p^k) * (a ^ p^k * w) := by
  obtain ⟨c, hc⟩ := ha
  have h : f d ^ n ∣ f (c*b) := by
    rw [← map_pow, hc, map_mul, map_mul, mul_comm (f a)]
    exact mul_dvd_mul_left _ hb
  obtain ⟨k, t, ht, w, hw⟩ := factor p hf h K
  refine ⟨k, t, ht, w, ?_⟩
  rw [mul_pow, mul_left_comm] at hw
  rw [pow_mul, hc, mul_pow, mul_assoc, hw, mul_left_comm _ (a ^ p^k),
    ← mul_assoc, ← mul_pow, ← hc, ← pow_mul, mul_assoc]

/-- For every K one can reflect divisibility by a factor of dⁿ after
taking p-power roots formally, at a loss below 1/K. No regularity or
completeness assumption on the intermediate base is needed. -/
public theorem reflect_factor (p : ℕ) [h : Fact p.Prime] (hf : ArcUntilt.Covers d f)
    {n : ℕ} (ha : a ∣ d ^ n) (hb : f a ∣ f b) (K : ℕ) :
    ∃ k t : ℕ, t*K < p^k ∧ a ^ p^k ∣ d ^ t * b ^ p^k := by
  obtain ⟨k, t, ht, w, hw⟩ := scaled ha hb hf p K
  let m := n*p^k
  have he := clear (p := p) hw
  refine ⟨k+m, (1+t)*p^m, ?_, (d*w) ^ p^m, ?_⟩
  · rw [Nat.mul_right_comm, pow_add]
    exact Nat.mul_lt_mul_of_pos_right ht (pow_pos h.out.pos _)
  rw [pow_add, pow_mul d, pow_mul b, pow_mul a, ← mul_pow, ← mul_pow,
    pow_add d 1 t, pow_one, mul_assoc, mul_left_comm _ d w]
  exact he

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
