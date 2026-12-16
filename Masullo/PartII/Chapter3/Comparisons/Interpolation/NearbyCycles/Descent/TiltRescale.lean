module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSum

/-! Complete II.3.8.4.1. Removing an arbitrary denominator
without using perfection of either ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

include hp in
private theorem cancel (hs : (p : S) = 0) {k t m : ℕ} {x : R}
    (ht : 1+t < p^k)
    (hx : f d ^ (m+3*p^k) ∣ f d ^ m * (f x - f d ^ t * z ^ p^k)) :
    Good p d f z := by
  have hc := cancel_power hs hx
  refine ⟨k+m, (1+t)*p^m, ?_, (d*x)^p^m, ?_⟩
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right ht (pow_pos hp.out.pos _)
  rw [← mul_assoc (f d) (f d ^ t), ← pow_succ', mul_pow (_ ^ (t+1)), ← pow_mul,
    ← pow_mul, Nat.mul_assoc, ← pow_add p k m] at hc
  rw [map_pow, map_mul, Nat.add_comm 1 t]
  exact hc

include hp in
private theorem adjust (hf : ArcUntilt.Covers d f) {m : ℕ} {x : R}
    (h : f d ^ m ∣ f x) :
    ∃ (k t : ℕ) (w : R), 1+t < p^k ∧ d ^ t * x ^ p^k = d ^ (m*p^k) * w := by
  have h₁ : f d ^ (m*p^3) ∣ f (x ^ p^3) := by
    rw [map_pow, pow_mul]
    exact pow_dvd_pow_of_dvd h _
  obtain ⟨r, w, hw⟩ := reflect p hf h₁
  refine ⟨3+r, 3*p^r, w, ?_, ?_⟩
  · rw [pow_add]
    have h2 := Nat.pow_le_pow_left hp.out.two_le 3
    have h3 := Nat.mul_le_mul_right (p^r) h2
    have := pow_pos hp.out.pos r
    norm_num at h3
    omega
  · rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc, ← pow_add p 3 r] at hw
    exact hw

include hp in
/-- An arbitrary denominator with three spare orders suffices over
every intermediate cover, with no reducedness assumption. -/
public theorem of_order (hf : ArcUntilt.Covers d f) (hs : (p : S) = 0)
    {m : ℕ} {x : R} (h : f d ^ (m+3) ∣ f x - f d ^ m * z) :
    Good p d f z := by
  have hd : f d ^ m ∣ f x := by
    have h' := (pow_dvd_pow _ (Nat.le_add_right m 3)).trans h
    simpa only [sub_add_cancel] using dvd_add h' (dvd_mul_right (f d ^ m) z)
  obtain ⟨k, t, w, ht, hw⟩ := adjust (p := p) hf hd
  apply cancel hs (x := w) (m := m*p^k) ht
  have he := raise p hs h k
  rw [mul_pow, ← pow_mul, Nat.add_mul] at he
  have h₁ : f d ^ t * f x ^ p^k = f d ^ (m*p^k) * f w := by
    rw [← map_pow, ← map_pow, ← map_mul, hw, map_mul, map_pow]
  have h₂ := dvd_mul_of_dvd_right he (f d ^ t)
  rw [mul_sub, h₁, mul_left_comm (f d ^ t), ← mul_sub] at h₂
  exact h₂

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
