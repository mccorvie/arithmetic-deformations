module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSpread

/-! Complete II.3.8.4.1. Keeping positive precision through a finite
number of changes of ring and Frobenius powers. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

/-- A local lift at scale q, with denominator exponent t. -/
@[expose] public def Near {R S : Type u} [CommRing R] [CommRing S] (d : R)
    (f : R →+* S) (z : S) (t q : ℕ) : Prop :=
  ∃ x, f d ^ (3*q) ∣ f x - f d ^ t * z ^ q

/-- Positive room to increase the denominator, keeping two orders
of precision after taking the root at the end. -/
@[expose] public def Good (p : ℕ) {R S : Type u} [CommRing R] [CommRing S] (d : R)
    (f : R →+* S) (z : S) : Prop :=
  ∃ k t : ℕ, t < p^k ∧ Near d f z t (p^k)

variable {t q : ℕ}

/-- Padding the denominator preserves an approximation at fixed scale. -/
public theorem Near.pad {u : ℕ} (h : Near d f z t q) (hu : t ≤ u) : Near d f z u q := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  refine ⟨d ^ v * x, ?_⟩
  rw [map_mul, map_pow, Nat.add_comm t, pow_add, mul_assoc, ← mul_sub]
  exact dvd_mul_of_dvd_right hx _

/-- Frobenius respects the approximation even on an intermediate ring
where the Frobenius endomorphism need not be bijective. -/
public theorem raise (p : ℕ) [hp : Fact p.Prime] (hs : (p : S) = 0)
    {a b c : S} {n : ℕ} (h : a ^ n ∣ b - c) (k : ℕ) :
    a ^ (n * p^k) ∣ b ^ p^k - c ^ p^k := by
  rcases subsingleton_or_nontrivial S with he | he
  · rw [Subsingleton.elim (b ^ p^k - c ^ p^k) (0 : S)]
    exact dvd_zero _
  let : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hs
  rw [pow_mul]
  have hw := map_dvd (iterateFrobenius S p k) h
  rw [map_sub, iterateFrobenius_def, iterateFrobenius_def, iterateFrobenius_def] at hw
  exact hw

include hp in
/-- All exponents can be scaled by a common Frobenius power. -/
public theorem Near.scale (hs : (p : S) = 0) (h : Near d f z t q) (r : ℕ) :
    Near d f z (t * p^r) (q * p^r) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x ^ p^r, ?_⟩
  have hw := raise p hs hx r
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc, ← map_pow f x] at hw
  exact hw

include hp in
private theorem expand (hs : (p : S) = 0) {k N : ℕ} (h : Near d f z t (p^k))
    (ht : t < p^k) (hN : k+6 ≤ N) :
    ∃ u, u+6 < p^N ∧ Near d f z u (p^N) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_assoc]
  have he : 6 < p ^ (6+i) := lt_of_lt_of_le (Nat.lt_two_pow_self (n := 6))
    ((Nat.pow_le_pow_left hp.out.two_le _).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right _ _)))
  rw [pow_add]
  refine ⟨t * p ^ (6+i), ?_, h.scale hs _⟩
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (p ^ (6+i)) ht)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left he _

include hp in
/-- Synchronize the scales of two approximations with six orders
available for the overlap and the final reflection. -/
public theorem synchronize {A B : Type u} [CommRing A] [CommRing B]
    {e : A} {g : A →+* B} {y : B} (hs : (p : S) = 0) (hb : (p : B) = 0)
    (h : Good p d f z) (h' : Good p e g y) :
    ∃ k t, t+6 < p^k ∧ Near d f z t (p^k) ∧ Near e g y t (p^k) := by
  obtain ⟨k, a, ha, h⟩ := h
  obtain ⟨l, b, hb', h'⟩ := h'
  let N := k + l + 6
  obtain ⟨u, hu, h1⟩ := expand hs h ha (show k + 6 ≤ N by unfold N; omega)
  obtain ⟨v, hv, h2⟩ := expand hb h' hb' (show l + 6 ≤ N by unfold N; omega)
  exact ⟨N, max u v, by omega, h1.pad (le_max_left _ _), h2.pad (le_max_right _ _)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
