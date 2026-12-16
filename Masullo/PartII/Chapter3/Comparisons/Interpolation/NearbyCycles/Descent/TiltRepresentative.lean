module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSquares

/-! Complete II.3.8.4.1. Calculus of individual approximations
and reflection from a cover of the top ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

variable {t q k : ℕ} {x : R}

/-- An individual representative at fixed scale. -/
@[expose] public def Fits {R S : Type u} [CommRing R] [CommRing S] (d : R)
    (f : R →+* S) (z : S) (t q : ℕ) (x : R) : Prop :=
  f d ^ (3*q) ∣ f x - f d ^ t * z ^ q

/-- A map of diagrams carries approximations to approximations. -/
public theorem Fits.map {A T : Type u} [CommRing A] [CommRing T]
    (h : Fits d f z t q x) (i : R →+* A) {g : A →+* T} (l : S →+* T)
    (he : l.comp f = g.comp i) : Fits (i d) g (l z) t q (i x) := by
  have he' (a : R) : l (f a) = g (i a) := RingHom.congr_fun he a
  unfold Fits at *
  have hh := map_dvd l h
  rw [map_pow, he', map_sub, he', map_mul, map_pow, he', map_pow] at hh
  exact hh

/-- A correction at the precision of an approximation is harmless. -/
public theorem Fits.correct (h : Fits d f z t q x) (a : R) :
    Fits d f z t q (x - d ^ (3*q) * a) := by
  unfold Fits at *
  rw [map_sub, map_mul, map_pow, sub_right_comm]
  exact dvd_sub h (dvd_mul_right _ _)

include hp in
/-- An exponent increase by three exactly balances the cost of
reflecting divisibility from the overlap. -/
public theorem Fits.bump (h : Fits d f z t q x) (hs : (p : S) = 0) (n : ℕ) :
    Fits d f z ((3+t)*p^n) (q*p^n) ((d^3*x)^p^n) := by
  have h0 : f d ^ (3*q) ∣ f (d^3*x) - f d ^ (3+t) * z ^ q := by
    rw [map_mul, map_pow, pow_add, mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right h _
  have h1 := raise p hs h0 n
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc, ← map_pow f (d^3*x)] at h1
  exact h1

include hp in
/-- If a single candidate works after a punctured cover of the target,
another Frobenius power makes it work on the original target. -/
public theorem finish {T : Type u} [CommRing T] {l : S →+* T} (hs : (p : S) = 0)
    (hl : ArcUntilt.Covers (f d) l) (ht : t + 3 < p^k)
    (h : l (f d) ^ (3 * p^k) ∣ l (f x - f d ^ t * z ^ p^k)) : Good p d f z := by
  rcases subsingleton_or_nontrivial S with h0 | h0
  · exact ⟨k, t, by omega, x, by rw [Subsingleton.elim (f x) (f d ^ t * z ^ p^k), sub_self]; exact dvd_zero _⟩
  let : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hs
  obtain ⟨r, hr⟩ := reflect p hl h
  refine ⟨k+r, (3+t) * p^r, ?_, (d^3*x)^p^r, ?_⟩
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.out.pos _)
  · rw [mul_sub, sub_pow_char_pow, ← mul_assoc (f d ^ 3) (f d ^ t), ← pow_add,
      mul_pow (_ ^ (3+t)), ← pow_mul, ← pow_mul, Nat.mul_assoc, ← pow_add p k r] at hr
    rw [map_pow, map_mul, map_pow]
    exact hr

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
