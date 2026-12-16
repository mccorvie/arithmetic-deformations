module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltOverlap
import Mathlib.Algebra.Divisibility.Prod

/-! Complete II.3.8.4.1. Binary patching for approximations. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

variable {A B C T U : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T] [CommRing U]
    {i : R →+* A} {j : R →+* B} {a : A →+* C} {b : B →+* C}
    {g : A →+* T} {l : S →+* T} {h : B →+* U} {r : S →+* U}

private theorem atTarget {q t : ℕ} {w : R} (s : Square f i g l)
    (hx : Fits (i d) g (l z) t q (i w)) :
    l (f d) ^ (3*q) ∣ l (f w - f d ^ t * z ^ q) := by
  have he (x : R) : l (f x) = g (i x) := RingHom.congr_fun s.comm x
  rw [map_sub, map_mul, map_pow, map_pow, he, he]
  exact hx

include hp in
/-- Gluing two approximations on a pair of compatible squares. -/
public theorem Charts.descend (ch : Charts i j a b) (s : Square f i g l) (u : Square f j h r)
    (hf : ArcUntilt.Covers d f) (hr : (p : R) = 0)
    (h1 : Good p (i d) g (l z)) (h2 : Good p (j d) h (r z)) : Good p d f z := by
  have hs : (p : S) = 0 := by rw [← map_natCast f, hr, map_zero]
  have ht : (p : T) = 0 := by rw [← map_natCast l, hs, map_zero]
  have hu : (p : U) = 0 := by rw [← map_natCast r, hs, map_zero]
  obtain ⟨k, t, hk, xh, yh⟩ := synchronize ht hu h1 h2
  obtain ⟨x, hx⟩ := xh
  obtain ⟨y, hy⟩ := yh
  obtain ⟨n, w, h₁, h₂⟩ := ch.patch p s u hf hr
    (show Fits (i d) g (l z) t (p^k) x from hx)
    (show Fits (j d) h (r z) t (p^k) y from hy)
  have hkt : (3+t)*p^n + 3 < p^(k+n) := by
    rw [pow_add]
    have H := Nat.mul_lt_mul_of_pos_right
      (show 3+t+3 < p^k by omega) (pow_pos hp.out.pos n)
    rw [Nat.add_mul] at H
    have := pow_pos hp.out.pos n
    omega
  apply finish (x := w) hs (ch.joint.cover s u _) hkt
  rw [pow_add p k n, prod_dvd_iff]
  exact ⟨atTarget s h₁, atTarget u h₂⟩

/-- The approximation holds after a specified change of the source
and any compatible change of the target preserving coverage. -/
@[expose] public def Over (p : ℕ) {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    (d : R) (f : R →+* S) (z : S) (i : R →+* A) : Prop :=
  ∀ (T : Type u) [CommRing T] (g : A →+* T) (l : S →+* T),
    l.comp f = g.comp i → ArcUntilt.Covers (i d) g → Good p (i d) g (l z)

include hp in
/-- To construct an approximation it suffices to do so after a binary
cover satisfying the algebraic chart conditions. -/
public theorem Charts.good (ch : Charts i j a b) (hf : ArcUntilt.Covers d f)
    (hr : (p : R) = 0) (h1 : Over p d f z i) (h2 : Over p d f z j) : Good p d f z := by
  obtain ⟨T, _, g, l, s⟩ := square f i
  obtain ⟨U, _, h, r, u⟩ := square f j
  exact ch.descend s u hf hr (h1 T g l s.comm (s.cover hf)) (h2 U h r u.comm (u.cover hf))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
