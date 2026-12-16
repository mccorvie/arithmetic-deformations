module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRepresentative

/-! Complete II.3.8.4.1. A compatible change on each side of
a two-chart diagram can be corrected to an exactly equal pair. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

variable {A B C T U : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T] [CommRing U]
    {i : R →+* A} {j : R →+* B} {a : A →+* C} {b : B →+* C}
    {g : A →+* T} {l : S →+* T} {h : B →+* U} {r : S →+* U}
    {t q : ℕ} {x : A} {y : B}

/-- The algebraic properties of a binary cover needed for approximation.
No flatness or separatedness of any of these rings is assumed. -/
public structure Charts (i : R →+* A) (j : R →+* B) (a : A →+* C) (b : B →+* C) : Prop where
  comm : a.comp i = b.comp j
  joint : Joint i j
  split : ∀ w : C, ∃ u v, a u - b v = w
  glue : ∀ x y, a x = b y → ∃ w, i w = x ∧ j w = y

private theorem compare {D : Type u} [CommRing D] {e : C →+* D} {m : S →+* D}
    (ch : Charts i j a b) (s : Square f i g l) (u : Square f j h r)
    (sc : Square f (a.comp i) e m)
    (hx : Fits (i d) g (l z) t q x) (hy : Fits (j d) h (r z) t q y) :
    e (a (i d)) ^ (3*q) ∣ e (a x - b y) := by
  obtain ⟨v, hv, hv'⟩ := s.extend D (e.comp a) m sc.comm
  obtain ⟨w, hw, hw'⟩ := u.extend D (e.comp b) m (by
    rw [sc.comm, ch.comm]; rfl)
  have h1 := hx.map a v (g := e) hv
  have h2 := hy.map b w (g := e) hw
  rw [show v (l z) = m z from RingHom.congr_fun hv' z] at h1
  rw [show w (r z) = m z from RingHom.congr_fun hw' z,
    show b (j d) = a (i d) from RingHom.congr_fun ch.comm.symm d] at h2
  unfold Fits at h1 h2
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h1 h2

/-- Two local approximations can be made to agree exactly over the
overlap. Reflection costs three orders before the new Frobenius power. -/
public theorem Charts.patch (p : ℕ) [Fact p.Prime] (ch : Charts i j a b)
    (s : Square f i g l) (u : Square f j h r) (hf : ArcUntilt.Covers d f)
    (hr : (p : R) = 0) (hx : Fits (i d) g (l z) t q x) (hy : Fits (j d) h (r z) t q y) :
    ∃ (n : ℕ) (w : R), Fits (i d) g (l z) ((3+t)*p^n) (q*p^n) (i w) ∧
      Fits (j d) h (r z) ((3+t)*p^n) (q*p^n) (j w) := by
  obtain ⟨D, _, e, m, sc⟩ := square f (a.comp i)
  obtain ⟨n, c, hc⟩ := reflect p (sc.cover hf) (compare ch s u sc hx hy)
  have hs : (p : S) = 0 := by rw [← map_natCast f, hr, map_zero]
  have ht : (p : T) = 0 := by rw [← map_natCast l, hs, map_zero]
  have hu : (p : U) = 0 := by rw [← map_natCast r, hs, map_zero]
  obtain ⟨c₁, c₂, he⟩ := ch.split c
  let X := ((i d)^3 * x)^p^n
  let Y := ((j d)^3 * y)^p^n
  let N := 3*(q*p^n)
  have eq : a X - b Y = a (i d) ^ N * (a c₁ - b c₂) := by
    rw [he]
    change (a (i d) ^ 3 * (a x - b y)) ^ p^n = a (i d) ^ (3*q*p^n) * c at hc
    rcases subsingleton_or_nontrivial C with hC | hC
    · exact Subsingleton.elim _ _
    let : CharP C p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (a.comp i), hr, map_zero])
    unfold X Y N
    rw [map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
      show b (j d) = a (i d) from RingHom.congr_fun ch.comm.symm d]
    rw [mul_sub, sub_pow_char_pow, Nat.mul_assoc] at hc
    exact hc
  have eq' : a (X - i d ^ N * c₁) = b (Y - j d ^ N * c₂) := by
    rw [map_sub, map_sub, map_mul, map_mul, map_pow a (i d), map_pow b (j d),
      show b (j d) = a (i d) from RingHom.congr_fun ch.comm.symm d, ← sub_eq_zero,
      sub_sub_sub_comm, eq, mul_sub, sub_self]
  obtain ⟨w, hw, hw'⟩ := ch.glue _ _ eq'
  refine ⟨n, w, ?_, ?_⟩
  · rw [hw]
    exact (hx.bump ht n).correct c₁
  · rw [hw']
    exact (hy.bump hu n).correct c₂

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
