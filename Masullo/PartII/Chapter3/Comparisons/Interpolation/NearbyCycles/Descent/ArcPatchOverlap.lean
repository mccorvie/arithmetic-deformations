module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatchDetect

/-! Complete II.3.8.4.1. Agreement after passage from the cover to the
punctured overlap and back to the base. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
universe u

open Completed TiltSpread
variable {p : ℕ} {R S A B C T U : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    [CommRing T] [CommRing U]
    {i : R →+* A} {j : R →+* B} {a : A →+* C} {b : B →+* C}
    {f : R →+* S} {g : A →+* T} {h : B →+* U} {l : S →+* T} {r : S →+* U}

local notation:max "K(" D "," q ")" => AdicCompletion (Ideal.span {((q : ℕ) : D)}) D
local notation:max "η(" D "," q ")" => algebraMap D K(D,q)
local notation:max "α(" v "," q ")" => adicHom v (map_natCast v q)
local notation:max "π(" v "," q ")" => punctureMap v (map_natCast v q)

local notation:max "L(" D "," q ")" => Localization.Away (η(D,q) (q : D))
local notation:max "λ₀(" D "," q ")" => algebraMap K(D,q) L(D,q)

private theorem along {D : Type u} [CommRing D] {v : T →+* D} {k : C →+* D}
    {e : L(A,p)} {z : S} {m : ℕ} (ev : v.comp g = k.comp a)
    (he : (p : L(T,p)) ^ m * π(g,p) e = into (p:T) (l z)) :
    (p : L(D,p)) ^ m * π(k,p) (π(a,p) e) = into (p:D) (v.comp l z) := by
  have he' := congrArg π(v,p) he
  rw [map_mul, map_pow, map_natCast π(v,p), comm p ev, punctureMap_into] at he'
  exact he'

/-- The two lifts necessarily agree on the overlap, since they
agree after passing to the same cover there. -/
public theorem overlap (ch : Charts i j a b) (s : Square f i g l) (t : Square f j h r)
    (hf : IsArcAt p f) {e : L(A,p)} {e' : L(B,p)} {m : ℕ} {z : S}
    (h₁ : IsIdempotentElem e) (h₂ : IsIdempotentElem e')
    (he : (p : L(T,p)) ^ m * π(g,p) e = into (p:T) (l z))
    (he' : (p : L(U,p)) ^ m * π(h,p) e' = into (p:U) (r z)) :
    π(a,p) e = π(b,p) e' := by
  obtain ⟨D, _, k, d, sq⟩ := square f (a.comp i)
  obtain ⟨v, hv, hv'⟩ := s.extend D (k.comp a) d sq.comm
  obtain ⟨w, hw, hw'⟩ := t.extend D (k.comp b) d (by
    rw [RingHom.comp_assoc, ← ch.comm]; exact sq.comm)
  apply detect (base sq hf) (h₁.map _) (h₂.map _)
  apply ((unit p D).pow m).mul_left_cancel
  rw [along hv he, along hw he', hv', hw']

/-- A scaled equality of an idempotent with a numerator may be
verified after a covering. -/
public theorem descend (hf : IsArcAt p f) {z : R} {m : ℕ}
    (hz : z*z = (p:R)^m * z) {e : L(R,p)} (he : IsIdempotentElem e)
    (ht : (p:L(S,p))^m * π(f,p) e = into (p:S) (f z)) :
    (p:L(R,p))^m * e = into (p:R) z := by
  let P := (p:L(R,p))^m
  have hu : IsUnit P := (unit p R).pow m
  obtain ⟨u, hu'⟩ := hu.exists_right_inv
  let y := u * into (p:R) z
  have hy : P * y = into (p:R) z := by
    unfold y
    rw [← mul_assoc, hu', one_mul]
  have hy' : IsIdempotentElem y := by
    have hc : into (p:R) z * into (p:R) z = P * into (p:R) z := by
      rw [← map_mul, hz, map_mul, map_pow, map_natCast (into (p:R))]
    rw [← hy, mul_mul_mul_comm] at hc
    exact (hu.mul hu).mul_left_cancel (hc.trans (mul_assoc P P y).symm)
  have ee : π(f,p) e = π(f,p) y := by
    apply ((unit p S).pow m).mul_left_cancel
    have hh := congrArg π(f,p) hy
    unfold P at hh
    rw [map_mul, map_pow, map_natCast π(f,p), punctureMap_into] at hh
    exact ht.trans hh.symm
  rw [detect hf he hy' ee]
  exact hy


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
