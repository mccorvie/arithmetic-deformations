module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltIntegral
import Mathlib.RingTheory.Henselian
import StacksFrontier.RingTheory.Henselian.Pair.Criteria.Characterizations
import Mathlib.Tactic.Ring

/-! Complete II.3.8.4.1, p. 211. Lifting approximate generic idempotents
along an arc cover by Henselian reduction in the integral closure. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen

universe u

variable {p : ℕ} {R S U D : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing D]

section
open Polynomial

private theorem integral_of_defect [Algebra R U] {a : U}
    (h : IsIntegral R (a * a - a)) : IsIntegral R a := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
    have := Module.subsingleton R U
    rw [Subsingleton.elim a (algebraMap R U 0)]
    exact isIntegral_algebraMap
  | inr hR =>
    apply IsIntegral.of_aeval_monic (p := (X ^ 2 - X : R[X]))
    · apply monic_X_pow_sub
      rw [degree_X]
      exact_mod_cast one_lt_two
    · rw [natDegree_X_pow_sub_X one_lt_two]
      exact two_ne_zero
    · rw [map_sub, map_pow, aeval_X, pow_two]
      exact h

private theorem bijective [IsAdicComplete (Ideal.span {(p : R)}) R]
    (B : Type u) [CommRing B] [Algebra R B] [Algebra.IsIntegral R B] :
    InducesBijectionOnIdempotents (Ideal.span {(p : B)}) := by
  have HH : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra.IsIntegral R T],
      InducesBijectionOnIdempotents ((Ideal.span {(p : R)}).map (algebraMap R T)) :=
    ((henselianPair_tfae.{u,u} R (Ideal.span {(p : R)})).out 1 4).mp
      (henselianPair_of_henselianRing _ _)
  have h := HH B
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem lift_integral [Algebra R U] [IsAdicComplete (Ideal.span {(p : R)}) R]
    {a b : U} (hb : IsIntegral R b) (h : a * a - a = (p : U) * b) :
    ∃ z : U, IsIdempotentElem z ∧ ∃ c : U, IsIntegral R c ∧ z - a = (p : U) * c := by
  have ha : IsIntegral R a := by
    apply integral_of_defect
    rw [h, ← map_natCast (algebraMap R U)]
    exact isIntegral_algebraMap.mul hb
  let B := integralClosure R U
  let A : B := ⟨a, ha⟩
  let I := Ideal.span {(p : B)}
  have hi : IsIdempotentElem (Ideal.Quotient.mk I A) := by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.mpr ⟨⟨b, hb⟩, ?_⟩
    apply Subtype.ext
    exact h
  obtain ⟨⟨z, hz⟩, he⟩ := (bijective (R := R) (p := p) B).2 ⟨_, hi⟩
  have hm : z - A ∈ I := Ideal.Quotient.eq.mp (congrArg Subtype.val he)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨z, hz.map (algebraMap B U), c, c.property, congrArg Subtype.val hc⟩

private theorem eq_integral [Algebra R U] [IsAdicComplete (Ideal.span {(p : R)}) R]
    {z e b : U} (hz : IsIdempotentElem z) (he : IsIdempotentElem e)
    (hb : IsIntegral R b) (h : z - e = (p : U) * b) : z = e := by
  let B := integralClosure R U
  have int {t : U} (ht : IsIdempotentElem t) : IsIntegral R t := by
    apply integral_of_defect
    rw [ht.eq, sub_self]
    exact isIntegral_zero
  let Z : B := ⟨z, int hz⟩
  let E : B := ⟨e, int he⟩
  have hZ : IsIdempotentElem Z := Subtype.ext hz.eq
  have hE : IsIdempotentElem E := Subtype.ext he.eq
  have hh : (⟨Z, hZ⟩ : {t : B // IsIdempotentElem t}) = ⟨E, hE⟩ := by
    apply (bijective (R := R) (p := p) B).1
    apply Subtype.ext
    rw [idemMap_val, idemMap_val, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨⟨b, hb⟩, Subtype.ext h⟩
  exact congrArg (fun t => t.val.val) hh

end

section
variable [Algebra R U] [IsLocalization.Away (p : R) U]
  [Algebra S D] [IsLocalization.Away (p : S) D]

private theorem integral_of_image (f : R →+* S) (ha : IsArcAt p f)
    (g : U →+* D) (hg : ∀ x, g (algebraMap R U x) = algebraMap S D (f x))
    (z : U) (y : S) (h : g z = (p : D) * algebraMap S D y) : IsIntegral R z := by
  have hc : ArcUntilt.Covers (p : R) f := by
    intro V _ _ _ _ φ hn hu
    rw [map_natCast] at hn hu
    exact ha V hn hu φ
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (p : R) z
  have he : algebraMap S D (f x) = algebraMap S D ((p : S) ^ (n + 1) * y) := by
    rw [← hg, ← hx, map_mul, h, map_pow, map_natCast, map_natCast, map_mul, map_pow,
      map_natCast, pow_succ]
    ring
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (p : S) he
  apply TiltBound.integral hc (n := k+n) (x := (p : R)^k * x) _ z _
    (IsLocalization.Away.algebraMap_isUnit _)
  · rw [map_mul, map_pow, map_natCast, hk, ← mul_assoc, ← pow_add, Nat.add_assoc]
    exact dvd_mul_right _ _
  · rw [pow_add, mul_left_comm, hx, map_mul, map_pow]

end

section
variable [Algebra S D]

-- Powers of linear expressions in an idempotent stay linear.
private theorem linear_power (e : D) (he : IsIdempotentElem e) (a b : S) (k : ℕ) :
    ∃ c d : S, (algebraMap S D a + e * algebraMap S D b)^k =
      algebraMap S D c + e * algebraMap S D d := by
  induction k with
  | zero => exact ⟨1, 0, by rw [pow_zero, map_one, map_zero, mul_zero, add_zero]⟩
  | succ k ih =>
    obtain ⟨c, d, h⟩ := ih
    refine ⟨c*a, c*b + d*a + d*b, ?_⟩
    rw [pow_succ, h, map_mul, map_add, map_add, map_mul, map_mul, map_mul]
    calc
      _ = algebraMap S D c * algebraMap S D a +
          e * (algebraMap S D c * algebraMap S D b + algebraMap S D d * algebraMap S D a)
          + (e * e) * (algebraMap S D d * algebraMap S D b) := by ring
      _ = _ := by rw [he.eq]; ring

private theorem clear_power (e : D) (he : IsIdempotentElem e) (l : ℕ)
    (y : S) (hy : (p : D)^l * e = algebraMap S D y) (a b : S) :
    ∃ t : S, ((p : D) * (algebraMap S D a + e * algebraMap S D b))^(l+1) =
      (p : D) * algebraMap S D t := by
  obtain ⟨c, d, h⟩ := linear_power e he a b (l+1)
  refine ⟨(p : S)^l * c + y*d, ?_⟩
  rw [mul_pow, h, map_add, map_mul, map_pow, map_natCast, map_mul, ← hy, pow_succ]
  ring

end

section
variable [Algebra R U] [IsLocalization.Away (p : R) U]
  [Algebra S D] [IsLocalization.Away (p : S) D]

private theorem parameter_unit (R : Type u) [CommRing R] (p : ℕ)
    (U : Type u) [CommRing U] [Algebra R U] [IsLocalization.Away (p : R) U] :
    IsUnit (p : U) := by
  rw [← map_natCast (algebraMap R U)]
  exact IsLocalization.Away.algebraMap_isUnit _

private theorem divide_by_power (h : IsUnit (p : U)) (n : ℕ) (x : U) :
    ∃ a : U, (p : U)^n * a = x := by
  obtain ⟨v, hv⟩ := (h.pow n).exists_right_inv
  exact ⟨v * x, by rw [← mul_assoc, hv, one_mul]⟩

private theorem defect_image (e a b : D) (he : IsIdempotentElem e)
    (w : S) (ha : a = e + (p : D)^3 * algebraMap S D w)
    (hb : (p : D) * b = a * a - a) :
    b = (p : D) * (algebraMap S D ((p : S)^4 * w^2 - p*w)
      + e * algebraMap S D (2 * p * w)) := by
  apply (parameter_unit S p D).mul_right_inj.mp
  rw [hb, ha, map_sub, map_mul, map_pow, map_natCast, map_pow, map_mul, map_natCast,
    map_mul, map_mul, map_ofNat, map_natCast]
  calc
    _ = e * e - e + (p : D) * ((p : D) * ((p : D)^4 * algebraMap S D w ^ 2 -
        p * algebraMap S D w + e * (2 * p * algebraMap S D w))) := by ring
    _ = _ := by rw [he.eq, sub_self, zero_add]

private theorem lift_near [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsAdicComplete (Ideal.span {(p : S)}) S]
    (f : R →+* S) (ha : IsArcAt p f)
    (g : U →+* D) (hg : ∀ x, g (algebraMap R U x) = algebraMap S D (f x))
    (e : D) (he : IsIdempotentElem e) (l : ℕ) (y : S)
    (hy : (p : D)^l * e = algebraMap S D y)
    (a : U) (w : S) (hw : g a = e + (p : D)^3 * algebraMap S D w) :
    ∃ z : U, IsIdempotentElem z ∧ g z = e := by
  obtain ⟨b, hb⟩ := divide_by_power (parameter_unit R p U) 1 (a*a-a)
  rw [pow_one] at hb
  have hi : IsIntegral R b := by
    have h := congrArg g hb
    rw [map_mul, map_natCast, map_sub, map_mul] at h
    have him := defect_image e (g a) (g b) he w hw h
    obtain ⟨t, ht⟩ := clear_power e he l y hy ((p : S)^4 * w^2 - p*w) (2*p*w)
    apply IsIntegral.of_pow (Nat.succ_pos l)
    apply integral_of_image f ha g hg _ t
    rw [map_pow, him, ht]
  obtain ⟨z, hz, c, hc, hzc⟩ := lift_integral (p := p) hi hb.symm
  refine ⟨z, hz, eq_integral (p := p) (hz.map g) he
    ((hc.map_of_comp_eq f g (RingHom.ext fun x => (hg x).symm)).add
      (isIntegral_algebraMap (x := (p : S)^2 * w))) ?_⟩
  have h := congrArg g hzc
  rw [map_sub, hw, map_mul, map_natCast] at h
  rw [map_mul, map_pow, map_natCast]
  calc
    _ = (g z - (e + (p : D)^3 * algebraMap S D w)) + (p : D)^3 * algebraMap S D w := by ring
    _ = _ := by rw [h]; ring

end

section
variable [Algebra S D] [IsLocalization.Away (p : S) D]

private theorem fraction_idempotent (l : ℕ) (y : S) (hy : y*y = (p : S)^l * y)
    (e : D) (he : (p : D)^l * e = algebraMap S D y) : IsIdempotentElem e := by
  have hu := (parameter_unit S p D).pow l
  apply (hu.mul hu).mul_right_inj.mp
  calc
    _ = ((p : D)^l * e) * ((p : D)^l * e) := by ring
    _ = _ := by rw [he, ← map_mul, hy, map_mul, map_pow, map_natCast, ← he, mul_assoc]

private theorem near_fraction (l n : ℕ) (e a : D) (w : S)
    (h : (p : D)^l * ((p : D)^n * a) - (p : D)^n * ((p : D)^l * e) =
      (p : D)^(n+l+3) * algebraMap S D w) : a = e + (p : D)^3 * algebraMap S D w := by
  apply ((parameter_unit S p D).pow (n+l)).mul_right_inj.mp
  rw [pow_add, pow_add] at h
  rw [pow_add]
  calc
    _ = (p : D)^l * ((p : D)^n * a) - (p : D)^n * ((p : D)^l * e) +
        (p : D)^n * ((p : D)^l * e) := by ring
    _ = _ := by rw [h]; ring

end

section
local notation "W" => Localization.Away (p : R)

/-- Reconstruction: for the generic fibre in Complete II.3.8.4.1, p. 211,
an idempotent approximated to order three after an arc cover descends exactly. -/
public theorem lift_approx [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsAdicComplete (Ideal.span {(p : S)}) S]
    (f : R →+* S) (ha : IsArcAt p f)
    {D : Type u} [CommRing D] [Algebra S D] [IsLocalization.Away (p : S) D]
    (g : (W) →+* D) (hg : ∀ x, g (algebraMap R (W) x) = algebraMap S D (f x))
    (l : ℕ) (y : S) (hy : y * y = (p : S)^l * y) (n : ℕ) (x : R)
    (hx : (p : S)^(n+l+3) ∣ (p : S)^l * f x - (p : S)^n * y) :
    ∃ z : W, IsIdempotentElem z ∧ (p : D)^l * g z = algebraMap S D y := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨a, ha'⟩ := divide_by_power (parameter_unit R p (W)) n (algebraMap R (W) x)
  obtain ⟨e, he⟩ := divide_by_power (parameter_unit S p D) l (algebraMap S D y)
  have hga := congrArg g ha'
  rw [map_mul, map_pow, map_natCast, hg] at hga
  have h := congrArg (algebraMap S D) hw
  simp only [map_sub, map_mul, map_pow, map_natCast, ← hga, ← he] at h
  obtain ⟨z, hz, hze⟩ := lift_near f ha g hg e (fraction_idempotent l y hy e he)
    l y he a w (near_fraction l n e (g a) w h)
  exact ⟨z, hz, by rw [hze, he]⟩

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
