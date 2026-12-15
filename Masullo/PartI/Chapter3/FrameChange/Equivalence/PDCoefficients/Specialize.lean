module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Integral
public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Int.Basic

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. Specializing the polynomial line to a q-PD test.

A test only supplies regularity of p and [p]q. For a fixed Frobenius translate
of [p]q, all the other translates act injectively on its kernel. Retain just
the corresponding fraction and clear all the others. The numerator of the
retained fraction is monic in the second variable, so specialization of
polynomial expressions in this fraction is unambiguous. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PDNewton
open Polynomial TauCeti QCrys
local notation "R₀" => Polynomial ℤ
local notation "A" => Polynomial R₀
local notation "K" => FractionRing A
local notation "ι" => algebraMap A K
local notation "Q" => (X : A)
local notation "x₀" => (C (X : R₀) : A)
local notation "q" => ι Q
local notation "x" => ι x₀

open DeltaRing
variable {p : ℕ} [hp : Fact p.Prime]

section Chart

variable {B : Type} [CommRing B] (r : A[X] →+* B) (w : K[X]) (b : B)
local notation "j" => mapRingHom (ι)

-- Polynomials in just one additional fraction with coefficients in A[Y].
private inductive Chart : K[X] → B → Prop
  | base (a : A[X]) : Chart (j a) (r a)
  | cons (a : A[X]) {f z} : Chart f z → Chart (j a + w * f) (r a + b * z)

variable {r w b} {f g : K[X]} {z z' : B}

private theorem chart_add_const (h : Chart r w b f z) (a : A[X]) :
    Chart r w b (f + j a) (z + r a) := by
  cases h with
  | base c => rw [← map_add, ← map_add]; exact .base _
  | cons c ht =>
    rw [add_right_comm, add_right_comm (r c), ← map_add, ← map_add]; exact .cons _ ht

private theorem chart_add (h : Chart r w b f z) (k : Chart r w b g z') :
    Chart r w b (f + g) (z + z') := by
  induction h generalizing g z' with
  | base c => rw [add_comm, add_comm (r c)]; exact chart_add_const k c
  | cons a h ih =>
    cases k with
    | base c => exact chart_add_const (.cons _ h) c
    | cons c k =>
      rw [add_add_add_comm, add_add_add_comm (r a), ← map_add, ← map_add,
        ← mul_add, ← mul_add]
      exact .cons _ (ih k)

private theorem chart_scale (h : Chart r w b f z) (a : A[X]) :
    Chart r w b (j a * f) (r a * z) := by
  induction h with
  | base c => rw [← map_mul, ← map_mul]; exact .base _
  | cons c _ ih =>
    rw [mul_add, mul_add, mul_left_comm (j a) w, mul_left_comm (r a) b,
      ← map_mul, ← map_mul]
    exact .cons _ ih

private theorem chart_mul (h : Chart r w b f z) (k : Chart r w b g z') :
    Chart r w b (f*g) (z*z') := by
  induction h with
  | base a => exact chart_scale k a
  | cons a _ ih =>
    rw [add_mul, add_mul, mul_assoc w, mul_assoc b]
    exact chart_add (chart_scale k a) (by simpa only [map_zero, zero_add] using Chart.cons 0 ih)

/-- Eliminate the constant term by monic division, then drop a power of the fraction. -/
private theorem chart_zero {d : A} {N : A[X]} (hd : d ≠ 0) (hN : N.Monic)
    (hw : C (ι d) * w = j N) (hb : r (C d) * b = r N)
    (h : Chart r w b f z) (hf : f = 0) : z = 0 := by
  have ji := Polynomial.map_injective (ι) (IsFractionRing.injective A K)
  have hw0 : w ≠ 0 := fun e => hN.ne_zero (ji (hw.symm.trans (by rw [e, mul_zero, Polynomial.map_zero])))
  suffices ∀ a : A[X], j a + f = 0 → r a + z = 0 by
    simpa using this 0 (by simp [hf])
  clear hf
  induction h with
  | base c =>
    intro a h
    rw [← map_add] at h ⊢
    rw [ji (h.trans (map_zero j).symm), map_zero]
  | @cons c g y _ ih =>
    intro a h
    rw [← add_assoc, ← map_add] at h ⊢
    have hdiv : N ∣ a+c := by
      apply (Polynomial.map_dvd_map (ι) (IsFractionRing.injective A K) hN).mp
      change j N ∣ j (a+c)
      rw [← hw, eq_neg_of_add_eq_zero_left h]
      refine ⟨-(C (ι d)⁻¹ * g), ?_⟩
      rw [mul_neg, mul_comm (C (ι d)) w, mul_assoc, ← mul_assoc (C (ι d)),
        ← map_mul, mul_inv_cancel₀ ((map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr hd),
        map_one, one_mul]
    obtain ⟨l, hl⟩ := hdiv
    rw [hl, map_mul, ← hw, mul_comm (C (ι d)), mul_assoc, ← mul_add] at h
    have hk : j (C d*l) + g = 0 := by
      rw [map_mul, coe_mapRingHom, map_C]
      exact (mul_eq_zero.mp h).resolve_left hw0
    have h' := ih _ hk
    rw [map_mul] at h'
    rw [hl, map_mul, ← hb, mul_comm (r (C d)), mul_assoc, ← mul_add, h', mul_zero]

end Chart

variable (T : PDTest p) (u v : T.B)

/-- Evaluate q and the first coordinate in a test. -/
def coeffMap : A →+* T.B := eval₂RingHom (eval₂RingHom (Int.castRingHom T.B) u) T.q

theorem coeffMap_Q : coeffMap T u Q = T.q := eval₂_X ..
theorem coeffMap_x : coeffMap T u x₀ = u := by
  rw [coeffMap, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_X]

/-- The first q-PD fraction of a difference, before subtracting δ. -/
def initial : T.B := gamma p T.q (v-u) + delta p (v-u)

/-- The relation expressing evaluation using only δ-fractions, sums, products
and divisions by p or by scalars invertible in the test. -/
inductive Specializes : K[X] → T.B → Prop
  | const (a : A) : Specializes (C (ι a)) (coeffMap T u a)
  | var : Specializes X v
  | orbit (i : ℕ) : Specializes ((polyFrob p)^[i] (seed p))
      ((frobenius p T.B)^[i] (initial T u v))
  | add {f g z z'} : Specializes f z → Specializes g z' → Specializes (f+g) (z+z')
  | neg {f z} : Specializes f z → Specializes (-f) (-z)
  | mul {f g z z'} : Specializes f z → Specializes g z' → Specializes (f*g) (z*z')
  | cancel {f z} {a : A} : a = p ∨ LocalUnit p a →
      Specializes (C (ι a) * f) (coeffMap T u a * z) → Specializes f z

theorem localUnit_isUnit {a : A} (ha : LocalUnit p a) : IsUnit (coeffMap T u a) := by
  obtain ⟨z, hz, hpz⟩ := ha
  have hc : IsCoprime (p : ℤ) z := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.out.coprime_iff_not_dvd]
    exact fun h => hpz (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  obtain ⟨c, d, he⟩ := hc
  have hq : Q - 1 ∣ a - (z : A) := by
    rw [← map_one C, Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, hz, eval_intCast, sub_self]
  obtain ⟨b, hb⟩ := hq
  have h := congrArg (coeffMap T u) hb
  simp only [map_sub, map_mul, coeffMap_Q, map_one, map_intCast] at h
  let I := Ideal.span {(p : T.B), T.q-1}
  have : IsAdicComplete I T.B := T.complete
  have ep : (p : T.B) ∈ I := Ideal.subset_span (Set.mem_insert ..)
  have eq : T.q-1 ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  apply isUnit_of_mul_isUnit_right («x» := (d : T.B))
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson I
  have h' : (c : T.B)*p + d*z = 1 := by
    simpa using congrArg (Int.castRingHom T.B) he
  have e : (d : T.B)*coeffMap T u a - 1 =
      d*((T.q-1)*coeffMap T u b) - c*p := by linear_combination (d : T.B)*h + h'
  rw [e]
  exact I.sub_mem (I.mul_mem_left _ (I.mul_mem_right _ eq)) (I.mul_mem_left _ ep)

private def den (p i : ℕ) : A := qInteger (Q^(p^i)) p
private def num (p i : ℕ) : A[X] := X ^ (p^(i+1)) - C (x₀ ^ (p^(i+1)))

private theorem den_ne (i : ℕ) : den p i ≠ 0 := by
  intro h
  have e := congrArg (evalRingHom (1 : R₀)) h
  simp only [den, map_qInteger, map_pow, coe_evalRingHom, eval_X, one_pow, qInteger_one_left,
    eval_zero] at e
  exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : R₀) ≠ 0) e

private theorem den_frob (i : ℕ) : fieldFrob p (ι (den p i)) = ι (den p (i+1)) := by
  simp only [den, map_qInteger, map_pow, fieldFrob_q, ← pow_mul, ← pow_succ']

private theorem orbit_spec (i : ℕ) :
    C (ι (den p i)) * (polyFrob p)^[i] (seed p) = (mapRingHom ι) (num p i) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply, seed, ← mul_assoc, ← map_mul]
    have h0 : ι (den p 0) = qInteger q p := by simp [den]
    have hn := (map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr (den_ne (p := p) 0)
    rw [← h0, mul_inv_cancel₀ hn]
    simp [num]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← den_frob, ← polyFrob_C, ← map_mul, ih]
    simp only [num, coe_mapRingHom, map_X, map_C,
      map_sub, map_pow, polyFrob_X, polyFrob_C, fieldFrob_x, ← pow_mul, ← pow_succ']

/-- The denominator of each translate is nonzero in the universal field.
Clearing it gives the difference of powers of the two coordinates. -/
theorem orbit_mul (i : ℕ) : qInteger (q^(p^i)) p ≠ 0 ∧
    C (qInteger (q^(p^i)) p) * (polyFrob p)^[i] (seed p) =
      X ^ (p^(i+1)) - C x ^ (p^(i+1)) := by
  have hn := (map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr (den_ne (p := p) i)
  simpa only [den, num, map_qInteger, map_pow, map_sub, coe_mapRingHom, map_X, map_C] using
    And.intro hn (orbit_spec (p := p) i)

private theorem orbit_value (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (i : ℕ) :
    coeffMap T u (den p i) * (frobenius p T.B)^[i] (initial T u v) =
      eval₂RingHom (coeffMap T u) v (num p i) := by
  have h (i : ℕ) : frobenius p T.B (coeffMap T u (den p i)) = coeffMap T u (den p (i+1)) := by
    simp only [den, map_qInteger, map_pow, coeffMap_Q, frobenius_apply_of_delta_eq_zero T.toric,
      ← pow_mul, ← pow_succ']
  have e (i : ℕ) : eval₂RingHom (coeffMap T u) v (num p i) =
      v^(p^(i+1)) - u^(p^(i+1)) := by
    simp only [num, map_sub, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C, coeffMap_x]
  rw [e]
  induction i with
  | zero =>
    simp only [den, pow_zero, Nat.zero_add, pow_one, map_qInteger, coeffMap_Q, Function.iterate_zero_apply]
    rw [initial, pAnalog_mul_gamma (T.pre hm), map_sub, frobenius_apply_of_delta_eq_zero hu,
      frobenius_apply_of_delta_eq_zero hv]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← h, ← map_mul, ih, map_sub, map_pow, map_pow,
      frobenius_apply_of_delta_eq_zero hu, frobenius_apply_of_delta_eq_zero hv,
      ← pow_mul, ← pow_mul, ← pow_succ']

section Clearing

variable {T u v}
local notation "r" => coeffMap T u
local notation "ev" => eval₂RingHom (r) v
local notation "chart(" i ")" => Chart (ev) ((polyFrob p)^[i] (seed p))
  ((frobenius p T.B)^[i] (initial T u v))

private theorem orbit_base (i : ℕ) (a : A) : chart(i) (C (ι a)) (r a) := by
  simpa using (Chart.base («r» := ev) (w := (polyFrob p)^[i] (seed p))
    (b := (frobenius p T.B)^[i] (initial T u v)) (C a))

private theorem orbit_var (i : ℕ) : chart(i) X v := by
  simpa using (Chart.base («r» := ev) (w := (polyFrob p)^[i] (seed p))
    (b := (frobenius p T.B)^[i] (initial T u v)) X)

private theorem clear_chart (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (i : ℕ) (P : T.B → Prop) (hs : ∀ a z, P z → P (r a * z))
    (hk : ∀ k, k ≠ i → ∀ z, P z → r (den p k) * z = 0 → z = 0)
    {f z} (h : Specializes T u v f z) :
    ∃ a : A, (∀ y, P y → r a * y = 0 → y = 0) ∧ chart(i) (C (ι a) * f) (r a * z) := by
  let D := fun a : A => ∀ y, P y → r a * y = 0 → y = 0
  have h1 : D 1 := by intro y _ e; simpa using e
  have hmul {a b} (ha : D a) (hb : D b) : D (a*b) := by
    intro y hy e
    rw [map_mul, mul_assoc] at e
    exact hb y hy (ha _ (hs b _ hy) e)
  induction h with
  | const a => exact ⟨1, h1, by simpa using (orbit_base (T := T) (u := u) (v := v) i a)⟩
  | var => exact ⟨1, h1, by simpa using (orbit_var (T := T) (u := u) (v := v) i)⟩
  | orbit k =>
    by_cases hki : k = i
    · subst k
      refine ⟨1, h1, ?_⟩
      have e : chart(i) 1 1 := by
        simpa using (orbit_base (T := T) (u := u) (v := v) i 1)
      simpa using Chart.cons 0 e
    · refine ⟨den p k, hk k hki, ?_⟩
      rw [orbit_spec, orbit_value T u v hu hv hm]
      exact .base _
  | @add f g y z _ _ ih ij =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := ij
    refine ⟨a*b, hmul ha hb, ?_⟩
    have hsum := chart_add (chart_mul (orbit_base _ b) ha') (chart_mul (orbit_base _ a) hb')
    simp only [map_mul]
    convert hsum using 1 <;> ring
  | neg _ ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    exact ⟨a, ha, by simpa using chart_mul (orbit_base _ (-1)) ha'⟩
  | mul _ _ ih ij =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := ij
    refine ⟨a*b, hmul ha hb, ?_⟩
    simp only [map_mul]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (r a)]
    exact chart_mul ha' hb'
  | @cancel f z a h _ ih =>
    obtain ⟨b, hb, hb'⟩ := ih
    have ha : D a := by
      have hreg : IsRegular (r a) := by
        rcases h with rfl | h
        · rw [map_natCast]; exact T.preg
        · exact (localUnit_isUnit T u h).isRegular
      exact fun y _ e => hreg.left (e.trans (mul_zero _).symm)
    refine ⟨b*a, hmul hb ha, ?_⟩
    simpa only [map_mul, mul_assoc] using hb'

private theorem chart_detect (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (i : ℕ) (P : T.B → Prop) (hs : ∀ a z, P z → P (r a * z))
    (hk : ∀ k, k ≠ i → ∀ z, P z → r (den p k) * z = 0 → z = 0)
    {z} (h : Specializes T u v 0 z) (hz : P z) : z = 0 := by
  obtain ⟨a, ha, hc⟩ := clear_chart hu hv hm i P hs hk h
  have hN : (num p i).Monic := monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero)
  apply ha z hz
  apply chart_zero (den_ne i) hN (orbit_spec i) _ hc (mul_zero _)
  rw [coe_eval₂RingHom, eval₂_C]
  exact orbit_value T u v hu hv hm i

private theorem den_pair {i k : ℕ} (hik : i < k) : den p i ∣ den p k - (p : A) := by
  have hd : den p i ∣ Q ^ (p^k) - 1 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from hik)
    rw [hl, pow_add, pow_mul, pow_succ, pow_mul]
    exact dvd_trans ⟨_, (qInteger_mul_sub_one _ _).symm⟩ (sub_one_dvd_pow_sub_one _ (p^l))
  conv_rhs => lhs; rw [den, qInteger_eq_sum]
  have h : (p : A) = ∑ _j ∈ Finset.range p, (1 : A) := by simp
  rw [h, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun l _ => hd.trans (sub_one_dvd_pow_sub_one _ _)

private theorem den_inj_lt (T : PDTest p) (u : T.B) {i k : ℕ} (hik : i < k)
    (z : T.B) (hi : coeffMap T u (den p i) * z = 0)
    (hk : coeffMap T u (den p k) * z = 0) : z = 0 := by
  obtain ⟨c, hc⟩ := den_pair (p := p) hik
  have h := congrArg (fun a => coeffMap T u a * z) hc
  simp only [map_sub, map_natCast, map_mul, sub_mul, hk, mul_right_comm _ (coeffMap T u c) z,
    hi, zero_mul, zero_sub, neg_eq_zero] at h
  exact T.preg.left (h.trans (mul_zero _).symm)

/-- The polynomial value is independent of its integral presentation even if
higher Frobenius translates of [p]q are zero divisors in the target. -/
theorem Specializes.unique (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    {f z z'} (h : Specializes T u v f z) (h' : Specializes T u v f z') : z = z' := by
  have hzero : Specializes T u v 0 (z-z') := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using h.add h'.neg
  apply sub_eq_zero.mp
  refine chart_detect hu hv hm 0 (Specializes T u v 0) ?_ ?_ hzero hzero
  · intro a y hy
    simpa only [mul_zero] using (Specializes.const a).mul hy
  intro i _ y hy he
  refine chart_detect hu hv hm i (fun s => r (den p i) * s = 0) ?_ ?_ hy he
  · intro a s hs
    rw [mul_left_comm, hs, mul_zero]
  intro k hk s hi hks
  rcases hk.lt_or_gt with hlt | hlt
  · exact den_inj_lt T u hlt s hks hi
  · exact den_inj_lt T u hlt s hi hks

end Clearing

section Construction

variable {T u v}

private theorem coeff_frob (hu : delta p u = 0) (a : A) :
    coeffMap T u (baseFrob p a) = frobenius p T.B (coeffMap T u a) := by
  have e : (coeffMap T u).comp (baseFrob p) = (frobenius p T.B).comp (coeffMap T u) := by
    apply Polynomial.ringHom_ext
    · have h : ((coeffMap T u).comp (baseFrob p)).comp C =
          ((frobenius p T.B).comp (coeffMap T u)).comp C := by
        apply Polynomial.ringHom_ext
        · intro i
          simp
        · have h : baseFrob p x₀ = x₀^p := by simp [baseFrob]
          simp only [RingHom.comp_apply, h, map_pow, coeffMap_x,
            frobenius_apply_of_delta_eq_zero hu]
      exact RingHom.congr_fun h
    · have h : baseFrob p Q = Q^p := by simp [baseFrob]
      simp only [RingHom.comp_apply, h, map_pow, coeffMap_Q,
        frobenius_apply_of_delta_eq_zero T.toric]
  exact RingHom.congr_fun e a

private theorem allowed_frob {a : A} (h : a = p ∨ LocalUnit p a) :
    baseFrob p a = p ∨ LocalUnit p (baseFrob p a) := by
  rcases h with rfl | ⟨z, hz, h⟩
  · exact .inl (map_natCast _ _)
  right
  refine ⟨z, ?_, h⟩
  change eval 1 (expand R₀ p (a.map _)) = _
  rw [expand_eval, one_pow, eval_map]
  have e := eval₂_at_apply (p := a) (expand ℤ p).toRingHom 1
  simpa only [map_one, hz, map_intCast] using e

private theorem spec_phi (hu : delta p u = 0) (hv : delta p v = 0)
    {f z} (h : Specializes T u v f z) :
    Specializes T u v (polyFrob p f) (frobenius p T.B z) := by
  induction h with
  | const a => rw [polyFrob_C, fieldFrob_ι, ← coeff_frob hu]; exact .const _
  | var =>
    rw [polyFrob_X, frobenius_apply_of_delta_eq_zero hv]
    suffices ∀ n : ℕ, Specializes T u v (X^n) (v^n) from this p
    intro n
    induction n with
    | zero => simpa using (Specializes.const (T := T) (u := u) (v := v) 1)
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul .var
  | orbit i =>
    simpa only [Function.iterate_succ_apply'] using
      (Specializes.orbit (T := T) (u := u) (v := v) (i+1))
  | add _ _ ih ij => rw [map_add, map_add]; exact ih.add ij
  | neg _ ih => rw [map_neg, map_neg]; exact ih.neg
  | mul _ _ ih ij => rw [map_mul, map_mul]; exact ih.mul ij
  | cancel h _ ih =>
    rw [map_mul, polyFrob_C, fieldFrob_ι, map_mul, ← coeff_frob hu] at ih
    exact .cancel (allowed_frob h) ih

theorem Specializes.pow {f z} (h : Specializes T u v f z) (n : ℕ) :
    Specializes T u v (f^n) (z^n) := by
  induction n with
  | zero => simpa using (Specializes.const (T := T) (u := u) (v := v) 1)
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem spec_step (hu : delta p u = 0) (hv : delta p v = 0)
    {f z} (h : Specializes T u v f z) :
    Specializes T u v (step p f) (delta p z) := by
  apply Specializes.cancel (Or.inl rfl)
  rw [map_natCast ι, map_natCast (coeffMap T u), step, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), map_one, one_mul,
    ← frobenius_sub_pow, sub_eq_add_neg, sub_eq_add_neg]
  exact (spec_phi hu hv h).add (h.pow p).neg

private theorem realize (hu : delta p u = 0) (hv : delta p v = 0)
    {f} (hf : Generated p f) : ∃ z, Specializes T u v f z := by
  induction hf with
  | const a => exact ⟨_, .const a⟩
  | var => exact ⟨_, .var⟩
  | first => exact ⟨_, .orbit 0⟩
  | neg _ ih => exact ⟨_, ih.choose_spec.neg⟩
  | add _ _ ih ij => exact ⟨_, ih.choose_spec.add ij.choose_spec⟩
  | mul _ _ ih ij => exact ⟨_, ih.choose_spec.mul ij.choose_spec⟩
  | delta _ ih => exact ⟨_, spec_step hu hv ih.choose_spec⟩

private theorem exists_value (T : PDTest p) (u v : T.B)
    (hu : delta p u = 0) (hv : delta p v = 0) (n : ℕ) :
    ∃ z, Specializes T u v (weight n) z := by
  obtain ⟨d, hd, h⟩ := weight_integral p n
  obtain ⟨z, hz⟩ := realize (T := T) hu hv h
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (localUnit_isUnit T u hd)
  refine ⟨a*z, .cancel (Or.inr hd) ?_⟩
  rw [← mul_assoc, ha, one_mul]
  exact hz

end Construction

/-- Paper: Complete Lemma I.3.5.6.2, p. 110, and (I.3.4.2.2), p. 19. Existence and
uniqueness of the value specified by the δ-expression, without cancellation
of an arbitrary q-factorial. -/
theorem existsUnique_value (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (n : ℕ) : ∃! z, Specializes T u v (weight n) z := by
  obtain ⟨z, hz⟩ := exists_value T u v hu hv n
  exact ⟨z, hz, fun _ h => Specializes.unique hu hv hm h hz⟩

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. One integral Taylor coefficient,
with the forward difference v − u. -/
def value (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J) (n : ℕ) : T.B :=
  (existsUnique_value T u v hu hv hm n).exists.choose

theorem value_spec (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J) (n : ℕ) :
    Specializes T u v (weight n) (value T u v hu hv hm n) :=
  (existsUnique_value T u v hu hv hm n).exists.choose_spec

section Identities

variable {T u v}

private theorem spec_one : Specializes T u v 1 1 := by
  simpa using (Specializes.const (T := T) (u := u) (v := v) 1)

private theorem spec_zero : Specializes T u v 0 0 := by
  simpa using (Specializes.const (T := T) (u := u) (v := v) 0)

private theorem spec_q : Specializes T u v (C q) T.q := by
  rw [← coeffMap_Q T u]
  exact .const _

private theorem spec_x : Specializes T u v (C x) u := by
  simpa only [coeffMap_x] using (Specializes.const (T := T) (u := u) (v := v) x₀)

private theorem spec_sub {f g z w} (h : Specializes T u v f z) (k : Specializes T u v g w) :
    Specializes T u v (f-g) (z-w) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

private theorem spec_factorial (n : ℕ) :
    Specializes T u v (C (qFactorial q n)) (qFactorial T.q n) := by
  simpa only [TauCeti.map_qFactorial, coeffMap_Q] using
    (Specializes.const (T := T) (u := u) (v := v) (qFactorial Q n))

private theorem spec_product (n : ℕ) :
    Specializes T u v (∏ j ∈ Finset.range n, (X - C (q^j*x)))
      (∏ j ∈ Finset.range n, (v - T.q^j*u)) := by
  induction n with
  | zero => simpa using (spec_one (T := T) (u := u) (v := v))
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, map_mul, map_pow]
    exact ih.mul (spec_sub .var ((spec_q.pow _).mul spec_x))

/-- Paper: Complete (I.3.4.2.2), p. 93. The integral value has the required
numerator after clearing the factorial. -/
theorem factorial_mul_value (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (n : ℕ) : qFactorial T.q n * value T u v hu hv hm n =
      ∏ j ∈ Finset.range n, (v - T.q^j*u) := by
  have h := (spec_factorial n).mul (value_spec T u v hu hv hm n)
  rw [weight_mul] at h
  exact Specializes.unique hu hv hm h (spec_product n)

theorem value_zero (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J) :
    value T u v hu hv hm 0 = 1 := by
  simpa using factorial_mul_value hu hv hm 0

theorem value_one (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J) :
    value T u v hu hv hm 1 = v-u := by
  simpa using factorial_mul_value hu hv hm 1

private theorem diag_orbit (i : ℕ) :
    eval x ((polyFrob p)^[i] (seed p)) = 0 := by
  have h := congrArg (eval x) (orbit_spec (p := p) i)
  rw [eval_mul, eval_C] at h
  have hz : eval x (mapRingHom ι (num p i)) = 0 := by simp [num]
  exact (mul_eq_zero.mp (h.trans hz)).resolve_left
    ((map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr (den_ne i))

private theorem spec_diag {f z} (h : Specializes T u u f z) :
    Specializes T u u (C (eval x f)) z := by
  induction h with
  | const a => rw [eval_C]; exact .const _
  | var => rw [eval_X]; exact spec_x
  | orbit i =>
    rw [diag_orbit, map_zero]
    have h0 : initial T u u = 0 := by
      rw [initial, sub_self, gamma_zero T.regular, delta_zero, add_zero]
    rw [h0, Function.iterate_fixed (map_zero _) i]
    exact spec_zero
  | add _ _ ih ij => rw [eval_add, map_add]; exact ih.add ij
  | mul _ _ ih ij => rw [eval_mul, map_mul]; exact ih.mul ij
  | neg _ ih => rw [eval_neg, map_neg]; exact ih.neg
  | cancel h _ ih =>
    rw [eval_mul, eval_C, map_mul] at ih
    exact .cancel h ih

/-- Recursion for the normalized universal Newton polynomials. -/
theorem weight_succ (n : ℕ) : C (qInteger q (n+1)) * weight (n+1) =
    (X - C q ^ n * C x) * weight n := by
  have hn : qFactorial q n ≠ 0 := by
    rw [← TauCeti.map_qFactorial, ne_eq, map_eq_zero_iff ι (IsFractionRing.injective A K)]
    exact qFactorial_X_ne_zero n
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  rw [← mul_assoc, ← map_mul, qInteger_eq_sum, ← qFactorial_succ, weight_mul,
    Finset.prod_range_succ, mul_left_comm (C (qFactorial _ _)), weight_mul, map_mul C (q^n),
    map_pow, mul_comm]

/-- One step of the Newton recurrence, valid even when the q-integer cannot
be cancelled in the test. -/
theorem value_succ (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J) (n : ℕ) :
    qInteger T.q (n+1) * value T u v hu hv hm (n+1) =
      (v - T.q^n*u) * value T u v hu hv hm n := by
  have h : Specializes T u v (C (qInteger q (n+1))) (qInteger T.q (n+1)) := by
    simpa only [map_qInteger, coeffMap_Q] using
      (Specializes.const (T := T) (u := u) (v := v) (qInteger Q (n+1)))
  have he := h.mul (value_spec T u v hu hv hm (n+1))
  rw [weight_succ] at he
  exact Specializes.unique hu hv hm he
    ((spec_sub .var ((spec_q.pow n).mul spec_x)).mul (value_spec T u v hu hv hm n))

/-- The restriction to the diagonal kills every positive degree. -/
theorem value_diag (hu : delta p u = 0) (hm : u-u ∈ T.J) (n : ℕ) :
    value T u u hu hu hm n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [value_zero]
  | succ n =>
    have h := spec_diag (value_spec T u u hu hu hm (n+1))
    rw [weight_diag, map_zero] at h
    exact Specializes.unique hu hu hm h spec_zero

/-- The first PD fraction clears to the Frobenius of the difference. -/
theorem initial_spec (hm : v-u ∈ T.J) :
    qInteger T.q p * initial T u v = frobenius p T.B (v-u) :=
  pAnalog_mul_gamma (T.pre hm)

private theorem initial_shift (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (hm' : T.q*v-u ∈ T.J) :
    initial T u (T.q*v) = initial T u v + (T.q-1) * v^p := by
  apply T.regular.left
  beta_reduce
  rw [initial_spec hm', mul_add, initial_spec hm, ← mul_assoc, qInteger_mul_sub_one,
    map_sub, map_sub, map_mul, frobenius_apply_of_delta_eq_zero T.toric,
    frobenius_apply_of_delta_eq_zero hv]
  ring

private def dil : K[X] →+* K[X] := eval₂RingHom C (C q * X)
private theorem dil_C (a : K) : dil (C a) = C a := eval₂_C ..
private theorem dil_X : dil X = C q * X := eval₂_X ..

private theorem dil_seed : dil (seed p) = seed p + C (q-1) * X^p := by
  have hd : C (ι (den p 0)) * seed p = X^p - C x^p := by
    simpa [num] using orbit_spec (p := p) 0
  have hne := (map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr (den_ne (p := p) 0)
  apply mul_left_cancel₀ (C_ne_zero.mpr hne)
  rw [← dil_C (ι (den p 0)), ← map_mul, hd, dil_C, mul_add, hd, ← mul_assoc,
    ← map_mul, map_sub dil, map_pow, map_pow, dil_C, dil_X]
  have e : ι (den p 0) = qInteger q p := by simp [den]
  rw [e, qInteger_mul_sub_one, map_sub, map_pow, map_one, mul_pow]
  ring

private theorem dil_frob (f : K[X]) : dil (polyFrob p f) = polyFrob p (dil f) := by
  have e : dil.comp (polyFrob p) = (polyFrob p).comp dil := by
    apply Polynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, polyFrob_C, dil_C]
    · simp only [RingHom.comp_apply, polyFrob_X, map_pow, dil_X, map_mul, polyFrob_C,
        fieldFrob_q, mul_pow]
  exact RingHom.congr_fun e f

private theorem spec_dil (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (hm' : T.q*v-u ∈ T.J) {f z} (h : Specializes T u (T.q*v) f z) :
    Specializes T u v (dil f) z := by
  induction h with
  | const a => rw [dil_C]; exact .const _
  | var => rw [dil_X]; exact spec_q.mul .var
  | orbit i =>
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply, dil_seed,
        initial_shift hv hm hm', map_sub, map_one]
      exact (Specializes.orbit 0).add ((spec_sub spec_q spec_one).mul (Specializes.var.pow p))
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dil_frob]
      exact spec_phi hu hv ih
  | add _ _ ih ij => rw [map_add]; exact ih.add ij
  | mul _ _ ih ij => rw [map_mul]; exact ih.mul ij
  | neg _ ih => rw [map_neg]; exact ih.neg
  | cancel h _ ih => rw [map_mul, dil_C] at ih; exact .cancel h ih

/-- Dilation in the second coordinate lowers the divided index by one. -/
theorem value_dilation (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (hv' : delta p (T.q*v) = 0) (hm' : T.q*v-u ∈ T.J) (n : ℕ) :
    value T u (T.q*v) hu hv' hm' (n+1) = value T u v hu hv hm (n+1) +
      (T.q-1)*v*value T u v hu hv hm n := by
  have h := spec_dil hu hv hm hm' (value_spec T u _ hu hv' hm' (n+1))
  rw [dil, weight_shift, map_sub, map_one] at h
  exact Specializes.unique hu hv hm h
    ((value_spec T u v hu hv hm _).add
      (((spec_sub spec_q spec_one).mul .var).mul (value_spec T u v hu hv hm n)))

variable {U : PDTest p} (k : T.B →+* U.B)

private theorem coeff_map (hq : k T.q = U.q) (a : A) :
    k (coeffMap T u a) = coeffMap U (k u) a := by
  have e : k.comp (coeffMap T u) = coeffMap U (k u) := by
    apply Polynomial.ringHom_ext
    · have h : (k.comp (coeffMap T u)).comp C = (coeffMap U (k u)).comp C := by
        apply Polynomial.ringHom_ext
        · intro i; simp
        · simp only [RingHom.comp_apply, coeffMap_x]
      exact RingHom.congr_fun h
    · rw [RingHom.comp_apply, coeffMap_Q, coeffMap_Q, hq]
  exact RingHom.congr_fun e a

private theorem spec_map (hq : k T.q = U.q) (hk : IsDeltaMap p k)
    (hm : v-u ∈ T.J) (hm' : k v-k u ∈ U.J)
    {f z} (h : Specializes T u v f z) : Specializes U (k u) (k v) f (k z) := by
  induction h with
  | const a => rw [coeff_map k hq]; exact .const _
  | var => exact .var
  | orbit i =>
    have e : k (initial T u v) = initial U (k u) (k v) := by
      apply U.regular.left
      beta_reduce
      rw [initial_spec hm', ← hq, ← map_qInteger k, ← map_mul, initial_spec hm,
        hk.map_frobenius, map_sub]
    have ec : Function.Semiconj k (frobenius p T.B) (frobenius p U.B) := hk.map_frobenius
    rw [ec.iterate_right i, e]
    exact .orbit _
  | add _ _ ih ij => rw [map_add]; exact ih.add ij
  | mul _ _ ih ij => rw [map_mul]; exact ih.mul ij
  | neg _ ih => rw [map_neg]; exact ih.neg
  | cancel h _ ih => rw [map_mul, coeff_map k hq] at ih; exact .cancel h ih

/-- Functoriality for δ-maps taking q to q. Membership of the two differences
suffices here, so no additional ideal-preservation argument is necessary. -/
theorem value_map (hq : k T.q = U.q) (hk : IsDeltaMap p k)
    (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (hu' : delta p (k u) = 0) (hv' : delta p (k v) = 0) (hm' : k v-k u ∈ U.J) (n : ℕ) :
    k (value T u v hu hv hm n) = value U (k u) (k v) hu' hv' hm' n :=
  Specializes.unique hu' hv' hm' (spec_map k hq hk hm hm' (value_spec T u v hu hv hm n))
    (value_spec U _ _ hu' hv' hm' n)

end Identities

end Masullo.ADII.Scholze.PDNewton
