module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. Reversal of a pair of toric coordinates.
Work in a common rational field to interchange the endpoints. The extra
denominators used in specializing the two expressions together are regular
by construction. No regularity of higher q-integers is needed in the test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PDNewton
open Polynomial TauCeti QCrys DeltaRing
local notation "R₀" => Polynomial ℤ
local notation "A" => Polynomial R₀
local notation "K" => FractionRing A
local notation "E" => FractionRing K[X]
local notation "ι" => algebraMap A K
local notation "j" => algebraMap K[X] E
local notation "Q" => (X : A)
local notation "x₀" => (C (X : R₀) : A)
local notation "q" => ι Q
local notation "x" => ι x₀

variable {p : ℕ} [hp : Fact p.Prime] {T : PDTest p} {u v : T.B}

private def exchange : A →+* K[X] :=
  eval₂RingHom (mapRingHom (Int.castRingHom K)) (C q)

private theorem exchange_x : exchange x₀ = X := by simp [exchange]
private theorem exchange_Q : exchange Q = C q := eval₂_X ..

private theorem exchange_injective : Function.Injective exchange := by
  have e : (evalRingHom x).comp exchange = ι := by
    apply Polynomial.ringHom_ext
    · intro a
      induction a using Polynomial.induction_on' with
      | add i k hi hk => rw [map_add, map_add, map_add, hi, hk]
      | monomial i z =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow,
          show (C z : R₀) = (z : R₀) from map_intCast C z, map_intCast (C : R₀ →+* A), map_mul, map_mul,
          map_pow, map_pow, map_intCast, map_intCast]
        simp only [RingHom.comp_apply, exchange_x, coe_evalRingHom, eval_X]
    · simp only [RingHom.comp_apply, exchange_Q, coe_evalRingHom, eval_C]
  intro a b h
  apply IsFractionRing.injective A K
  rw [← e, RingHom.comp_apply, RingHom.comp_apply, h]

private def flipCoeff : K →+* E :=
  IsFractionRing.lift (g := (j).comp exchange)
    ((IsFractionRing.injective K[X] E).comp exchange_injective)

private def flipVars : K[X] →+* E := eval₂RingHom flipCoeff (j (C x))

private theorem flip_C (a : A) : flipVars (C (ι a)) = j (exchange a) :=
  (eval₂_C ..).trans (IsFractionRing.lift_algebraMap _ _)

private theorem flip_X : flipVars X = j (C x) := eval₂_X ..
private theorem flip_x : flipVars (C x) = j X := by rw [flip_C, exchange_x]
private theorem flip_q : flipVars (C q) = j (C q) := by rw [flip_C, exchange_Q]

private theorem flip_orbit (i : ℕ) :
    flipVars ((polyFrob p)^[i] (seed p)) = j (-((polyFrob p)^[i] (seed p))) := by
  obtain ⟨hn, h⟩ := orbit_mul (p := p) i
  apply mul_left_cancel₀ ((map_ne_zero_iff j (IsFractionRing.injective K[X] E)).mpr
    (C_ne_zero.mpr hn))
  have he : flipVars (C (qInteger (q^(p^i)) p)) = j (C (qInteger (q^(p^i)) p)) := by
    simp only [map_qInteger, map_pow, flip_q]
  rw [← map_mul, mul_neg, h, ← he, ← map_mul, h]
  simp only [map_sub, map_pow, flip_X, flip_x, neg_sub]

private theorem specOne : Specializes T u v 1 1 := by
  simpa using (Specializes.const (T := T) (u := u) (v := v) 1)

private theorem specZero : Specializes T u v 0 0 := by
  simpa using (Specializes.const (T := T) (u := u) (v := v) 0)


private theorem spec_exchange (a : A) : Specializes T u v (exchange a) (coeffMap T v a) := by
  have hq : Specializes T u v (exchange Q) (coeffMap T v Q) := by
    rw [exchange_Q, coeffMap_Q, ← coeffMap_Q T u]
    exact .const _
  induction a using Polynomial.induction_on' with
  | add i k hi hk => rw [map_add, map_add]; exact hi.add hk
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    refine Specializes.mul ?_ (hq.pow i)
    induction a using Polynomial.induction_on' with
    | add i k hi hk => rw [map_add, map_add, map_add]; exact hi.add hk
    | monomial i z =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow,
        exchange_x, coeffMap_x]
      refine Specializes.mul ?_ (Specializes.var.pow i)
      simp only [show (C z : R₀) = (z : R₀) from map_intCast C z, map_intCast]
      simpa using (Specializes.const (T := T) (u := u) (v := v) (z : A))

/-- A rational identity together with one regular multiplier in the target. -/
private def Represents (T : PDTest p) (u v : T.B) (f : E) (z : T.B) :=
  ∃ (d t : K[X]) (b : T.B), IsRegular b ∧ Specializes T u v d b ∧
    Specializes T u v t (b*z) ∧ j d * f = j t

section Representations
variable {f g : E} {z w : T.B}

private theorem asRep {a : K[X]} (h : Specializes T u v a z) : Represents T u v (j a) z :=
  ⟨1, a, 1, isRegular_one, specOne, by rw [one_mul]; exact h, by rw [map_one, one_mul]⟩

private theorem Represents.add (hf : Represents T u v f z) (hg : Represents T u v g w) :
    Represents T u v (f+g) (z+w) := by
  obtain ⟨d, t, b, hb, hd, ht, he⟩ := hf
  obtain ⟨e, s, c, hc, hE, hs, hi⟩ := hg
  refine ⟨d*e, e*t+d*s, b*c, hb.mul hc, hd.mul hE, ?_, ?_⟩
  · rw [mul_add, mul_comm b c, mul_assoc, mul_comm c b, mul_assoc]
    exact (hE.mul ht).add (hd.mul hs)
  · rw [map_mul, mul_add, mul_comm (j d), mul_assoc, he, mul_comm (j e) (j d), mul_assoc,
      hi, map_add, map_mul, map_mul]

private theorem Represents.mul (hf : Represents T u v f z) (hg : Represents T u v g w) :
    Represents T u v (f*g) (z*w) := by
  obtain ⟨d, t, b, hb, hd, ht, he⟩ := hf
  obtain ⟨e, s, c, hc, hE, hs, hi⟩ := hg
  refine ⟨d*e, t*s, b*c, hb.mul hc, hd.mul hE, ?_, ?_⟩
  · rw [mul_mul_mul_comm]; exact ht.mul hs
  · rw [map_mul, mul_mul_mul_comm, he, hi, map_mul]

private theorem Represents.neg (hf : Represents T u v f z) : Represents T u v (-f) (-z) := by
  obtain ⟨d, t, b, hb, hd, ht, he⟩ := hf
  exact ⟨d, -t, b, hb, hd, by rw [mul_neg]; exact ht.neg, by rw [mul_neg, he, map_neg]⟩

private theorem Represents.cancel {a : K[X]} {c : T.B} (hc : IsRegular c)
    (ha : Specializes T u v a c) (hf : Represents T u v (j a * f) (c*z)) :
    Represents T u v f z := by
  obtain ⟨d, t, b, hb, hd, ht, he⟩ := hf
  exact ⟨d*a, t, b*c, hb.mul hc, hd.mul ha, by rw [mul_assoc]; exact ht,
    by rw [map_mul, mul_assoc, he]⟩


private theorem Represents.sum {I : Type} (s : Finset I) {F : I → E} {Z : I → T.B}
    (h : ∀ i, Represents T u v (F i) (Z i)) :
    Represents T u v (∑ i ∈ s, F i) (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ← map_zero j]; exact asRep specZero
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

private theorem Represents.zero (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (h : Represents T u v 0 z) : z = 0 := by
  obtain ⟨d, t, b, hb, hd, ht, he⟩ := h
  rw [mul_zero, ← map_zero j] at he
  rw [← IsFractionRing.injective K[X] E he] at ht
  exact hb.left ((Specializes.unique hu hv hm ht specZero).trans (mul_zero b).symm)

private theorem reverseInitial (hm : v-u ∈ T.J) (hm' : u-v ∈ T.J) (i : ℕ) :
    (frobenius p T.B)^[i] (initial T v u) = -((frobenius p T.B)^[i] (initial T u v)) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    apply T.regular.left
    beta_reduce
    rw [mul_neg, initial_spec hm', initial_spec hm, map_sub, map_sub, neg_sub]
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]

private theorem reverseRep (hm : v-u ∈ T.J) (hm' : u-v ∈ T.J)
    {a : K[X]} (h : Specializes T v u a z) : Represents T u v (flipVars a) z := by
  induction h with
  | const a => rw [flip_C]; exact asRep (spec_exchange a)
  | var =>
    rw [flip_X]
    apply asRep
    simpa only [coeffMap_x] using (Specializes.const (T := T) (u := u) (v := v) x₀)
  | orbit i =>
    rw [flip_orbit, reverseInitial hm hm']
    exact asRep (Specializes.orbit i).neg
  | add _ _ hi hk => rw [map_add]; exact hi.add hk
  | neg _ hi => rw [map_neg]; exact hi.neg
  | mul _ _ hi hk => rw [map_mul]; exact hi.mul hk
  | @cancel f z a ha _ hi =>
    rw [map_mul, flip_C] at hi
    refine Represents.cancel ?_ (spec_exchange a) hi
    rcases ha with rfl | ha
    · rw [map_natCast]; exact T.preg
    · exact (localUnit_isUnit T v ha).isRegular

end Representations


section Identity

open Finset

variable {L : Type} [Field L] {r s t : L} {f g : ℕ → L}

private theorem q_add (r : L) (m n : ℕ) :
    qInteger r (m+n) = qInteger r m + r^m*qInteger r n := by
  simp only [qInteger_eq_sum, sum_range_add, pow_add, mul_sum]

private theorem conv_step
    (hf : ∀ i, qInteger r (i+1) * f (i+1) = (t-r^i*s) * f i)
    (hg : ∀ i, qInteger r (i+1) * g (i+1) = (s-r^i*t) * g i) (n : ℕ) :
    qInteger r (n+1) * (∑ e ∈ antidiagonal (n+1), f e.1 * g e.2) =
      (1 - r^n)*t * ∑ e ∈ antidiagonal n, f e.1 * g e.2 := by
  let F := fun e : ℕ × ℕ => qInteger r e.1 * f e.1 * g e.2
  let G := fun e : ℕ × ℕ => r^e.1 * f e.1 * (qInteger r e.2 * g e.2)
  have hh : qInteger r (n+1) * (∑ e ∈ antidiagonal (n+1), f e.1 * g e.2) =
      (∑ e ∈ antidiagonal (n+1), F e) + ∑ e ∈ antidiagonal (n+1), G e := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun e he => ?_)
    rw [← mem_antidiagonal.mp he, q_add]
    unfold F G
    ring
  have h0 : qInteger r 0 = 0 := by simp [qInteger_eq_sum]
  rw [hh, Nat.sum_antidiagonal_succ (f := F), Nat.sum_antidiagonal_succ' (f := G),
    show F (0,n+1) = 0 by simp only [F, h0, zero_mul],
    show G (n+1,0) = 0 by simp only [G, h0, zero_mul, mul_zero],
    zero_add, zero_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  simp only [F, G, hf, hg]
  rw [← mem_antidiagonal.mp he, pow_add]
  ring

private theorem conv_zero (hne : ∀ i, qInteger r (i+1) ≠ 0)
    (hf : ∀ i, qInteger r (i+1) * f (i+1) = (t-r^i*s) * f i)
    (hg : ∀ i, qInteger r (i+1) * g (i+1) = (s-r^i*t) * g i) (n : ℕ) :
    ∑ e ∈ antidiagonal (n+1), f e.1 * g e.2 = 0 := by
  induction n with
  | zero =>
    apply mul_left_cancel₀ (hne 0)
    rw [conv_step hf hg, pow_zero, sub_self, zero_mul, zero_mul, mul_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (hne (n+1))
    rw [conv_step hf hg, ih, mul_zero, mul_zero]

private theorem common_zero (n : ℕ) :
    ∑ e ∈ antidiagonal (n+1), j (weight e.1) * flipVars (weight e.2) = 0 := by
  refine conv_zero (r := j (C q)) (s := j (C x)) (t := j X)
    (f := fun i => j (weight i)) (g := fun i => flipVars (weight i)) ?_ ?_ ?_ n
  · intro i
    have hn : qInteger Q (i+1) ≠ 0 := by
      intro h
      apply qFactorial_X_ne_zero (R := R₀) (i+1)
      rw [qFactorial_succ, ← qInteger_eq_sum, h, mul_zero]
    rw [← map_qInteger, ← map_qInteger, ← map_qInteger]
    exact (map_ne_zero_iff j (IsFractionRing.injective K[X] E)).mpr
      (C_ne_zero.mpr ((map_ne_zero_iff ι (IsFractionRing.injective A K)).mpr hn))
  · intro i
    simpa only [map_mul, map_pow, map_qInteger, map_sub] using congrArg j (weight_succ i)
  · intro i
    simpa only [map_mul, map_pow, map_qInteger, map_sub, flip_X, flip_q, flip_x] using
      congrArg flipVars (weight_succ i)

end Identity

/-- Reversal of one pair of coordinates gives the convolution inverse,
including at tests where higher q-integers cannot be cancelled. -/
theorem value_convolution (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (hm' : u-v ∈ T.J) (n : ℕ) :
    ∑ e ∈ Finset.antidiagonal n, value T u v hu hv hm e.1 * value T v u hv hu hm' e.2 =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [value_zero]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    have h := Represents.sum (Finset.antidiagonal (n+1)) (fun e : ℕ × ℕ =>
      (asRep (value_spec T u v hu hv hm e.1)).mul
        (reverseRep hm hm' (value_spec T v u hv hu hm' e.2)))
    rw [common_zero] at h
    exact h.zero hu hv hm

end Masullo.ADII.Scholze.PDNewton

namespace Masullo.ADII.Scholze

open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b : Ah(R) →+* T.B}

open Finset PDNewton

/-- Factorization of reversal over the coordinate antidiagonals. -/
theorem pdTaylorCoeff_convolution (c : Endpoints T F F a b) (c' : Endpoints T F F b a)
    (ν : Fin d → ℕ) :
    ∑ z ∈ Fintype.piFinset (fun i => antidiagonal (ν i)),
      pdTaylorCoeff T a b c (fun i => (z i).1) * pdTaylorCoeff T b a c' (fun i => (z i).2) =
        if ν = 0 then 1 else 0 := by
  let f := fun i : Fin d => fun e : ℕ × ℕ =>
    value T (a (F.lift.t i)) (b (F.lift.t i)) (c.x i) (c.y i) (c'.agree _) e.1 *
      value T (b (F.lift.t i)) (a (F.lift.t i)) (c'.x i) (c'.y i) (c.agree _) e.2
  have hf (i : Fin d) : ∑ e ∈ antidiagonal (ν i), f i e = if ν i = 0 then 1 else 0 :=
    value_convolution (c.x i) (c.y i) (c'.agree _) (c.agree _) _
  rw [show (∑ z ∈ Fintype.piFinset (fun i => antidiagonal (ν i)),
      pdTaylorCoeff T a b c (fun i => (z i).1) * pdTaylorCoeff T b a c' (fun i => (z i).2)) =
      (∏ i, ∑ e ∈ antidiagonal (ν i), f i e) from by
      rw [prod_univ_sum]
      refine sum_congr rfl (fun z _ => ?_)
      rw [pdTaylorCoeff, pdTaylorCoeff, ← prod_mul_distrib]]
  simp only [hf]
  split
  · subst ν; simp
  · rename_i hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end Masullo.ADII.Scholze
