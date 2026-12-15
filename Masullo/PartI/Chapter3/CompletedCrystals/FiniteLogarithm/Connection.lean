module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.LinearAlgebra.BilinearMap

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.2, p. 28. The divided exponential carries the ordinary
Leibniz rule to the twisted one and reflects it. This works for a bilinear
pairing of arbitrary modules, including scalar multiplication. We retain the
leading derivative in each iterate and never divide by a coordinate. -/

noncomputable section
namespace Masullo.ADII.Scholze

section DividedExponential

open Finset

variable {B : Type*} [CommRing B]
variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module B U] [Module B V] [Module B W]

private def expTerm (x : B) (D : U →+ U) (k : ℕ) (v : U) : U :=
  D ((fun y => x • D y)^[k] v)

/-- The terms in the binomial expansion with the first factor of `x` left out.
The entry at (0,0) is never used. -/
private def pairTerm (μ : U →ₗ[B] V →ₗ[B] W) (x : B) (D : U →+ U) (E : V →+ V)
    (u : U) (v : V) : ℕ → ℕ → W
  | 0, 0 => 0
  | i + 1, 0 => μ (expTerm x D i u) v
  | 0, j + 1 => μ u (expTerm x E j v)
  | i + 1, j + 1 => x • μ (expTerm x D i u) (expTerm x E j v)

private theorem pairTerm_mul (μ : U →ₗ[B] V →ₗ[B] W) (x : B) (D : U →+ U) (E : V →+ V)
    (u : U) (v : V) (i j : ℕ) (h : i + j ≠ 0) :
    x • pairTerm μ x D E u v i j =
      μ ((fun y => x • D y)^[i] u) ((fun y => x • E y)^[j] v) := by
  cases i <;> cases j
  · exact (h rfl).elim
  all_goals simp only [pairTerm, expTerm, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_smul, LinearMap.smul_apply]

private theorem pairTerm_next (μ : U →ₗ[B] V →ₗ[B] W) (x : B) (D : U →+ U) (E : V →+ V)
    (u : U) (v : V) (i j : ℕ) :
    μ (expTerm x D i u) ((fun y => x • E y)^[j] v) +
      μ ((fun y => x • D y)^[i] u) (expTerm x E j v) =
    pairTerm μ x D E u v (i + 1) j + pairTerm μ x D E u v i (j + 1) := by
  cases i <;> cases j <;>
    simp only [pairTerm, expTerm, Function.iterate_succ_apply', Function.iterate_zero_apply,
      map_smul, LinearMap.smul_apply]

/-- The binomial rule for the divided iterates remains true if the Leibniz
identity is only known after multiplication by `a`. -/
private theorem expTerm_pair (μ : U →ₗ[B] V →ₗ[B] W) (x a : B)
    (D : U →+ U) (E : V →+ V) (T : W →+ W)
    (ha : ∀ w, T (a • w) = a • T w)
    (h : ∀ u v, a • T (μ u v) = a • (μ (D u) v + μ u (E v)))
    (u : U) (v : V) (k : ℕ) :
    a • expTerm x T k (μ u v) = a • ∑ p ∈ antidiagonal (k + 1),
      (k + 1).choose p.1 • pairTerm μ x D E u v p.1 p.2 := by
  induction k with
  | zero =>
    rw [sum_antidiagonal_choose_succ_nsmul (pairTerm μ x D E u v) 0]
    simpa only [Nat.antidiagonal_zero, sum_singleton, Nat.choose_zero_right,
      one_smul, pairTerm, expTerm, Function.iterate_zero_apply, add_comm] using h u v
  | succ k ih =>
    have hs : expTerm x T (k + 1) (μ u v) = T (x • expTerm x T k (μ u v)) := by
      rw [expTerm, Function.iterate_succ_apply']
      rfl
    rw [hs, ← ha, smul_comm a x, ih, smul_comm x a, ha,
      sum_antidiagonal_choose_succ_nsmul (pairTerm μ x D E u v) (k + 1),
      ← sum_add_distrib, smul_sum, map_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    have he : i + j = k + 1 := mem_antidiagonal.mp hij
    dsimp only
    rw [smul_comm x, map_nsmul, smul_comm a, pairTerm_mul μ x D E u v i j
      (he ▸ Nat.succ_ne_zero k), h]
    rw [← Nat.choose_symm_of_eq_add he.symm, ← smul_add, smul_comm a,
      add_comm (pairTerm μ x D E u v i (j + 1))]
    exact congrArg ((k + 1).choose i • ·) (congrArg (a • ·) (pairTerm_next μ x D E u v i j))

/-- Separate out both endpoints, leaving exactly the terms with two positive
indices. -/
private theorem expTerm_cross (μ : U →ₗ[B] V →ₗ[B] W) (x a : B)
    (D : U →+ U) (E : V →+ V) (T : W →+ W)
    (ha : ∀ w, T (a • w) = a • T w)
    (h : ∀ u v, a • T (μ u v) = a • (μ (D u) v + μ u (E v)))
    (u : U) (v : V) (k : ℕ) :
    a • (expTerm x T (k + 1) (μ u v) -
      (μ (expTerm x D (k + 1) u) v + μ u (expTerm x E (k + 1) v))) =
    a • ∑ p ∈ antidiagonal k, (k + 2).choose (p.1 + 1) •
      x • μ (expTerm x D p.1 u) (expTerm x E p.2 v) := by
  rw [smul_sub, expTerm_pair μ x a D E T ha h, Nat.sum_antidiagonal_succ,
    Nat.sum_antidiagonal_succ']
  simp only [pairTerm, Nat.choose_zero_right, Nat.choose_self, one_smul, smul_add]
  rw [← add_assoc, add_comm (a • μ u _), add_sub_cancel_left]

private def expCoeff (inv : ℕ → B) (h r : B) (k : ℕ) : B :=
  r * (h * r) ^ k * inv (k + 1).factorial

private theorem expCoeff_zero {m : ℕ} (inv : ℕ → B) {h : B} (r : B)
    (hh : h ^ m = 0) {k : ℕ} (hk : m ≤ k) :
    expCoeff inv h r k = 0 := by
  rw [expCoeff, mul_pow, pow_eq_zero_of_le hk hh, zero_mul, mul_zero, zero_mul]

private theorem expCoeff_choose {m : ℕ} (inv : ℕ → B)
    (hi : ∀ n ≤ m + 1, (n.factorial : B) * inv n.factorial = 1)
    (h r : B) (i j k : ℕ) (he : i + j = k) (hk : k < m) :
    expCoeff inv h r (k + 1) * ((k + 2).choose (i + 1) : B) =
      h * expCoeff inv h r i * expCoeff inv h r j := by
  have hfac : (k + 2).choose (i + 1) * (i + 1).factorial * (j + 1).factorial =
      (k + 2).factorial := by
    rw [show k + 2 = j + 1 + (i + 1) by omega, Nat.mul_right_comm]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  have e : inv (k + 2).factorial * ((k + 2).choose (i + 1) : B) =
      inv (i + 1).factorial * inv (j + 1).factorial := by
    let c := inv (k + 2).factorial * ((k + 2).choose (i + 1) : B)
    have hc : c * ((i + 1).factorial : B) * ((j + 1).factorial : B) = 1 := by
      unfold c
      rw [mul_assoc (inv _), mul_assoc (inv _), ← Nat.cast_mul,
        ← Nat.cast_mul, hfac, mul_comm, hi _ (by omega)]
    calc
      c = c * (((i + 1).factorial : B) * inv (i + 1).factorial) *
          (((j + 1).factorial : B) * inv (j + 1).factorial) := by
            rw [hi _ (by omega), hi _ (by omega), mul_one, mul_one]
      _ = c * ((i + 1).factorial : B) * ((j + 1).factorial : B) *
          (inv (i + 1).factorial * inv (j + 1).factorial) := by ac_rfl
      _ = _ := by rw [hc, one_mul]
  rw [expCoeff, expCoeff, expCoeff, mul_assoc _ (inv _), e, pow_succ, ← he, pow_add]
  ac_rfl

/-- Summing by total degree is valid even at the upper boundary, because
the omitted terms of the square are all zero. -/
private theorem sum_triangle (m : ℕ) (f : ℕ → ℕ → W)
    (hf : ∀ i j, m ≤ i + j → f i j = 0) :
    ∑ k ∈ range m, ∑ p ∈ antidiagonal k, f p.1 p.2 =
      ∑ i ∈ range m, ∑ j ∈ range m, f i j := by
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ f, sum_range_diag_flip]
  refine sum_congr rfl fun i _ => sum_subset (range_mono (Nat.sub_le _ _)) ?_
  intro j _ hj
  exact hf _ _ (by rw [mem_range] at hj; omega)

private def expSum (m : ℕ) (c : ℕ → B) (x : B) (D : U →+ U) (u : U) : U :=
  ∑ i ∈ range m, c i • expTerm x D i u

private theorem sum_cross (m : ℕ) (inv : ℕ → B)
    (hi : ∀ n ≤ m + 1, (n.factorial : B) * inv n.factorial = 1)
    (h r : B) (hh : h ^ m = 0)
    (μ : U →ₗ[B] V →ₗ[B] W) (x : B) (D : U →+ U) (E : V →+ V) (u : U) (v : V) :
    ∑ k ∈ range m, expCoeff inv h r (k + 1) •
        ∑ p ∈ antidiagonal k, (k + 2).choose (p.1 + 1) •
          x • μ (expTerm x D p.1 u) (expTerm x E p.2 v) =
      (h * x) • μ (expSum m (expCoeff inv h r) x D u) (expSum m (expCoeff inv h r) x E v) := by
  let c := expCoeff inv h r
  let f (i j : ℕ) := (h * x) • μ (c i • expTerm x D i u) (c j • expTerm x E j v)
  have hf (i j : ℕ) (hij : m ≤ i + j) : f i j = 0 := by
    have e : h * x * (c i * c j) = 0 := by
      have z := pow_eq_zero_of_le hij hh
      rw [pow_add] at z
      unfold c expCoeff
      rw [mul_pow, mul_pow]
      calc
        _ = h ^ i * h ^ j * (h * x * r * r ^ i * inv (i + 1).factorial *
            (r * r ^ j * inv (j + 1).factorial)) := by ac_rfl
        _ = 0 := by rw [z, zero_mul]
    unfold f
    rw [map_smul μ, LinearMap.smul_apply, map_smul, ← mul_smul (c i), ← mul_smul, e, zero_smul]
  refine Eq.trans (b := ∑ k ∈ range m, ∑ p ∈ antidiagonal k, f p.1 p.2) ?_ ?_
  · refine sum_congr rfl fun k hk => ?_
    rw [smul_sum]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    have he : i + j = k := mem_antidiagonal.mp hij
    dsimp only [f, c]
    rw [← Nat.cast_smul_eq_nsmul B, ← mul_smul, expCoeff_choose inv hi h r i j k he
      (mem_range.mp hk), map_smul μ, LinearMap.smul_apply, map_smul, ← mul_smul, ← mul_smul,
      ← mul_smul]
    congr 1
    ac_rfl
  · rw [sum_triangle _ f hf]
    simp only [f, c, expSum, map_sum, LinearMap.sum_apply, smul_sum]
    rw [sum_comm]

private def termError (μ : U →ₗ[B] V →ₗ[B] W) (x : B)
    (D : U →+ U) (E : V →+ V) (T : W →+ W) (u : U) (v : V) (k : ℕ) : W :=
  expTerm x T k (μ u v) - (μ (expTerm x D k u) v + μ u (expTerm x E k v))

private theorem sum_errors (m : ℕ) (c : ℕ → B) (hc : c m = 0)
    (μ : U →ₗ[B] V →ₗ[B] W) (x : B) (D : U →+ U) (E : V →+ V) (T : W →+ W)
    (u : U) (v : V) :
    expSum m c x T (μ u v) - (μ (expSum m c x D u) v + μ u (expSum m c x E v)) =
      (∑ k ∈ range m, c (k + 1) • termError μ x D E T u v (k + 1)) +
        c 0 • termError μ x D E T u v 0 := by
  rw [← sum_range_succ' (fun i => c i • termError μ x D E T u v i), sum_range_succ,
    hc, zero_smul, add_zero]
  simp only [termError, expSum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_sub, smul_add, sum_sub_distrib, sum_add_distrib]

private theorem later_errors (m : ℕ) (inv : ℕ → B)
    (hi : ∀ n ≤ m + 1, (n.factorial : B) * inv n.factorial = 1)
    (h r : B) (hh : h ^ m = 0)
    (μ : U →ₗ[B] V →ₗ[B] W) (x a : B) (D : U →+ U) (E : V →+ V) (T : W →+ W)
    (ha : ∀ w, T ((a * h) • w) = (a * h) • T w)
    (hl : ∀ u v, (a * h) • T (μ u v) = (a * h) • (μ (D u) v + μ u (E v)))
    (u : U) (v : V) :
    a • (∑ k ∈ range m, expCoeff inv h r (k + 1) • termError μ x D E T u v (k + 1)) =
      a • (h * x) • μ (expSum m (expCoeff inv h r) x D u)
        (expSum m (expCoeff inv h r) x E v) := by
  rw [← sum_cross m inv hi h r hh, smul_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : a * expCoeff inv h r (k + 1) =
      r * (h * r) ^ k * r * inv (k + 2).factorial * (a * h) := by
    rw [expCoeff, pow_succ]
    ac_rfl
  rw [← mul_smul, ← mul_smul, e, mul_smul _ (a * h), mul_smul _ (a * h)]
  exact congrArg (_ • ·) (expTerm_cross μ x _ D E T ha hl u v k)

/-- Once multiplication by `a * h` kills the ordinary Leibniz error, the two
errors after multiplication by `a` differ only by the unit `r`. -/
private theorem exp_step (m : ℕ) (inv : ℕ → B)
    (hi : ∀ n ≤ m + 1, (n.factorial : B) * inv n.factorial = 1)
    (h r : B) (hh : h ^ m = 0) (hr : IsUnit r)
    (μ : U →ₗ[B] V →ₗ[B] W) (x a : B) (D : U →+ U) (E : V →+ V) (T : W →+ W)
    (ha : ∀ w, T ((a * h) • w) = (a * h) • T w)
    (hl : ∀ u v, (a * h) • T (μ u v) = (a * h) • (μ (D u) v + μ u (E v)))
    (u : U) (v : V) :
    let c := expCoeff inv h r
    a • expSum m c x T (μ u v) = a • (μ (expSum m c x D u) v + μ u (expSum m c x E v) +
      (h * x) • μ (expSum m c x D u) (expSum m c x E v)) ↔
      a • T (μ u v) = a • (μ (D u) v + μ u (E v)) := by
  have h0 : expCoeff inv h r 0 = r := by
    have e := hi 1 (Nat.succ_pos m)
    rw [Nat.factorial_one, Nat.cast_one, one_mul] at e
    rw [expCoeff, pow_zero, mul_one, zero_add, Nat.factorial_one, e, mul_one]
  dsimp only
  rw [smul_add, add_comm (a • (_ + _)), ← sub_eq_iff_eq_add, ← smul_sub,
    sum_errors m _ (expCoeff_zero inv r hh le_rfl), smul_add,
    later_errors m inv hi h r hh μ x a D E T ha hl, add_eq_left, h0, smul_comm a r,
    hr.smul_eq_zero, termError, smul_sub, sub_eq_zero]
  rfl

private theorem expSum_spec (m : ℕ) (inv : ℕ → B) (h r x : B) (D D' : U →+ U)
    (hD : ∀ u, D' u = r • ∑ k ∈ range m, ((h * r) ^ k * inv (k + 1).factorial) •
      D ((fun y => x • D y)^[k] u)) (u : U) :
    expSum m (expCoeff inv h r) x D u = D' u := by
  rw [hD, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [expCoeff, mul_assoc, mul_smul]
  rfl

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. The divided exponential transforms the Leibniz
rule for a bilinear pairing into its twisted version, in both directions.
Here `r` represents `λ/h`. No regularity of `h` or `x` on the modules is needed. -/
public theorem divided_exp_leibniz_iff (m : ℕ) (inv : ℕ → B)
    (hi : ∀ n ≤ m + 1, (n.factorial : B) * inv n.factorial = 1)
    (h r x : B) (hh : h ^ m = 0) (hr : IsUnit r)
    (μ : U →ₗ[B] V →ₗ[B] W) (D D' : U →+ U) (E E' : V →+ V) (T T' : W →+ W)
    (ht : ∀ w, T (h • w) = h • T w)
    (hD : ∀ u, D' u = r • ∑ k ∈ range m, ((h * r) ^ k * inv (k + 1).factorial) •
      D ((fun y => x • D y)^[k] u))
    (hE : ∀ v, E' v = r • ∑ k ∈ range m, ((h * r) ^ k * inv (k + 1).factorial) •
      E ((fun y => x • E y)^[k] v))
    (hT : ∀ w, T' w = r • ∑ k ∈ range m, ((h * r) ^ k * inv (k + 1).factorial) •
      T ((fun y => x • T y)^[k] w)) :
    (∀ u v, T' (μ u v) = μ (D' u) v + μ u (E' v) + (h * x) • μ (D' u) (E' v)) ↔
    (∀ u v, T (μ u v) = μ (D u) v + μ u (E v)) := by
  have hp (k : ℕ) (w : W) : T (h ^ k • w) = h ^ k • T w := by
    induction k with
    | zero => rw [pow_zero, one_smul, one_smul]
    | succ k ih => rw [pow_succ', mul_smul, ht, ih, mul_smul]
  have step (k : ℕ) (hl : ∀ u v, h ^ (k + 1) • T (μ u v) =
      h ^ (k + 1) • (μ (D u) v + μ u (E v))) (u : U) (v : V) :
      h ^ k • T' (μ u v) =
        h ^ k • (μ (D' u) v + μ u (E' v) + (h * x) • μ (D' u) (E' v)) ↔
      h ^ k • T (μ u v) = h ^ k • (μ (D u) v + μ u (E v)) := by
    rw [pow_succ] at hl
    have e := exp_step m inv hi h r hh hr μ x (h ^ k) D E T
      (by rw [← pow_succ]; exact hp _) hl u v
    simpa only [expSum_spec m inv h r x D D' hD, expSum_spec m inv h r x E E' hE,
      expSum_spec m inv h r x T T' hT] using e
  constructor
  · intro hq
    have H (k : ℕ) (hk : k ≤ m) : ∀ u v, h ^ k • T (μ u v) =
        h ^ k • (μ (D u) v + μ u (E v)) := by
      induction hk using Nat.decreasingInduction with
      | self => intro u v; rw [hh, zero_smul, zero_smul]
      | of_succ k _ ih => exact fun u v => (step k ih u v).mp (by rw [hq])
    simpa only [pow_zero, one_smul] using H 0 (Nat.zero_le m)
  · intro hn u v
    have e := (step 0 (by intro u v; rw [hn]) u v).mpr (by rw [hn])
    simpa only [pow_zero, one_smul] using e

end DividedExponential

end Masullo.ADII.Scholze
