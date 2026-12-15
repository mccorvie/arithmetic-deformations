module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.2, p. 28. Polynomial interpolation for the logarithm
of a dilation on functions, directly over the finite precision ring. -/

noncomputable section
namespace Masullo.ADII.Scholze

section Interpolation

open Polynomial

variable {B : Type*} [CommRing B]

/-- Interpolation at consecutive integers only needs their pairwise differences
to be units. In particular the coefficient ring can have nilpotents. -/
private theorem sec9g_interpolate (n : ℕ) (inv : ℕ → B)
    (hi : ∀ j < n, ((j + 1 : ℕ) : B) * inv (j + 1) = 1)
    (P : B[X]) (a : B) (hd : P.natDegree ≤ n) (he : ∀ j ≤ n, P.eval (a + (j : ℕ)) = 0) :
    P = 0 := by
  nontriviality B
  induction n generalizing P a with
  | zero =>
    have h0 := he 0 le_rfl
    rw [Nat.cast_zero, add_zero, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),
      eval_C] at h0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd), h0, map_zero]
  | succ n ih =>
    have ha : IsRoot P a := by
      simpa only [IsRoot.def, Nat.cast_zero, add_zero] using he 0 (Nat.zero_le _)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr ha
    by_cases hq : Q = 0
    · rw [hq, mul_zero]
    rw [(monic_X_sub_C a).natDegree_mul' hq, natDegree_X_sub_C, add_comm] at hd
    suffices Q = 0 by rw [this, mul_zero]
    refine ih (fun j hj => hi j (Nat.lt_succ_of_lt hj)) Q (a + 1)
      (Nat.le_of_succ_le_succ hd) (fun j hj => ?_)
    have h1 := he (j + 1) (Nat.succ_le_succ hj)
    rw [eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left] at h1
    have h2 := congrArg (inv (j + 1) * ·) h1
    rw [← mul_assoc, mul_comm (inv _), hi j (Nat.lt_succ_of_le hj), one_mul, mul_zero,
      Nat.cast_add, Nat.cast_one, add_comm (j : B), ← add_assoc] at h2
    exact h2

private theorem sec9g_falling_degree (B : Type*) [CommRing B] (k : ℕ) :
    (descPochhammer B k).natDegree ≤ k := by
  induction k with
  | zero => rw [descPochhammer_zero, natDegree_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, ← C_eq_natCast]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (natDegree_X_sub_C_le _))

/-- The linear term of the falling factorial determines the logarithm coefficients. -/
private theorem sec9g_falling_one (B : Type*) [CommRing B] (k : ℕ) :
    (descPochhammer B (k + 1)).coeff 1 = (-1 : B) ^ k * k.factorial := by
  induction k with
  | zero => simp only [zero_add, descPochhammer_one, coeff_X_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, ← C_eq_natCast, mul_sub, coeff_sub, coeff_mul_X,
      coeff_mul_C, ih, coeff_zero_eq_eval_zero, descPochhammer_ne_zero_eval_zero _ (Nat.succ_ne_zero k),
      zero_sub, pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_neg_one, neg_mul,
      mul_assoc, mul_comm (k.factorial : B)]

private theorem sec9g_newton (σ : B →+* B) (x : B) (n : ℕ) :
    (⇑σ)^[n] x = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : B) * (fun y => σ y - y)^[k] x := by
  let D : Module.End ℤ B := σ.toAddMonoidHom.toIntLinearMap - 1
  have h : D + 1 = σ.toAddMonoidHom.toIntLinearMap := sub_add_cancel _ _
  have e := DFunLike.congr_fun ((Commute.one_right D).add_pow n) x
  rw [h] at e
  simp only [LinearMap.sum_apply, one_pow, mul_one, mul_apply_eq_comp, natCast_apply_eq_smul,
    map_nsmul] at e
  simp only [pow_apply_eq_iterate, nsmul_eq_mul] at e
  exact e

private def sec9g_shift_poly (σ : B →+* B) (m : ℕ) (inv : ℕ → B) (x : B) : B[X] :=
  ∑ k ∈ Finset.range (m + 1), descPochhammer B k *
    C (inv k.factorial * (fun y => σ y - y)^[k] x)

/-- At the interpolation points the binomial polynomial gives actual iterates. -/
private theorem sec9g_shift_eval (σ : B →+* B) (m : ℕ) (inv : ℕ → B)
    (hfac : ∀ k ≤ m, (k.factorial : B) * inv k.factorial = 1)
    (x : B) (n : ℕ) (hn : n ≤ m) :
    (sec9g_shift_poly σ m inv x).eval (n : B) = (⇑σ)^[n] x := by
  rw [sec9g_shift_poly, eval_finsetSum, sec9g_newton]
  have hs : Finset.range (n + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.succ_le_succ hn)
  refine Eq.trans ?_ (Finset.sum_subset hs ?_).symm
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm (k.factorial : B),
      mul_assoc, ← mul_assoc (k.factorial : B), hfac k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
      one_mul]
  · intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (fun h => hk (Finset.mem_range.mpr
      (Nat.lt_succ_of_le h)))), Nat.cast_zero, zero_mul]

private theorem sec9g_shift_degree (σ : B →+* B) (m : ℕ) (inv : ℕ → B) (x : B) :
    (sec9g_shift_poly σ m inv x).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (natDegree_mul_C_le _ _).trans ((sec9g_falling_degree B k).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

private theorem sec9g_difference_dvd (σ : B →+* B) (t : B) (ht : σ t = t)
    (hd : ∀ x, t ∣ σ x - x) (k : ℕ) (x : B) :
    t ^ k ∣ (fun y => σ y - y)^[k] x := by
  induction k with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    rw [Function.iterate_succ_apply', hy, map_mul, map_pow, ht, ← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ (hd y)

/-- Each difference contributes one power of the parameter. This keeps the
degree of a product within the interpolation range. -/
private theorem sec9g_product_degree (σ : B →+* B) (m : ℕ) (inv : ℕ → B)
    (t : B) (ht : σ t = t) (hd : ∀ x, t ∣ σ x - x) (hm : t ^ m = 0) (x y : B) :
    (sec9g_shift_poly σ m inv x * sec9g_shift_poly σ m inv y).natDegree ≤ m := by
  rw [sec9g_shift_poly, sec9g_shift_poly, Finset.sum_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases hij : i + j ≤ m
  · exact natDegree_mul_le.trans ((Nat.add_le_add
      ((natDegree_mul_C_le _ _).trans (sec9g_falling_degree B i))
      ((natDegree_mul_C_le _ _).trans (sec9g_falling_degree B j))).trans hij)
  · have e : (fun z => σ z - z)^[i] x * (fun z => σ z - z)^[j] y = 0 := by
      have h := mul_dvd_mul (sec9g_difference_dvd σ t ht hd i x)
        (sec9g_difference_dvd σ t ht hd j y)
      rw [← pow_add, pow_eq_zero_of_le (Nat.le_of_not_ge hij) hm, zero_dvd_iff] at h
      exact h
    rw [mul_mul_mul_comm, ← map_mul, mul_mul_mul_comm (inv _), e, mul_zero,
      map_zero, mul_zero, natDegree_zero]
    exact Nat.zero_le _

private theorem sec9g_shift_one (σ : B →+* B) (m : ℕ) (inv : ℕ → B)
    (hi : ∀ j < m, ((j + 1 : ℕ) : B) * inv (j + 1) = 1)
    (hfac : ∀ k ≤ m, (k.factorial : B) * inv k.factorial = 1) (x : B) :
    (sec9g_shift_poly σ m inv x).coeff 1 =
      ∑ j ∈ Finset.range m, (-1 : B) ^ j * inv (j + 1) * (fun y => σ y - y)^[j + 1] x := by
  rw [sec9g_shift_poly, finsetSum_coeff, Finset.sum_range_succ', descPochhammer_zero,
    one_mul, coeff_C_of_ne_zero one_ne_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm := Finset.mem_range.mp hj
  have e : (j.factorial : B) * inv (j + 1).factorial = inv (j + 1) := by
    refine left_inv_eq_right_inv ?_ (hi _ hjm)
    rw [mul_comm, ← mul_assoc, ← Nat.cast_mul, ← Nat.factorial_succ]
    exact hfac _ hjm
  rw [coeff_mul_C, sec9g_falling_one, ← mul_assoc, mul_assoc ((-1 : B) ^ j), e]

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. The finite logarithm of an endomorphism
fixing a nilpotent parameter and congruent to the identity modulo that parameter
is a derivation. Interpolating at `0,…,m` works over the precision ring itself. -/
public theorem exists_finiteLog_derivation [alg : Algebra ℤ B] (σ : B →+* B) (m : ℕ) (inv : ℕ → B)
    (hinv : ∀ k : ℕ, 0 < k → k ∣ (m + 1).factorial → (k : B) * inv k = 1)
    (t : B) (ht : σ t = t) (hd : ∀ x, t ∣ σ x - x) (hm : t ^ m = 0) :
    ∃ D : Derivation ℤ B B, ∀ x, D x =
      ∑ j ∈ Finset.range m, (-1 : B) ^ j * inv (j + 1) * (fun y => σ y - y)^[j + 1] x := by
  have halg : alg = Ring.toIntAlgebra B := Subsingleton.elim _ _
  subst alg
  have hi (j : ℕ) (hj : j < m) : ((j + 1 : ℕ) : B) * inv (j + 1) = 1 :=
    hinv _ (Nat.succ_pos _) (Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ hj.le))
  have hfac (k : ℕ) (hk : k ≤ m) : (k.factorial : B) * inv k.factorial = 1 :=
    hinv _ (Nat.factorial_pos _) (Nat.factorial_dvd_factorial (Nat.le_succ_of_le hk))
  let P := sec9g_shift_poly σ m inv
  have hdeg (x : B) : (P x).natDegree ≤ m := sec9g_shift_degree σ m inv x
  have hev (x : B) (n : ℕ) (hn : n ≤ m) : (P x).eval (n : B) = (⇑σ)^[n] x :=
    sec9g_shift_eval σ m inv hfac x n hn
  have ha (x y : B) : P (x + y) = P x + P y := by
    apply sub_eq_zero.mp
    refine sec9g_interpolate m inv hi _ 0 (natDegree_sub_le _ _ |>.trans (max_le (hdeg _)
      ((natDegree_add_le _ _).trans (max_le (hdeg _) (hdeg _))))) fun n hn => ?_
    rw [zero_add, eval_sub, eval_add, hev _ _ hn, hev _ _ hn, hev _ _ hn, iterate_map_add, sub_self]
  have hmul (x y : B) : P (x * y) = P x * P y := by
    apply sub_eq_zero.mp
    refine sec9g_interpolate m inv hi _ 0 (natDegree_sub_le _ _ |>.trans (max_le (hdeg _)
      (sec9g_product_degree σ m inv t ht hd hm x y))) fun n hn => ?_
    rw [zero_add, eval_sub, eval_mul, hev _ _ hn, hev _ _ hn, hev _ _ hn, iterate_map_mul, sub_self]
  have hc (x : B) : (P x).coeff 0 = x := by
    rw [coeff_zero_eq_eval_zero, ← Nat.cast_zero, hev _ _ (Nat.zero_le _)]
    rfl
  let L : B →+ B := AddMonoidHom.mk' (fun x => (P x).coeff 1)
    (fun x y => by rw [ha, coeff_add])
  let D : Derivation ℤ B B := Derivation.mk' L.toIntLinearMap (fun x y => by
    change (P (x * y)).coeff 1 = x * (P y).coeff 1 + y * (P x).coeff 1
    rw [hmul, mul_coeff_one, hc, hc, mul_comm y])
  exact ⟨D, sec9g_shift_one σ m inv hi hfac⟩

end Interpolation

end Masullo.ADII.Scholze
