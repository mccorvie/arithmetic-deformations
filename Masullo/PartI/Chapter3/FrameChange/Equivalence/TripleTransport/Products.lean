module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients
import Mathlib.Tactic.LinearCombination

/-! Complete (2026-12-13), §I.3.5.7, p. 112. Multiplication of the integral
Newton coefficients. The structure constants are computed by the twisted
Leibniz rule and the recurrence for multiplication by the second variable.
We prove this expansion over the universal field and then specialize the
polynomial identity to the integral test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PDNewton

open Polynomial TauCeti QCrys Finset

section Constants

variable {B : Type} [CommRing B]

/-- Coefficient of Γₖ in ΓᵢΓⱼ. The last term accounts for the product of
derivatives in the tensor connection. -/
@[expose] def productCoeff (r s : B) : ℕ → ℕ → ℕ → B
  | 0, j, k => if k = j then 1 else 0
  | i+1, 0, k => if k = i+1 then 1 else 0
  | _+1, _+1, 0 => 0
  | i+1, j+1, k+1 =>
      productCoeff r s i (j+1) k + productCoeff r s (i+1) j k +
        (r-1) * (r^k*s * productCoeff r s i j k +
          qInteger r k * productCoeff r s i j (k-1))
termination_by _ _ k => k

private theorem productCoeff_bound (r s : B) (i j k : ℕ) (h : i+j < k) :
    productCoeff r s i j k = 0 := by
  induction k using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    match i, j, k with
    | 0, j, k => rw [productCoeff, ite_eq_right (by omega)]
    | i+1, 0, k => rw [productCoeff, ite_eq_right (by omega)]
    | i+1, j+1, 0 => rw [productCoeff]
    | i+1, j+1, k+1 =>
      rw [productCoeff, ih k (by omega) _ _ (by omega), ih k (by omega) _ _ (by omega),
        ih k (by omega) _ _ (by omega), ih (k-1) (by omega) _ _ (by omega)]
      simp

private theorem map_productCoeff {E : Type} [CommRing E] (f : B →+* E) (r s : B) (i j k : ℕ) :
    f (productCoeff r s i j k) = productCoeff (f r) (f s) i j k := by
  induction k using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    match i, j, k with
    | 0, j, k => simp only [productCoeff, apply_ite f, map_one, map_zero]
    | i+1, 0, k => simp only [productCoeff, apply_ite f, map_one, map_zero]
    | i+1, j+1, 0 => simp only [productCoeff, map_zero]
    | i+1, j+1, k+1 =>
      rw [productCoeff, productCoeff]
      simp only [map_add, map_mul, map_sub, map_one, map_pow, map_qInteger, ih k (by omega),
        ih (k-1) (by omega)]

end Constants

namespace Product

local notation "R₀" => Polynomial ℤ
local notation "A" => Polynomial R₀
local notation "K" => FractionRing A
local notation "ι" => algebraMap A K
local notation "Q" => (X : A)
local notation "x₀" => (C (X : R₀) : A)
local notation "q" => ι Q
local notation "x" => ι x₀
local notation "t" => C (q-1) * (X : K[X])
private def shift : K[X] →+* K[X] := eval₂RingHom C (C q * X)

private theorem shift_X : shift X = C q * X := eval₂_X ..
private theorem shift_C (a : K) : shift (C a) = C a := eval₂_C ..

private theorem q_ne : q - 1 ≠ 0 := by
  rw [← map_one ι, ← map_sub, ne_eq, map_eq_zero_iff ι (IsFractionRing.injective A K)]
  simpa using X_sub_C_ne_zero (1 : R₀)

private theorem fac_ne (n : ℕ) : qFactorial q n ≠ 0 := by
  rw [← TauCeti.map_qFactorial, ne_eq, map_eq_zero_iff ι (IsFractionRing.injective A K)]
  exact qFactorial_X_ne_zero n

private theorem int_ne {n : ℕ} (hn : 0 < n) : qInteger q n ≠ 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have h := fac_ne (n+1)
    rw [qFactorial_succ, ← qInteger_eq_sum] at h
    exact right_ne_zero_of_mul h

private theorem coeff_shift (f : K[X]) (i : ℕ) :
    (shift f).coeff i = f.coeff i * q ^ i := by
  induction f using Polynomial.induction_on' with
  | add f g h k => rw [map_add, coeff_add, h, k, coeff_add, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, shift_C, map_pow, shift_X, mul_pow,
      ← mul_assoc, ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    simp only [Finsupp.single_apply]
    split <;> simp_all

private theorem der_coeff {f g : K[X]} (h : shift f = f + t*g) (i : ℕ) :
    g.coeff i = f.coeff (i+1) * qInteger q (i+1) := by
  have e := coeff_shift f (i+1)
  rw [h, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul] at e
  apply mul_right_cancel₀ q_ne
  rw [mul_assoc, qInteger_mul_sub_one]
  linear_combination e

private theorem unique_primitive {f g : K[X]} (he : eval x f = eval x g)
    (h : shift f - f = shift g - g) : f = g := by
  let w := f-g
  have hw : shift w = w + t * 0 := by
    dsimp only [w]
    rw [map_sub]; linear_combination h
  have hd : w.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|i) hi
    · omega
    have hc := der_coeff hw i
    rw [coeff_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right (int_ne (by omega))
  have hz : eval x w = 0 := by simp only [w, eval_sub, he, sub_self]
  rw [eq_C_of_natDegree_eq_zero hd, eval_C] at hz
  exact sub_eq_zero.mp ((eq_C_of_natDegree_eq_zero hd).trans (by rw [hz, map_zero]))

private def series (f : ℕ → K) (N : ℕ) := ∑ k ∈ range N, C (f k) * weight k

private theorem series_diag (f : ℕ → K) (N : ℕ) : eval x (series f (N+1)) = f 0 := by
  rw [series, sum_range_succ', eval_add, eval_finsetSum]
  simp only [eval_mul, eval_C, weight_diag, mul_zero, sum_const_zero, zero_add, weight_zero,
    mul_one]

private theorem series_diff (f : ℕ → K) (N : ℕ) :
    shift (series f (N+1)) - series f (N+1) = t * series (fun k => f (k+1)) N := by
  rw [series, sum_range_succ', map_add, weight_zero, mul_one, shift_C, add_sub_add_right_eq_sub]
  rw [map_sum, ← sum_sub_distrib, series, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [map_mul, shift_C, show shift (weight (k+1)) = _ from weight_shift k]
  ring

private theorem series_var (f : ℕ → K) (N : ℕ) (h : f N = 0) :
    series (fun k => q^k*x * f k + qInteger q k * f (k-1)) (N+1) =
      X * series f (N+1) := by
  have hX (k : ℕ) : X * (C (f k) * weight k) =
      C (q^k*x*f k) * weight k + C (qInteger q (k+1)*f k) * weight (k+1) := by
    simp only [map_mul, map_pow]
    linear_combination -C (f k) * weight_succ k
  simp only [series, map_add, add_mul, sum_add_distrib, mul_sum, hX]
  congr 1
  rw [sum_range_succ', sum_range_succ (fun k => C (qInteger q (k+1)*f k) * weight (k+1))]
  simp only [Nat.add_sub_cancel, qInteger_zero, zero_mul, h, mul_zero, map_zero]

private theorem series_step (i j N : ℕ) (hn : i+j < N) :
    series (fun k => productCoeff q x (i+1) (j+1) (k+1)) (N+1) =
      series (productCoeff q x i (j+1)) (N+1) + series (productCoeff q x (i+1) j) (N+1) +
      t * series (productCoeff q x i j) (N+1) := by
  rw [mul_assoc, ← series_var _ _ (productCoeff_bound _ _ i j N hn)]
  simp only [series, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  rw [productCoeff, map_add, map_add, map_mul, add_mul, add_mul, mul_assoc]

private theorem expansion (N i j : ℕ) (h : i+j < N) :
    series (productCoeff q x i j) N = weight i * weight j := by
  induction N generalizing i j with
  | zero => omega
  | succ N ih =>
    match i, j with
    | 0, j =>
      simp only [series, productCoeff, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_range, weight_zero, ite_eq_left (show j < N+1 by omega)]
    | i+1, 0 =>
      simp only [series, productCoeff, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_range, weight_zero, mul_one, ite_eq_left (show i+1 < N+1 by omega)]
    | i+1, j+1 =>
      apply unique_primitive
      · rw [series_diag, productCoeff, eval_mul, weight_diag, zero_mul]
      rw [series_diff, map_mul, show shift (weight (i+1)) = _ from weight_shift i,
        show shift (weight (j+1)) = _ from weight_shift j]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
      rw [series_step i j n (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
      ring

variable {p : ℕ} [Fact p.Prime] {T : PDTest p} {u v : T.B}

private theorem spec_sum (s : Finset ℕ) {f : ℕ → K[X]} {z : ℕ → T.B}
    (h : ∀ i, Specializes T u v (f i) (z i)) :
    Specializes T u v (∑ i ∈ s, f i) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Specializes.const (T := T) (u := u) (v := v) 0)
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i).add ih

private theorem spec_coeff (i j k : ℕ) :
    Specializes T u v (C (productCoeff q x i j k)) (productCoeff T.q u i j k) := by
  simpa only [map_productCoeff, coeffMap_x, coeffMap_Q] using
    (Specializes.const (T := T) (u := u) (v := v) (productCoeff Q x₀ i j k))

end Product

open DeltaRing

/-- Linearization of a product of two integral Newton coefficients.
The sum can be taken to any order strictly larger than the total degree. -/
theorem value_product {p : ℕ} [Fact p.Prime] {T : PDTest p} {u v : T.B}
    (hu : delta p u = 0) (hv : delta p v = 0) (hm : v-u ∈ T.J)
    (N i j : ℕ) (hn : i+j < N) :
    (∑ k ∈ range N, productCoeff T.q u i j k * value T u v hu hv hm k) =
      value T u v hu hv hm i * value T u v hu hv hm j := by
  have h := Product.spec_sum (range N) (fun k =>
    (Product.spec_coeff i j k).mul (value_spec T u v hu hv hm k))
  have e := Product.expansion N i j hn
  rw [Product.series] at e
  rw [e] at h
  exact Specializes.unique hu hv hm h
    ((value_spec T u v hu hv hm i).mul (value_spec T u v hu hv hm j))

end Masullo.ADII.Scholze.PDNewton

namespace Masullo.ADII.Scholze

open TauCeti Finset PDNewton
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b : Ah(R) →+* T.B}

/-- The full integral multiplication law, including the extra terms of the
q-Leibniz rule, factors over the coordinates of the given frame. -/
theorem pdTaylorCoeff_product (ab : Endpoints T F F a b) (μ κ : Fin d → ℕ)
    (N : ℕ) (hN : ∀ i, μ i + κ i < N) :
    ∑ ν ∈ Fintype.piFinset (fun _ : Fin d => range N),
      (∏ i, productCoeff T.q (a (F.lift.t i)) (μ i) (κ i) (ν i)) * pdTaylorCoeff T a b ab ν =
    pdTaylorCoeff T a b ab μ * pdTaylorCoeff T a b ab κ := by
  have hm (i : Fin d) : b (F.lift.t i) - a (F.lift.t i) ∈ T.J := by
    rw [← neg_sub]
    exact neg_mem (ab.agree _)
  let f := fun i k => productCoeff T.q (a (F.lift.t i)) (μ i) (κ i) k *
    value T _ _ (ab.x i) (ab.y i) (hm i) k
  calc
    _ = ∏ i, ∑ k ∈ range N, f i k := by
      rw [prod_univ_sum]
      refine sum_congr rfl fun ν _ => ?_
      rw [pdTaylorCoeff, ← prod_mul_distrib]
    _ = _ := by
      rw [pdTaylorCoeff, pdTaylorCoeff, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => value_product (ab.x i) (ab.y i) (hm i) N _ _ (hN i)

end Masullo.ADII.Scholze
