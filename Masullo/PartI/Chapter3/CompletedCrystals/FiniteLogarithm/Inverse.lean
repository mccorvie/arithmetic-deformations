module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.2, p. 28. Inversion of the two divided series over a
ring with the finite denominators inverted. We work in a polynomial variable
until after extracting the initial factor, so specialization requires no
regularity assumptions on the parameters or on the module. -/

noncomputable section
namespace Masullo.ADII.Scholze

open Polynomial

section DividedPolynomials

variable {K : Type*} [CommRing K]

private def truncPoly (m : ℕ) (c : ℕ → K) : K[X] :=
  ∑ j ∈ Finset.range m, C (c j) * X ^ j

private theorem truncPoly_coeff {m n : ℕ} (c : ℕ → K) (hn : n < m) :
    (truncPoly m c).coeff n = c n := by
  rw [truncPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, ite_eq_left hn]

/-- The same differential equation with the parameters exchanged describes
the inverse substitution. We use it for the pairs (1,0) and (0,1). -/
private def polyEquation (m : ℕ) (a b : K) (P : K[X]) : Prop :=
  X ^ m ∣ (1 + C a * X) * derivative P - (1 + C b * P)

private theorem polyEquation_iff (m : ℕ) (a b : K) (P : K[X]) :
    polyEquation m a b (X * P) ↔
      (0 < m → P.coeff 0 = 1) ∧ ∀ n : ℕ, n + 1 < m →
        P.coeff (n + 1) * ((n + 1 + 1 : ℕ) : K) +
          a * (P.coeff n * ((n + 1 : ℕ) : K)) = b * P.coeff n := by
  rw [polyEquation, X_pow_dvd_iff, add_mul, one_mul, mul_assoc (C a)]
  simp only [coeff_sub, sub_eq_zero, coeff_add, coeff_C_mul]
  have split (p : ℕ → Prop) : (∀ d, p d) ↔ p 0 ∧ ∀ n, p (n + 1) :=
    ⟨fun h => ⟨h 0, fun n => h (n + 1)⟩, fun h d => by cases d with
      | zero => exact h.1
      | succ n => exact h.2 n⟩
  rw [split]
  simp only [coeff_X_mul_zero, coeff_X_mul, coeff_derivative, coeff_one, Nat.succ_ne_zero,
    ite_true, ite_false, Nat.cast_zero, Nat.cast_succ, zero_add, mul_one, mul_zero, add_zero]

/-- The chain rule composes the congruences because the inner polynomial
is a multiple of the formal variable. -/
private theorem polyEquation_comp {m : ℕ} {a b : K} {P Q : K[X]}
    (hp : polyEquation m a b (X * P)) (hq : polyEquation m b a (X * Q)) :
    polyEquation m a a (X * (P * Q.comp (X * P))) := by
  have he : X * (P * Q.comp (X * P)) = (X * Q).comp (X * P) := by
    rw [mul_comp, X_comp, mul_assoc]
  unfold polyEquation at *
  have h := dvd_mul_of_dvd_left hp ((derivative (X * Q)).comp (X * P))
  obtain ⟨S, hs⟩ := hq
  have hc := congrArg (fun f : K[X] => f.comp (X * P)) hs
  simp only [sub_comp, mul_comp, add_comp, one_comp, C_comp, X_comp, pow_comp, mul_pow] at hc
  rw [mul_assoc (X ^ m)] at hc
  have hd := dvd_add h (dvd_of_mul_right_eq _ hc.symm)
  rw [sub_mul, sub_add_sub_cancel, mul_assoc, ← derivative_comp, mul_assoc X P, ← he] at hd
  exact hd

/-- In the composite equation both parameters agree. Its unique solution
through degree `m` is `X`, so the divided polynomial is one modulo `X^m`. -/
private theorem polyEquation_unique {m : ℕ} {a : K} {P : K[X]} (inv : ℕ → K)
    (hi : ∀ j < m, ((j + 1 : ℕ) : K) * inv (j + 1) = 1)
    (hp : polyEquation m a a (X * P)) : X ^ m ∣ P - 1 := by
  obtain ⟨h₀, hs⟩ := (polyEquation_iff _ _ _ _).mp hp
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, sub_eq_zero]
  induction n with
  | zero => rw [AddMonoidAlgebra.coeff_one_zero, h₀ hn]
  | succ n ih =>
    have e := hs n hn
    have h : P.coeff n * ((n + 1 : ℕ) : K) = P.coeff n := by
      rw [ih (Nat.lt_of_succ_lt hn), coeff_one]
      cases n <;> simp only [zero_add, Nat.cast_one, Nat.succ_ne_zero, ite_true,
        ite_false, zero_mul, mul_one]
    rw [h, add_eq_right] at e
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero _), ← mul_one (P.coeff _),
      ← hi _ hn, ← mul_assoc, e, zero_mul]

private theorem truncLog_equation (m : ℕ) (inv : ℕ → K)
    (hi : ∀ j < m, ((j + 1 : ℕ) : K) * inv (j + 1) = 1) :
    polyEquation m 1 0 (X * truncPoly m (fun j => (-1 : K) ^ j * inv (j + 1))) := by
  have h (j : ℕ) (hj : j < m) : (-1 : K) ^ j * inv (j + 1) * ((j + 1 : ℕ) : K) = (-1) ^ j := by
    rw [mul_assoc, mul_comm (inv _), hi _ hj, mul_one]
  rw [polyEquation_iff]
  constructor
  · intro hm
    rw [truncPoly_coeff _ hm, pow_zero, one_mul]
    simpa only [zero_add, Nat.cast_one, one_mul] using hi _ hm
  · intro n hn
    have hn' := Nat.lt_of_succ_lt hn
    rw [truncPoly_coeff _ hn, truncPoly_coeff _ hn', h _ hn, h _ hn', one_mul, zero_mul,
      pow_succ, mul_neg_one, neg_add_cancel]

private theorem truncExp_equation (m : ℕ) (inv : ℕ → K)
    (hf : ∀ j < m, ((j + 1).factorial : K) * inv (j + 1).factorial = 1) :
    polyEquation m 0 1 (X * truncPoly m (fun j => inv (j + 1).factorial)) := by
  rw [polyEquation_iff]
  constructor
  · intro hm
    rw [truncPoly_coeff _ hm]
    simpa only [zero_add, Nat.factorial_one, Nat.cast_one, one_mul] using hf _ hm
  · intro n hn
    have hn' := Nat.lt_of_succ_lt hn
    rw [truncPoly_coeff _ hn, truncPoly_coeff _ hn', zero_mul, add_zero, one_mul]
    refine left_inv_eq_right_inv ?_ (hf _ hn')
    rw [mul_assoc, ← Nat.cast_mul, ← Nat.factorial_succ, mul_comm, hf _ hn]

/-- First divide in the polynomial identity, then evaluate at a nilpotent
element of an arbitrary algebra. -/
private theorem aeval_divided_inverse {A : Type*} [Ring A] [Algebra K A]
    {m : ℕ} {P Q : K[X]} (hd : X ^ m ∣ P * Q.comp (X * P) - 1) (T : A) (ht : T ^ m = 0) :
    aeval T P * aeval (T * aeval T P) Q = 1 := by
  obtain ⟨U, hu⟩ := hd
  have e := congrArg (aeval T) hu
  rw [map_sub, map_mul, aeval_comp, map_mul, aeval_X, map_one, map_mul, map_pow, aeval_X,
    ht, zero_mul, sub_eq_zero] at e
  exact e

private def transform {A : Type*} [Ring A] [Algebra K A] (x : A) (t u : K) (P : K[X]) (D : A) : A :=
  u • (D * aeval (t • (x * D)) P)

/-- Only the composite `x * D` occurs inside the polynomial. The leading
`D` stays on the left, and does not have to commute with `x`. -/
private theorem transform_inverse {A : Type*} [Ring A] [Algebra K A]
    {m : ℕ} {P Q : K[X]} (hd : X ^ m ∣ P * Q.comp (X * P) - 1)
    (t u w : K) (ht : t ^ m = 0) (hu : w * u = 1) (x D : A) :
    transform x (t * w) w Q (transform x t u P D) = D := by
  have hn : (t • (x * D)) ^ m = 0 := by rw [smul_pow, ht, zero_smul]
  have h := aeval_divided_inverse hd _ hn
  have e : (t * w) • (x * transform x t u P D) =
      (t • (x * D)) * aeval (t • (x * D)) P := by
    rw [transform, Algebra.mul_smul_comm, smul_smul, mul_assoc t, hu, mul_one,
      Algebra.smul_mul_assoc, mul_assoc]
  rw [transform, e, transform, Algebra.smul_mul_assoc, smul_smul, hu, one_smul,
    mul_assoc D, h, mul_one]

end DividedPolynomials

section ScalarRestriction

variable {M : Type*} [AddCommGroup M]

private theorem transform_apply {K : Type*} [CommRing K] [Module K M]
    (x : Module.End K M) (t u : K) (m : ℕ) (c : ℕ → K) (D : Module.End K M) (v : M) :
    transform x t u (truncPoly m c) D v =
      u • ∑ j ∈ Finset.range m, (t ^ j * c j) • D ((fun y => x (D y))^[j] v) := by
  simp only [transform, truncPoly, map_sum, map_mul, map_pow, aeval_C, aeval_X, smul_pow,
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sum_apply, Module.algebraMap_end_apply,
    map_smul, pow_apply_eq_iterate, mul_smul]
  rfl

variable {B : Type*} [CommRing B] [Module B M]

/-- A connection operator need only be linear over the subring of scalars
whose action it preserves. -/
private def operatorScalars (B : Type*) [CommRing B] [Module B M] (D : M →+ M) : Subring B where
  carrier := {a | ∀ v, D (a • v) = a • D v}
  zero_mem' v := by rw [zero_smul, map_zero, zero_smul]
  one_mem' v := by rw [one_smul, one_smul]
  add_mem' {a b} ha hb v := by rw [add_smul, map_add, ha, hb, add_smul]
  neg_mem' {a} ha v := by rw [neg_smul, map_neg, ha, neg_smul]
  mul_mem' {a b} ha hb v := by rw [mul_smul, ha, hb, mul_smul]

private theorem operatorScalars_inv (D : M →+ M) {a b : B}
    (ha : a ∈ operatorScalars B D) (hab : a * b = 1) : b ∈ operatorScalars B D := by
  intro v
  have e (y : M) : D (a • y) = a • D y := ha y
  calc
    D (b • v) = b • (a • D (b • v)) := by rw [← mul_smul, mul_comm b, hab, one_smul]
    _ = b • D v := by rw [← e, ← mul_smul, hab, one_smul]

private def coordinateEnd (M : Type*) [AddCommGroup M] [Module B M] (S : Subring B) (x : B) :
    Module.End S M where
  toFun v := x • v
  map_add' _ _ := smul_add _ _ _
  map_smul' a v := smul_comm x (a : B) v

private def restrictedEnd (B : Type*) [CommRing B] [Module B M] (D : M →+ M) :
    Module.End (operatorScalars B D) M where
  toFun := D
  map_add' := D.map_add
  map_smul' a v := a.property v

/-- Any integer denominator actually used in the two finite sums has
its inverse in the same subring. -/
private theorem operatorScalars_lift (D : M →+ M) (m : ℕ) (inv : ℕ → B)
    (hi : ∀ k : ℕ, 0 < k → k ∣ (m + 1).factorial → (k : B) * inv k = 1) :
    ∃ i : ℕ → operatorScalars B D, ∀ k : ℕ, 0 < k → k ∣ (m + 1).factorial →
      (i k : B) = inv k ∧ (k : operatorScalars B D) * i k = 1 := by
  let S := operatorScalars B D
  let i (k : ℕ) : S :=
    if hk : 0 < k ∧ k ∣ (m + 1).factorial then
      ⟨inv k, operatorScalars_inv D (natCast_mem S k) (hi k hk.1 hk.2)⟩
    else 0
  refine ⟨i, fun k hk hd => ?_⟩
  have e : (i k : B) = inv k := by simp only [i, hk, hd, and_self, dite_true]
  refine ⟨e, Subtype.ext ?_⟩
  rw [Subring.coe_mul, Subring.coe_natCast, e, Subring.coe_one, hi _ hk hd]

/-- Evaluate over the subring and then forget linearity. -/
private theorem transform_eq (S : Subring B) (x : B) (t u : S) (m : ℕ) (c : ℕ → S)
    (F : (M →+ M) → M →+ M)
    (hF : ∀ (D : M →+ M) (v : M), F D v =
      (u : B) • ∑ j ∈ Finset.range m, ((t : B) ^ j * (c j : B)) •
        D ((fun y => x • D y)^[j] v))
    (D : Module.End S M) :
    F D.toAddMonoidHom =
      (transform (coordinateEnd M S x) t u (truncPoly m c) D).toAddMonoidHom := by
  refine AddMonoidHom.ext fun v => ?_
  rw [hF]
  exact (transform_apply (coordinateEnd M S x) t u m c D v).symm

/-- Paper: Complete Lemma I.3.4.1.1, p. 91. Formulas (I.3.4.1.3) and (I.3.4.1.4) are inverse
substitutions on any additive operator commuting with the
nilpotent parameter. Here `u` is the truncated scalar `λ/h` and `w` its inverse. -/
public theorem divided_log_exp_inverse (m : ℕ) (inv : ℕ → B)
    (hi : ∀ k : ℕ, 0 < k → k ∣ (m + 1).factorial → (k : B) * inv k = 1)
    (h x u w : B) (hh : h ^ m = 0)
    (hu : u = ∑ j ∈ Finset.range m, (-1 : B) ^ j * h ^ j * inv (j + 1)) (hw : u * w = 1)
    (L E : (M →+ M) → M →+ M)
    (hL : ∀ (D : M →+ M) (v : M), L D v =
      w • ∑ j ∈ Finset.range m, ((-1 : B) ^ j * h ^ j * inv (j + 1)) •
        D ((fun y => x • D y)^[j] v))
    (hE : ∀ (D : M →+ M) (v : M), E D v =
      u • ∑ j ∈ Finset.range m, ((h * u) ^ j * inv (j + 1).factorial) •
        D ((fun y => x • D y)^[j] v))
    (D : M →+ M) (hD : ∀ v, D (h • v) = h • D v) : E (L D) = D ∧ L (E D) = D := by
  let S := operatorScalars B D
  obtain ⟨i, hi'⟩ := operatorScalars_lift D m inv hi
  have hl (j : ℕ) (hj : j < m) := hi' (j + 1) (Nat.succ_pos _)
    (Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ hj.le))
  have he (j : ℕ) (hj : j < m) := hi' (j + 1).factorial (Nat.factorial_pos _)
    (Nat.factorial_dvd_factorial (Nat.succ_le_succ hj.le))
  have hum : u ∈ S := by
    rw [hu]
    refine S.sum_mem fun j hj => S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
      (S.pow_mem hD _)) ?_
    rw [← (hl j (Finset.mem_range.mp hj)).1]
    exact (i _).property
  let H : S := ⟨h, hD⟩
  let U : S := ⟨u, hum⟩
  let W : S := ⟨w, operatorScalars_inv D hum hw⟩
  have hnil : H ^ m = 0 := Subtype.ext hh
  have hunit : U * W = 1 := Subtype.ext hw
  have eL := transform_eq S x H W m (fun j => (-1 : S) ^ j * i (j + 1)) L (by
    intro A v
    rw [hL]
    refine congrArg (w • ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_neg, Subring.coe_one,
      (hl j (Finset.mem_range.mp hj)).1, ← mul_assoc, mul_comm (H.val ^ j)])
  have eE := transform_eq S x (H * U) U m (fun j => i (j + 1).factorial) E (by
    intro A v
    rw [hE]
    refine congrArg (u • ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [(he j (Finset.mem_range.mp hj)).1]
    rfl)
  have hd (j : ℕ) (hj : j < m) := (hl j hj).2
  have p := truncLog_equation m i hd
  have q := truncExp_equation m i (fun j hj => (he j hj).2)
  let T := restrictedEnd B D
  change E (L T.toAddMonoidHom) = T.toAddMonoidHom ∧ L (E T.toAddMonoidHom) = T.toAddMonoidHom
  constructor
  · rw [eL, eE, transform_inverse (polyEquation_unique i hd (polyEquation_comp p q)) H W U
      hnil hunit]
  · have hn : (H * U) ^ m = 0 := by rw [mul_pow, hnil, zero_mul]
    have e := transform_inverse (polyEquation_unique i hd (polyEquation_comp q p)) (H * U) U W
      hn ((mul_comm W U).trans hunit) (coordinateEnd M S x) T
    rw [mul_assoc H U W, hunit, mul_one] at e
    rw [eE, eL, e]

end ScalarRestriction

end Masullo.ADII.Scholze
