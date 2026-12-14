module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.RingTheory.Regular.RegularSequence
import Masullo.Foundations.Algebra.RegularSeq_Imports

public section

namespace Masullo

variable {R : Type*} [CommRing R]

/-- Paper: ADII, Lemma 2.1.3 and Proposition 2.1.4, p. 4.
If multiplication by `a` is injective and `f` is regular modulo `a`, a relation
`a * b = c * f` comes from a common coefficient after cancelling `a`. -/
theorem exists_factor_of_mul_eq_mul {a f b c : R}
    (ha : Function.Injective (a * ·))
    (hf : Function.Injective (Ideal.Quotient.mk (Ideal.span {a}) f * ·))
    (h : a * b = c * f) : ∃ c', c = a * c' ∧ b = c' * f := by
  let q := Ideal.Quotient.mk (Ideal.span {a})
  have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  have hqc : q c = 0 := hf (calc
    q f * q c = q (c * f) := by rw [map_mul, mul_comm]
    _ = 0 := by rw [← h, map_mul, hqa, zero_mul]
    _ = q f * 0 := (mul_zero _).symm)
  obtain ⟨c', hc'⟩ := (Ideal.Quotient.eq_zero_iff_dvd a c).mp hqc
  exact ⟨c', hc', ha (by simpa only [hc', mul_assoc] using h)⟩

/-- Paper: ADII, Lemma 2.1.3 and Proposition 2.1.4, p. 4.
Multiplication by `a` remains injective after imposing the equation `f = 0`
when `a` is regular and `f` is regular modulo `a`. -/
theorem mul_injective_quotient_span_singleton {a f : R}
    (ha : Function.Injective (a * ·))
    (hf : Function.Injective (Ideal.Quotient.mk (Ideal.span {a}) f * ·)) :
    Function.Injective (Ideal.Quotient.mk (Ideal.span {f}) a * ·) := by
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.span {f}) a).mpr
  intro b hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨c', _, hb'⟩ := exists_factor_of_mul_eq_mul ha hf hc.symm
  exact Ideal.mem_span_singleton'.mpr ⟨c', hb'.symm⟩

/-- Paper: ADII, Lemma 2.1.3 and Proposition 2.1.4, p. 4.
Imposing a finite list preserves injectivity of multiplication by `a` if the list
is successively regular on the quotient by `a`. The list may be empty. -/
theorem mul_injective_quotient_ofList {a : R} (fs : List R)
    (ha : Function.Injective (a * ·))
    (hfs : RingTheory.Sequence.IsWeaklyRegular (R ⧸ Ideal.span {a})
      (fs.map (Ideal.Quotient.mk (Ideal.span {a})))) :
    Function.Injective (Ideal.Quotient.mk (Ideal.ofList fs) a * ·) := by
  -- Reduce the exact sequence 0 → R → R → R/(a) along the list.
  let m := LinearMap.lsmul R R a
  let I := Ideal.span {a}
  have hex : Function.Exact m I.mkQ := fun x ↦
    (Submodule.Quotient.mk_eq_zero I).trans <|
      Ideal.mem_span_singleton.trans (exists_congr fun _ ↦ eq_comm)
  have hreg : RingTheory.Sequence.IsWeaklyRegular (R ⧸ I) fs :=
    (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R ⧸ I) (R ⧸ I) fs).mp hfs
  have h := RingTheory.Sequence.map_first_exact_on_four_term_right_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective R m).mpr ha) hex I.mkQ_surjective hreg
  rw [Submodule.mapQ_zero, LinearMap.exact_zero_iff_injective] at h
  have hreg' : IsSMulRegular (R ⧸ (Ideal.ofList fs • ⊤ : Ideal R)) a := h
  rwa [Ideal.smul_eq_mul, Ideal.mul_top] at hreg'

section Elimination

open Polynomial

private theorem unit_linear_factorization (u : Rˣ) (c : R) :
    C (u : R) * X - C c = C (u : R) * (X - C ((↑u⁻¹ : R) * c)) := by
  rw [mul_sub, ← map_mul, Units.mul_inv_cancel_left]

/-- Paper: ADII, Proposition 2.1.4, p. 4. A linear relation with unit leading
coefficient is regular in the polynomial ring over the preceding variables. -/
theorem mul_injective_unit_linear (u : Rˣ) (c : R) :
    Function.Injective ((C (u : R) * X - C c) * ·) := by
  rw [unit_linear_factorization]
  exact (u.isUnit.map C).isRegular.left.mul (monic_X_sub_C _).isRegular.left

/-- Paper: ADII, Lemma 2.1.3 and Proposition 2.1.4, p. 4.
Eliminating one variable from `u * X = c` over the ring of earlier variables gives
an algebra equivalence with that ring. -/
noncomputable def quotientUnitLinearEquiv (u : Rˣ) (c : R) :
    (R[X] ⧸ Ideal.span {C (u : R) * X - C c}) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (by
    rw [unit_linear_factorization, Ideal.span_singleton_mul_left_unit (u.isUnit.map C)])).trans
    (quotientSpanXSubCAlgEquiv ((↑u⁻¹ : R) * c))

/-- Paper: ADII, Lemma 2.1.3, p. 4. Elimination substitutes `u⁻¹ * c` for the
new variable in every polynomial representative. -/
theorem quotientUnitLinearEquiv_mk (u : Rˣ) (c : R) (g : R[X]) :
    quotientUnitLinearEquiv u c (Ideal.Quotient.mk _ g) = g.eval ((↑u⁻¹ : R) * c) := by
  rfl

/-- For the relation `-X = 1` over the integers the variable evaluates to `-1`. -/
example : quotientUnitLinearEquiv (-1 : ℤˣ) 1 (Ideal.Quotient.mk _ X) = -1 := by
  rw [quotientUnitLinearEquiv_mk, eval_X]
  decide

end Elimination

/-- Paper: ADII, Lemma 3.2.1, p. 6. At a prime `p`, the valuation of `(p*k)!`
is `k` plus the valuation of `k!`, by the factorial calculation of Lemma 2.1.3. -/
theorem padicValNat_factorial_prime_mul {p : ℕ} (hp : p.Prime) (k : ℕ) :
    padicValNat p (p * k).factorial = k + padicValNat p k.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def, multiplicity_factorial_mul, Nat.add_comm k]

/-- Paper: ADII, Lemma 3.2.1, p. 6. The prime part of the denominator of a
divided monomial of order `d = |α| + j + (p - 1) * k` divides `(d + k)!`. -/
theorem denominatorPrimePart_dvd_factorial {ι : Type*} (s : Finset ι) (α : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (j k : ℕ) :
    p ^ padicValNat p ((∏ i ∈ s, (α i).factorial) * j.factorial * p ^ k * k.factorial) ∣
      ((∑ i ∈ s, α i) + j + (p - 1) * k + k).factorial := by
  let : Fact p.Prime := ⟨hp⟩
  let A := (∏ i ∈ s, (α i).factorial) * j.factorial
  have hA : A ≠ 0 := Nat.mul_ne_zero (Nat.prod_factorial_pos s α).ne' j.factorial_ne_zero
  have hdiv : A ∣ ((∑ i ∈ s, α i) + j).factorial :=
    (mul_dvd_mul_right (Nat.prod_factorial_dvd_factorial_sum s α) j.factorial).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have hpk : (p - 1) * k + k = p * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_one_add_one hp.ne_zero]
  rw [Nat.add_assoc _ ((p - 1) * k), hpk]
  change p ^ padicValNat p (A * p ^ k * k.factorial) ∣ _
  rw [Nat.mul_assoc, Nat.padicValNat_def,
    Nat.multiplicity_mul hA (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) k.factorial_ne_zero),
    multiplicity_base_pow_mul hp.one_lt k.factorial_ne_zero, ← multiplicity_factorial_mul,
    ← Nat.multiplicity_mul hA (p * k).factorial_ne_zero]
  exact (pow_multiplicity_dvd _ _).trans
    ((mul_dvd_mul_right hdiv _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

/-- Paper: ADII, Lemma 3.2.1, p. 6. For a monomial of order `d < r`, the sharper
factorial bound `(d + k)!` divides the uniform denominator `(2*r - 2)!`. -/
theorem factorial_order_add_dvd_uniform {p d k r : ℕ} (hp : p.Prime)
    (hk : (p - 1) * k ≤ d) (hr : d < r) :
    (d + k).factorial ∣ (2 * r - 2).factorial := by
  have h : 1 ≤ p - 1 := Nat.le_sub_one_of_lt hp.one_lt
  have hkd := (Nat.le_mul_of_pos_left k h).trans hk
  exact Nat.factorial_dvd_factorial (by omega)

/-- Paper: ADII, Lemma 3.2.1, p. 6. For each monomial surviving truncation at
order `r`, the prime part of its denominator divides `(2*r - 2)!`. -/
theorem denominatorPrimePart_dvd_uniform {ι : Type*} (s : Finset ι) (α : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (j k r : ℕ) (hr : (∑ i ∈ s, α i) + j + (p - 1) * k < r) :
    p ^ padicValNat p ((∏ i ∈ s, (α i).factorial) * j.factorial * p ^ k * k.factorial) ∣
      (2 * r - 2).factorial :=
  (denominatorPrimePart_dvd_factorial s α hp j k).trans
    (factorial_order_add_dvd_uniform hp (Nat.le_add_left _ _) hr)

end Masullo
