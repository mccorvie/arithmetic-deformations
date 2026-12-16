module

public import Masullo.PartIII.Chapter4.LubinTateSite
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
import Masullo.PartIII.Chapter4.RamifiedDividedPowers_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.3.1 (PDF pp. 315–316; TeX lines 28515–28564)
together with the algebraic envelopes of §§III.4.2.3.2 & III.4.2.3.4 (PDF pp. 316–319;
TeX lines 28581–28640, 28721–28734, 28783–28792).

Ramified (`A`-divided) power structures over `B = 𝓞 H`:
* Integrality of the three structure coefficients `(III.4.2.3.2)` (`3lt:ident`):
  `c_{n+m}/(c_n c_m)`, `binom(n+m, n) c_n c_m / c_{n+m}`, `c_{nm}/(c_n c_m^n)`.
* The free `A`-divided polynomial algebra `Γ_A(Z) = ⨁_ν B Z^{⟨ν⟩} ⊂ H[Z]` `(III.4.2.3.1)`
  (`3lt:gamma`), its canonical `A`-divided power structure, and its universal property.
* `A`-divided power ideals (`RamifiedDividedPowers`), morphisms, the divided filtration `I^{⟨r⟩}`
  and factorial filtration `c_r I^{⟨r⟩}`, stability, nilness, and unique flat base change.
* Universal bounded `A`-divided envelopes (abstract, compatible over a base `(B_0, J_0, γ_0)`,
  and the smooth fraction description `D_0 / (c_r N_r)` of `(III.4.2.3.4)` (`3lt:univ`)).

All standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
`Algebra.Smooth (𝓞 H) R`, `Module.Flat T T'`, etc.) are passed explicitly rather than via
proposition-typed `variable` binders. Continued in `Masullo.PartIII.Chapter4.RamifiedCrystallineSite`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped TensorProduct

/-! ### §III.4.2.3.1: Integral structure coefficients and `Γ_A(Z)` -/

section StructureCoefficients

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.2.3.1, p. 315. The zeroth scalar factorial is `c_0 = 1`. -/
theorem scalarFactorial_zero : scalarFactorial M 0 = 1 := by
  rw [scalarFactorial, factorialSeries]
  simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ (0 : ℕ)),
    Finset.prod_empty, finprod_one, map_one]

/-- Paper: Complete III.4.2.3.1, p. 315. The first scalar factorial is `c_1 = 1`. -/
theorem scalarFactorial_one : scalarFactorial M 1 = 1 := by
  have h : (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 1, M.divisionFactor v j ^ (1 / v.asIdeal.absNorm ^ j)) =
      fun _ ↦ 1 := by
    funext v
    simp only [Finset.Icc_self, Finset.prod_singleton, pow_one,
      Nat.div_eq_of_lt (HeightOneSpectrum.one_lt_absNorm v), pow_zero]
  rw [scalarFactorial, factorialSeries, h, finprod_one, map_one]

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.4), p. 310; III.4.2.3.1, p. 315. Every scalar
factorial `c_n` in `B = 𝓞 H` is nonzero. -/
theorem scalarFactorial_ne_zero (n : ℕ) : scalarFactorial M n ≠ 0 := by
  obtain ⟨w, _⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
    (RingOfIntegers.not_isField H) (⊥ : Ideal (𝓞 H))).mp bot_ne_top
  have hw : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have hval := (scalarFactorial_valuation M hw n).2
  intro h
  rw [h, map_zero, map_zero] at hval
  exact WithZero.exp_ne_zero hval.symm

section CoefficientHelpers

private theorem qFactorialVal_sum_to {Q n b : ℕ} (hQ : 1 < Q) (hn : n ≤ b) :
    qFactorialVal Q n = ∑ j ∈ Finset.Icc 1 b, n / Q ^ j := by
  rw [qFactorialVal]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun j hj hjn ↦ ?_
  have hnj : n < j := by simp only [Finset.mem_Icc] at hj hjn; omega
  exact Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self hQ))

private theorem qFactorialVal_add_le {Q : ℕ} (hQ : 1 < Q) (n m : ℕ) :
    qFactorialVal Q n + qFactorialVal Q m ≤ qFactorialVal Q (n + m) := by
  rw [qFactorialVal_sum_to hQ (Nat.le_add_right n m),
    qFactorialVal_sum_to hQ (Nat.le_add_left m n), qFactorialVal, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.div_add_div_le_add_div

private theorem existsUnique_mul_eq_of_valuations {a b : 𝓞 H} (ha : a ≠ 0)
    (h : ∀ w : HeightOneSpectrum (𝓞 H),
      w.valuation H (algebraMap (𝓞 H) H b) ≤ w.valuation H (algebraMap (𝓞 H) H a)) :
    ∃! x : 𝓞 H, x * a = b := by
  have hinj := IsFractionRing.injective (𝓞 H) H
  have ha' : algebraMap (𝓞 H) H a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one H
    (algebraMap (𝓞 H) H b / algebraMap (𝓞 H) H a) (fun w ↦ by
      rw [Valuation.map_div, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).2 ha'))]
      exact h w)
  have hxa : x * a = b := hinj (by rw [map_mul, hx, div_mul_cancel₀ _ ha'])
  exact ⟨x, hxa, fun y hy ↦ mul_right_cancel₀ ha (hy.trans hxa.symm)⟩

end CoefficientHelpers

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. Integrality of `c_{n+m} / (c_n c_m)` in `B`. -/
theorem exists_ramifiedMulCoeff (n m : ℕ) :
    ∃! a : 𝓞 H, a * (scalarFactorial M n * scalarFactorial M m) = scalarFactorial M (n + m) := by
  apply existsUnique_mul_eq_of_valuations
    (mul_ne_zero (scalarFactorial_ne_zero M n) (scalarFactorial_ne_zero M m))
  intro w
  let v := w.under (𝓞 F)
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  rw [map_mul, map_mul, (scalarFactorial_valuation M hw _).2,
    (scalarFactorial_valuation M hw _).2, (scalarFactorial_valuation M hw _).2,
    ← WithZero.exp_add, WithZero.exp_le_exp]
  have h := qFactorialVal_add_le (HeightOneSpectrum.one_lt_absNorm v) n m
  omega

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. The integral multiplication coefficient
`c_{n+m} / (c_n c_m) ∈ B`. -/
def ramifiedMulCoeff (n m : ℕ) : 𝓞 H := (exists_ramifiedMulCoeff M n m).exists.choose

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. Characterizing equation for
`ramifiedMulCoeff`. -/
theorem ramifiedMulCoeff_spec (n m : ℕ) :
    ramifiedMulCoeff M n m * (scalarFactorial M n * scalarFactorial M m) =
      scalarFactorial M (n + m) :=
  (exists_ramifiedMulCoeff M n m).exists.choose_spec

section AdditionCoefficientHelpers

private theorem qFactorialVal_add_carry {q b n m : ℕ} (hq : 1 < q) (hb : n + m ≤ b) :
    qFactorialVal q (n + m) = qFactorialVal q n + qFactorialVal q m +
      ∑ j ∈ Finset.Icc 1 b, if q ^ j ≤ n % q ^ j + m % q ^ j then 1 else 0 := by
  rw [qFactorialVal_sum_to hq hb, qFactorialVal_sum_to hq ((Nat.le_add_right n m).trans hb),
    qFactorialVal_sum_to hq ((Nat.le_add_left m n).trans hb), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Nat.add_div (pow_pos (by omega) j)

private theorem qFactorialVal_carry_le {p f e : ℕ} (hp : 1 < p) (hf : 0 < f) (he : 0 < e)
    (n m : ℕ) :
    (qFactorialVal (p ^ f) (n + m) : ℤ) -
        (qFactorialVal (p ^ f) n + qFactorialVal (p ^ f) m : ℕ) ≤
      e * ((qFactorialVal p (n + m) : ℤ) - (qFactorialVal p n + qFactorialVal p m : ℕ)) := by
  let carry (q j : ℕ) : ℕ := if q ^ j ≤ n % q ^ j + m % q ^ j then 1 else 0
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp
  have hb : n + m ≤ f * (n + m) := Nat.le_mul_of_pos_left _ hf
  have hsub : (∑ j ∈ Finset.Icc 1 (n + m), carry (p ^ f) j) ≤
      ∑ j ∈ Finset.Icc 1 (f * (n + m)), carry p j := by
    apply Finset.sum_le_sum_of_injOn (fun j ↦ f * j)
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hf h
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hf hi₁, Nat.mul_le_mul_left f hi₂⟩
    · intro j _
      simp only [carry, pow_mul, le_refl]
    · exact fun _ _ _ ↦ Nat.zero_le _
  rw [qFactorialVal_add_carry hq le_rfl, qFactorialVal_add_carry hp hb]
  simp only [Nat.cast_add, add_sub_cancel_left]
  exact_mod_cast hsub.trans (Nat.le_mul_of_pos_left _ he)

end AdditionCoefficientHelpers

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. Integrality of
`binom(n+m, n) * c_n c_m / c_{n+m}` in `B`. -/
theorem exists_ramifiedAddCoeff (n m : ℕ) :
    ∃! a : 𝓞 H, a * scalarFactorial M (n + m) =
      ((n + m).choose n : 𝓞 H) * scalarFactorial M n * scalarFactorial M m := by
  apply existsUnique_mul_eq_of_valuations (scalarFactorial_ne_zero M (n + m))
  intro w
  let v := w.under (𝓞 F)
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let V := w.valuation H
  let f := algebraMap (𝓞 H) H
  have hfact : (((n + m).choose n : ℕ) : 𝓞 H) * (n.factorial * m.factorial : 𝓞 H) =
      ((n + m).factorial : 𝓞 H) := by
    simpa only [Nat.cast_mul, mul_assoc, Nat.add_sub_cancel_left] using
      congrArg (fun k : ℕ ↦ (k : 𝓞 H))
        (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m))
  have hval : V (f ((n + m).choose n : 𝓞 H)) *
      (V (f (n.factorial : 𝓞 H)) * V (f (m.factorial : 𝓞 H))) =
      V (f ((n + m).factorial : 𝓞 H)) := by
    simpa only [map_mul] using congrArg (fun x ↦ V (f x)) hfact
  have hpos (k : ℕ) : 0 < V (f (k.factorial : 𝓞 H)) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).2
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H)).2
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))))
  apply le_of_mul_le_mul_right _ (mul_pos (hpos n) (hpos m))
  suffices hh : V (f ((n + m).factorial : 𝓞 H)) *
      (V (f (scalarFactorial M n)) * V (f (scalarFactorial M m))) ≤
      V (f (scalarFactorial M (n + m))) *
        (V (f (n.factorial : 𝓞 H)) * V (f (m.factorial : 𝓞 H))) by
    rw [map_mul f, map_mul f, map_mul V, map_mul V]
    calc
      _ = (V (f ((n + m).choose n : 𝓞 H)) *
          (V (f (n.factorial : 𝓞 H)) * V (f (m.factorial : 𝓞 H)))) *
          (V (f (scalarFactorial M n)) * V (f (scalarFactorial M m))) := by ac_rfl
      _ ≤ _ := hval.symm ▸ hh
  dsimp only [V, f]
  simp only [(scalarFactorial_valuation M hw _).2, natFactorial_valuation g hw,
    ← WithZero.exp_add, WithZero.exp_le_exp, Nat.cast_mul]
  let : v.asIdeal.IsPrime := v.isPrime
  have hc := qFactorialVal_carry_le (residueChar_prime v).one_lt
    (v.asIdeal.inertiaDeg_pos ℤ) (v.asIdeal.ramificationIdx_pos ℤ) n m
  rw [← absNorm_eq_residueChar_pow_inertiaDeg v] at hc
  push_cast at hc
  linarith only [hc]

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. The integral addition coefficient
`binom(n+m, n) * c_n c_m / c_{n+m} ∈ B`. -/
def ramifiedAddCoeff (n m : ℕ) : 𝓞 H := (exists_ramifiedAddCoeff M n m).exists.choose

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. Characterizing equation for
`ramifiedAddCoeff`. -/
theorem ramifiedAddCoeff_spec (n m : ℕ) :
    ramifiedAddCoeff M n m * scalarFactorial M (n + m) =
      ((n + m).choose n : 𝓞 H) * scalarFactorial M n * scalarFactorial M m :=
  (exists_ramifiedAddCoeff M n m).exists.choose_spec

section CompositionCoefficientHelpers

private theorem qFactorialVal_mul_base {Q : ℕ} (hQ : 1 < Q) (a : ℕ) :
    qFactorialVal Q (Q * a) = a + qFactorialVal Q a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [mul_zero, zero_add]
  have hlt : a < Q * a := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hQ (Nat.pos_of_ne_zero ha)
  have hb : a ≤ Q * a - 1 := by omega
  have hback (f : ℕ → ℕ) (b : ℕ) :
      (∑ j ∈ Finset.range b, f (j + 1)) = ∑ j ∈ Finset.Icc 1 b, f j := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' f 0 b (c := 1), zero_add]
    exact congrArg (fun s : Finset ℕ ↦ ∑ j ∈ s, f j) (Finset.Ico_succ_right_eq_Icc 1 b)
  have hsplit : Q * a - 1 + 1 = Q * a := by omega
  rw [qFactorialVal, qFactorialVal_sum_to hQ hb, ← hback (fun j ↦ Q * a / Q ^ j),
    ← hback (fun j ↦ a / Q ^ j)]
  simp only [pow_succ', Nat.mul_div_mul_left _ _ (by omega : 0 < Q)]
  simpa only [hsplit, pow_succ', pow_zero, Nat.div_one, add_comm] using
    Finset.sum_range_succ' (fun j ↦ a / Q ^ j) (Q * a - 1)

private theorem qFactorialVal_comp_le {Q : ℕ} (hQ : 1 < Q) (n m : ℕ) (hm : 0 < m) :
    qFactorialVal Q n + n * qFactorialVal Q m ≤ qFactorialVal Q (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [zero_mul, add_zero, le_refl]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hd : Q ∣ m
    · obtain ⟨a, rfl⟩ := hd
      have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp only [mul_zero] at hm; omega)
      have hm' : a < Q * a := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hQ ha
      have h := ih a hm' ha
      rw [qFactorialVal_mul_base hQ, mul_left_comm n Q, qFactorialVal_mul_base hQ, mul_add]
      omega
    · have hnm : n ≤ n * m := Nat.le_mul_of_pos_right _ hm
      have hmn : m ≤ n * m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
      rw [qFactorialVal_sum_to hQ hnm, qFactorialVal_sum_to hQ hmn,
        qFactorialVal, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      let d := Q ^ j
      have hdpos : 0 < d := pow_pos (by omega) _
      -- A positive remainder supplies the extra term `n / Q ^ j` after multiplying by `n`.
      have hrem : 0 < m % d := Nat.pos_of_ne_zero fun h ↦
        hd ((dvd_pow_self Q (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)).trans
          (Nat.dvd_of_mod_eq_zero h))
      have hsplit : n * m = d * (n * (m / d)) + n * (m % d) := by
        conv_lhs => rw [← Nat.mod_add_div m d]
        ring
      change n / d + n * (m / d) ≤ n * m / d
      rw [hsplit, Nat.mul_add_div hdpos, add_comm (n / d)]
      exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.le_mul_of_pos_right _ hrem)) _

end CompositionCoefficientHelpers

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. Integrality of `c_{nm} / (c_n c_m^n)` in `B`
for `m ≥ 1`. -/
theorem exists_ramifiedCompCoeff (n m : ℕ) (hm : 1 ≤ m) :
    ∃! a : 𝓞 H, a * (scalarFactorial M n * scalarFactorial M m ^ n) =
      scalarFactorial M (n * m) := by
  apply existsUnique_mul_eq_of_valuations
    (mul_ne_zero (scalarFactorial_ne_zero M n) (pow_ne_zero _ (scalarFactorial_ne_zero M m)))
  intro w
  let v := w.under (𝓞 F)
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  simp only [map_mul, map_pow, (scalarFactorial_valuation M hw _).2,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_exp, nsmul_eq_mul, mul_neg,
    ← neg_add, neg_le_neg_iff, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_le]
  exact qFactorialVal_comp_le (HeightOneSpectrum.one_lt_absNorm v) n m hm

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. The integral composition coefficient
`c_{nm} / (c_n c_m^n) ∈ B` for `m ≥ 1`. -/
def ramifiedCompCoeff (n m : ℕ) (hm : 1 ≤ m) : 𝓞 H :=
  (exists_ramifiedCompCoeff M n m hm).exists.choose

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.2), p. 315. Characterizing equation for
`ramifiedCompCoeff`. -/
theorem ramifiedCompCoeff_spec (n m : ℕ) (hm : 1 ≤ m) :
    ramifiedCompCoeff M n m hm * (scalarFactorial M n * scalarFactorial M m ^ n) =
      scalarFactorial M (n * m) :=
  (exists_ramifiedCompCoeff M n m hm).exists.choose_spec

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.1), p. 315. Divided monomial
`Z^{⟨ν⟩} = ∏_i Z_i^{ν_i} / c_{ν_i}` in `H[Z]`. -/
@[expose] def ramifiedDividedMonomial {ι : Type*} (ν : ι →₀ ℕ) : MvPolynomial ι H :=
  MvPolynomial.monomial ν (∏ i ∈ ν.support, (algebraMap (𝓞 H) H (scalarFactorial M (ν i)))⁻¹)

section FreeAlgHelpers

private theorem scalarFactorial_map_ne_zero (n : ℕ) :
    algebraMap (𝓞 H) H (scalarFactorial M n) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H)).2 (scalarFactorial_ne_zero M n)

private theorem ramifiedDividedMonomial_on {ι : Type*} (ν : ι →₀ ℕ) {s : Finset ι}
    (hs : ν.support ⊆ s) :
    ramifiedDividedMonomial M ν =
      MvPolynomial.monomial ν (∏ i ∈ s, (algebraMap (𝓞 H) H (scalarFactorial M (ν i)))⁻¹) := by
  rw [ramifiedDividedMonomial]
  congr 1
  refine Finset.prod_subset hs fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, scalarFactorial_zero M, map_one, inv_one]

private theorem ramifiedDividedMonomial_mul {ι : Type*} (ν μ : ι →₀ ℕ)
    [DecidableEq ι] :
    ramifiedDividedMonomial M ν * ramifiedDividedMonomial M μ =
      (∏ i ∈ ν.support ∪ μ.support, ramifiedMulCoeff M (ν i) (μ i)) •
        ramifiedDividedMonomial M (ν + μ) := by
  rw [ramifiedDividedMonomial_on M ν (s := ν.support ∪ μ.support) Finset.subset_union_left,
    ramifiedDividedMonomial_on M μ (s := ν.support ∪ μ.support) Finset.subset_union_right,
    ramifiedDividedMonomial_on M (ν + μ) Finsupp.support_add, MvPolynomial.monomial_mul_monomial,
    Algebra.smul_def (R := 𝓞 H), IsScalarTower.algebraMap_apply (𝓞 H) H (MvPolynomial ι H),
    MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, map_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.add_apply]
  have h := congrArg (algebraMap (𝓞 H) H) (ramifiedMulCoeff_spec M (ν i) (μ i))
  simp only [map_mul] at h
  rw [← mul_inv, ← one_div, ← div_eq_mul_inv]
  exact (div_eq_div_iff
    (mul_ne_zero (scalarFactorial_map_ne_zero M _) (scalarFactorial_map_ne_zero M _))
    (scalarFactorial_map_ne_zero M _)).2 (by rw [one_mul, h])

private theorem freeRamifiedDPAlg_one_mem {ι : Type*} :
    (1 : MvPolynomial ι H) ∈
      Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι))) := by
  refine Submodule.subset_span ⟨0, ?_⟩
  simp only [ramifiedDividedMonomial, Finsupp.support_zero, Finset.prod_empty,
    MvPolynomial.monomial_zero']
  rfl

private theorem freeRamifiedDPAlg_mul_mem {ι : Type*} {x y : MvPolynomial ι H}
    (hx : x ∈ Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι))))
    (hy : y ∈ Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι)))) :
    x * y ∈ Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι))) := by
  classical
  refine Submodule.span_induction₂ (p := fun x y _ _ ↦ x * y ∈
      Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨ν, rfl⟩ ⟨μ, rfl⟩
    rw [ramifiedDividedMonomial_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν + μ, rfl⟩)
  · intro y _
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro _ _ _ _ _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro b x y _ _ h
    exact (Algebra.smul_mul_assoc b x y).symm ▸ Submodule.smul_mem _ b h
  · intro b x y _ _ h
    exact (Algebra.mul_smul_comm b x y).symm ▸ Submodule.smul_mem _ b h

private theorem freeRamifiedDPAlg_algebraMap_mem {ι : Type*} (b : 𝓞 H) :
    algebraMap (𝓞 H) (MvPolynomial ι H) b ∈
      Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι))) := by
  have h1 : algebraMap (𝓞 H) (MvPolynomial ι H) b = b • (1 : MvPolynomial ι H) := by
    rw [Algebra.smul_def, mul_one]
  rw [h1]
  exact Submodule.smul_mem _ b (freeRamifiedDPAlg_one_mem M)

end FreeAlgHelpers

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.1), p. 315. Free `A`-divided polynomial algebra
`Γ_A(Z) = ⨁_ν B Z^{⟨ν⟩} ⊂ H[Z]`. -/
def freeRamifiedDPAlg (ι : Type*) : Subalgebra (𝓞 H) (MvPolynomial ι H) where
  carrier := (Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι))) :
    Set (MvPolynomial ι H))
  mul_mem' := freeRamifiedDPAlg_mul_mem M
  one_mem' := freeRamifiedDPAlg_one_mem M
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := freeRamifiedDPAlg_algebraMap_mem M

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.1), p. 315. Membership characterization of `Γ_A(Z)`. -/
theorem mem_freeRamifiedDPAlg_iff {ι : Type*} (p : MvPolynomial ι H) :
    p ∈ freeRamifiedDPAlg M ι ↔
      p ∈ Submodule.span (𝓞 H) (Set.range (ramifiedDividedMonomial M (ι := ι))) := by rfl

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.1), p. 315. Each divided monomial `Z^{⟨ν⟩}` lies in
`Γ_A(Z)`. -/
def freeRamifiedDPAlgGen {ι : Type*} (ν : ι →₀ ℕ) : freeRamifiedDPAlg M ι :=
  ⟨ramifiedDividedMonomial M ν, Submodule.subset_span ⟨ν, rfl⟩⟩

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.1), p. 315. Underlying polynomial of
`freeRamifiedDPAlgGen M ν` is `ramifiedDividedMonomial M ν`. -/
theorem freeRamifiedDPAlgGen_val {ι : Type*} (ν : ι →₀ ℕ) :
    (freeRamifiedDPAlgGen M ν).val = ramifiedDividedMonomial M ν := by rfl

/-- Paper: Complete III.4.2.3.1, (III.4.2.3.1), p. 315. The divided monomials `Z^{⟨ν⟩}` form a
free `B`-basis of `Γ_A(Z)`. -/
theorem freeRamifiedDPAlg_linearIndependent (ι : Type*) :
    LinearIndependent (𝓞 H) (freeRamifiedDPAlgGen M (ι := ι)) ∧
      Submodule.span (𝓞 H) (Set.range (freeRamifiedDPAlgGen M (ι := ι))) = ⊤ := by
  let A := freeRamifiedDPAlg M ι
  let v := A.val.toLinearMap
  have hv : Function.Injective v := Subtype.val_injective
  have hcomp : v ∘ freeRamifiedDPAlgGen M = ramifiedDividedMonomial M := by
    funext ν
    exact freeRamifiedDPAlgGen_val M ν
  refine ⟨LinearIndependent.of_comp v ?_, Submodule.map_injective_of_injective hv ?_⟩
  · rw [hcomp]
    let u (ν : ι →₀ ℕ) : Hˣ := Units.mk0
      (∏ i ∈ ν.support, (algebraMap (𝓞 H) H (scalarFactorial M (ν i)))⁻¹)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (scalarFactorial_map_ne_zero M (ν i)))
    have hu : u • (MvPolynomial.basisMonomials ι H : (ι →₀ ℕ) → MvPolynomial ι H) =
        ramifiedDividedMonomial M := by
      funext ν
      simp only [Pi.smul_apply', Units.smul_def, MvPolynomial.coe_basisMonomials,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one, u, Units.val_mk0, ramifiedDividedMonomial]
    have h := (MvPolynomial.basisMonomials ι H).linearIndependent.units_smul u
    rw [hu] at h
    exact h.restrict_scalars (by
      simpa only [Algebra.smul_def, mul_one] using IsFractionRing.injective (𝓞 H) H)
  · rw [Submodule.map_span, ← Set.range_comp, hcomp, Submodule.map_top]
    exact (Submodule.range_subtype A.toSubmodule).symm

/-- Paper: Complete III.4.2.3.1, p. 316. Augmentation ideal of `Γ_A(Z)`, i.e. the kernel of
evaluation at `Z = 0`. -/
@[expose] def freeRamifiedDPAugIdeal (ι : Type*) : Ideal (freeRamifiedDPAlg M ι) :=
  RingHom.ker ((MvPolynomial.eval (fun _ : ι ↦ (0 : H))).comp
    (freeRamifiedDPAlg M ι).val.toRingHom)

end StructureCoefficients

/-! ### `A`-divided power ideals, filtrations, universal properties, and envelopes -/

section RamifiedDividedPowersDef

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.2.3.1, p. 316. An `A`-divided power structure on an ideal `I` of a
`B`-algebra `T` (`γ_0(x) = 1`, `γ_1(x) = x`, `γ_n(x) ∈ I` for `n > 0`, `γ_n(ax) = a^n γ_n(x)`,
and the three polynomial identities of `(III.4.2.3.2)`). -/
structure RamifiedDividedPowers {T : Type*} [CommRing T] [Algebra (𝓞 H) T] (I : Ideal T) where
  /-- The `n`-th `A`-divided power operation `γ_n : T → T`, extended by `0` outside `I`. -/
  dpow : ℕ → T → T
  dpow_null : ∀ {n x}, x ∉ I → dpow n x = 0
  dpow_zero : ∀ {x}, x ∈ I → dpow 0 x = 1
  dpow_one : ∀ {x}, x ∈ I → dpow 1 x = x
  dpow_mem : ∀ {n x}, n ≠ 0 → x ∈ I → dpow n x ∈ I
  dpow_mul : ∀ {n} {a : T} {x}, x ∈ I → dpow n (a * x) = a ^ n * dpow n x
  mul_dpow : ∀ {n m x}, x ∈ I →
    dpow n x * dpow m x = algebraMap (𝓞 H) T (ramifiedMulCoeff M n m) * dpow (n + m) x
  dpow_add : ∀ {r x y}, x ∈ I → y ∈ I →
    dpow r (x + y) = (Finset.antidiagonal r).sum fun k ↦
      algebraMap (𝓞 H) T (ramifiedAddCoeff M k.1 k.2) * (dpow k.1 x * dpow k.2 y)
  dpow_comp : ∀ {n m x} (hm : 1 ≤ m), x ∈ I →
    dpow n (dpow m x) =
      algebraMap (𝓞 H) T (ramifiedCompCoeff M n m hm) * dpow (n * m) x

namespace RamifiedDividedPowers

/-- Paper: Complete III.4.2.3.1–III.4.2.3.2, p. 316. A `B`-algebra homomorphism respecting
`A`-divided power ideals and all operations `γ_n`. -/
@[expose] def IsDPMorphism {M : IntegralModel c} {T T' : Type*} [CommRing T] [Algebra (𝓞 H) T]
    [CommRing T'] [Algebra (𝓞 H) T'] {I : Ideal T} {J : Ideal T'}
    (γ : RamifiedDividedPowers M I) (δ : RamifiedDividedPowers M J)
    (f : T →ₐ[𝓞 H] T') : Prop :=
  I.map f.toRingHom ≤ J ∧ ∀ n : ℕ, ∀ x ∈ I, f (γ.dpow n x) = δ.dpow n (f x)

/-- Paper: Complete III.4.2.3.1, p. 316. The canonical `A`-divided power structure on the zero
ideal `⊥` of any `B`-algebra `T`. -/
def bot (T : Type*) [CommRing T] [Algebra (𝓞 H) T] : RamifiedDividedPowers M (⊥ : Ideal T) where
  dpow n x := open scoped Classical in if x = 0 ∧ n = 0 then 1 else 0
  dpow_null {n x} hx := by
    rw [Ideal.mem_bot] at hx
    simp only [hx, false_and, ↓reduceIte]
  dpow_zero {x} hx := by
    rw [Ideal.mem_bot] at hx
    simp only [hx, and_self, ↓reduceIte]
  dpow_one {x} hx := by
    rw [Ideal.mem_bot] at hx
    simp only [hx, Nat.one_ne_zero, and_false, ↓reduceIte]
  dpow_mem {n x} hn hx := by
    rw [Ideal.mem_bot] at hx ⊢
    simp only [hx, hn, and_false, ↓reduceIte]
  dpow_mul {n a x} hx := by
    rw [Ideal.mem_bot] at hx
    subst hx
    by_cases hn : n = 0
    · subst hn; simp only [mul_zero, pow_zero, and_self, ↓reduceIte, mul_one]
    · simp only [mul_zero, hn, and_false, ↓reduceIte]
  mul_dpow {n m x} hx := by
    rw [Ideal.mem_bot] at hx
    subst hx
    by_cases hn : n = 0 <;> by_cases hm : m = 0
    · subst hn; subst hm
      have h1 : ramifiedMulCoeff M 0 0 = 1 := by
        have hspec := ramifiedMulCoeff_spec M 0 0
        rw [scalarFactorial_zero M, mul_one, mul_one] at hspec
        exact hspec
      simp only [h1, map_one, zero_add, and_self, ↓reduceIte, mul_one]
    · subst hn; simp only [hm, zero_add, and_false, ↓reduceIte, mul_zero]
    · subst hm; simp only [hn, add_zero, and_false, ↓reduceIte, zero_mul, mul_zero]
    · have hnm : n + m ≠ 0 := by omega
      simp only [hn, hm, hnm, and_false, ↓reduceIte, mul_zero]
  dpow_add {r x y} hx hy := by
    rw [Ideal.mem_bot] at hx hy
    subst hx; subst hy
    by_cases hr : r = 0
    · subst hr
      have h1 : ramifiedAddCoeff M 0 0 = 1 := by
        have hspec := ramifiedAddCoeff_spec M 0 0
        rw [scalarFactorial_zero M, Nat.choose_self, Nat.cast_one, mul_one, mul_one, mul_one] at hspec
        exact hspec
      simp only [add_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h1, map_one,
        and_self, ↓reduceIte, mul_one]
    · simp only [add_zero, hr, and_false, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_antidiagonal] at hk
      by_cases h1 : k.1 = 0
      · have h2 : k.2 ≠ 0 := by omega
        simp only [h2, and_false, ↓reduceIte, mul_zero]
      · simp only [h1, and_false, ↓reduceIte, zero_mul, mul_zero]
  dpow_comp {n m x} hm hx := by
    rw [Ideal.mem_bot] at hx
    subst hx
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    by_cases hn : n = 0
    · subst hn
      have h1 : ramifiedCompCoeff M 0 m hm = 1 := by
        have hspec := ramifiedCompCoeff_spec M 0 m hm
        rw [scalarFactorial_zero M, pow_zero, mul_one, zero_mul, scalarFactorial_zero M,
          mul_one] at hspec
        exact hspec
      simp only [hm0, and_false, ↓reduceIte, h1, map_one, zero_mul, and_self, mul_one]
    · have hnm : n * m ≠ 0 := mul_ne_zero hn hm0
      simp only [hm0, hn, hnm, and_false, ↓reduceIte, mul_zero]

/-- Paper: Complete III.4.2.3.1, p. 316. Characterizing evaluation of `RamifiedDividedPowers.bot`. -/
theorem bot_dpow {T : Type*} [CommRing T] [Algebra (𝓞 H) T] (n : ℕ) (x : T) :
    (bot M T).dpow n x = open scoped Classical in if x = 0 ∧ n = 0 then 1 else 0 := by rfl

/-- Paper: Complete III.4.2.3.1, p. 316. In any `A`-divided power ideal, `x^n = c_n γ_n(x)`. -/
theorem pow_eq_scalarFactorial_mul_dpow {M : IntegralModel c} {T : Type*} [CommRing T]
    [Algebra (𝓞 H) T] {I : Ideal T} (γ : RamifiedDividedPowers M I) {x : T} (hx : x ∈ I)
    (n : ℕ) :
    x ^ n = algebraMap (𝓞 H) T (scalarFactorial M n) * γ.dpow n x := by
  induction n with
  | zero => rw [pow_zero, scalarFactorial_zero M, map_one, γ.dpow_zero hx, mul_one]
  | succ n ih =>
    have hc := ramifiedMulCoeff_spec M n 1
    rw [scalarFactorial_one M, mul_one] at hc
    calc
      x ^ (n + 1) = (algebraMap (𝓞 H) T (scalarFactorial M n) * γ.dpow n x) *
          γ.dpow 1 x := by rw [γ.dpow_one hx, pow_succ, ← ih]
      _ = algebraMap (𝓞 H) T (scalarFactorial M (n + 1)) * γ.dpow (n + 1) x := by
        rw [mul_assoc, γ.mul_dpow hx, ← mul_assoc, ← map_mul, mul_comm (scalarFactorial M n), hc]

/-- Paper: Complete III.4.2.3.1, p. 316. The `r`-th `A`-divided power filtration `I^{⟨r⟩}`,
generated by finite products `∏_i γ_{n_i}(x_i)` with `x_i ∈ I` and `∑_i n_i ≥ r`. -/
@[expose] def dpFiltration {M : IntegralModel c} {T : Type*} [CommRing T] [Algebra (𝓞 H) T]
    {I : Ideal T} (γ : RamifiedDividedPowers M I) (r : ℕ) : Ideal T :=
  Ideal.span {z | ∃ (k : ℕ) (x : Fin k → T) (n : Fin k → ℕ),
    (∀ i, x i ∈ I) ∧ r ≤ ∑ i, n i ∧ z = ∏ i, γ.dpow (n i) (x i)}

/-- Paper: Complete III.4.2.3.1, p. 316. The `r`-th factorial filtration `c_r I^{⟨r⟩}`. -/
@[expose] def factorialFiltration {M : IntegralModel c} {T : Type*} [CommRing T] [Algebra (𝓞 H) T]
    {I : Ideal T} (γ : RamifiedDividedPowers M I) (r : ℕ) : Ideal T :=
  Ideal.span {algebraMap (𝓞 H) T (scalarFactorial M r)} * γ.dpFiltration r

section FiltrationHelpers

variable {T : Type*} [CommRing T] [Algebra (𝓞 H) T] {I : Ideal T}
variable {M : IntegralModel c} (γ : RamifiedDividedPowers M I)

private theorem exists_positive_order {k r : ℕ} {d : Fin k → ℕ} (hr : 0 < r)
    (hd : r ≤ ∑ i, d i) : ∃ i, 0 < d i := by
  by_contra! h
  have hz : ∑ i, d i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
  omega

private theorem dpFiltration_le_ideal {r : ℕ} (hr : 0 < r) : γ.dpFiltration r ≤ I := by
  rw [dpFiltration, Ideal.span_le]
  rintro _ ⟨k, x, d, hx, hd, rfl⟩
  obtain ⟨i, hi⟩ := exists_positive_order hr hd
  exact I.prod_mem (Finset.mem_univ i) (γ.dpow_mem hi.ne' (hx i))

private theorem dpFiltration_dpow_generator {r k : ℕ} (hr : 0 < r)
    (x : Fin k → T) (d : Fin k → ℕ) (hx : ∀ i, x i ∈ I) (hd : r ≤ ∑ i, d i)
    {n : ℕ} (hn : 0 < n) : γ.dpow n (∏ i, γ.dpow (d i) (x i)) ∈ γ.dpFiltration r := by
  obtain ⟨i, hi⟩ := exists_positive_order hr hd
  let a := ∏ j ∈ Finset.univ.erase i, γ.dpow (d j) (x j)
  have ha : a * γ.dpow (d i) (x i) = ∏ j, γ.dpow (d j) (x j) :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  let d' := Function.update d i (n * d i)
  have hle (j : Fin k) : d j ≤ d' j := by
    by_cases hji : j = i
    · subst j
      simpa only [d', Function.update_self] using Nat.le_mul_of_pos_left (d i) hn
    · simp only [d', Function.update_of_ne hji, le_refl]
  have hp :
      (fun j ↦ γ.dpow (d' j) (x j)) =
        Function.update (fun j ↦ γ.dpow (d j) (x j)) i (γ.dpow (n * d i) (x i)) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [d', Function.update_self]
    · simp only [d', Function.update_of_ne hji]
  have hgen : a * γ.dpow (n * d i) (x i) ∈ γ.dpFiltration r := by
    refine Ideal.subset_span ⟨k, x, d', hx, hd.trans (Finset.sum_le_sum fun j _ ↦ hle j), ?_⟩
    rw [hp, Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.erase_eq, mul_comm]
  rw [← ha, γ.dpow_mul (γ.dpow_mem hi.ne' (hx i)), γ.dpow_comp hi (hx i)]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  convert (γ.dpFiltration r).mul_mem_left
    (a ^ l * algebraMap (𝓞 H) T (ramifiedCompCoeff M (l + 1) (d i) hi)) hgen using 1
  ac_rfl

private theorem dpFiltration_dpow_mem {r : ℕ} (hr : 0 < r) {x : T}
    (hx : x ∈ γ.dpFiltration r) {n : ℕ} (hn : 0 < n) :
    γ.dpow n x ∈ γ.dpFiltration r := by
  have hI := dpFiltration_le_ideal γ hr
  have h : ∀ n : ℕ, 0 < n → γ.dpow n x ∈ γ.dpFiltration r := by
    refine Submodule.span_induction (p := fun x _ ↦
      ∀ n : ℕ, 0 < n → γ.dpow n x ∈ γ.dpFiltration r) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, x, d, hx, hd, rfl⟩ n hn
      exact dpFiltration_dpow_generator γ hr x d hx hd hn
    · intro n hn
      have hz := γ.dpow_mul (n := n) (a := 0) (I.zero_mem : (0 : T) ∈ I)
      rw [mul_zero, zero_pow hn.ne', zero_mul] at hz
      rw [hz]
      exact (γ.dpFiltration r).zero_mem
    · intro x y hx hy ihx ihy n hn
      rw [γ.dpow_add (hI hx) (hI hy)]
      refine (γ.dpFiltration r).sum_mem fun ij hij ↦ (γ.dpFiltration r).mul_mem_left _ ?_
      by_cases hpos : 0 < ij.1
      · exact (γ.dpFiltration r).mul_mem_right _ (ihx _ hpos)
      · have hp := Finset.mem_antidiagonal.mp hij
        exact (γ.dpFiltration r).mul_mem_left _ (ihy _ (by omega))
    · intro a x hx ih n hn
      rw [smul_eq_mul, γ.dpow_mul (hI hx)]
      exact (γ.dpFiltration r).mul_mem_left _ (ih _ hn)
  exact h n hn

end FiltrationHelpers

/-- Paper: Complete III.4.2.3.1, p. 316. The factorial filtration `c_r I^{⟨r⟩}` is stable under
all positive divided powers `γ_n` (`n ≥ 1`). -/
theorem factorialFiltration_dpow_mem {M : IntegralModel c} {T : Type*} [CommRing T]
    [Algebra (𝓞 H) T] {I : Ideal T} (γ : RamifiedDividedPowers M I) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) {x : T} (hx : x ∈ γ.factorialFiltration r) :
    γ.dpow n x ∈ γ.factorialFiltration r := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h1 : (1 : T) ∈ γ.dpFiltration 0 :=
      Ideal.subset_span ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, Nat.zero_le _, by
        rw [Finset.univ_eq_empty, Finset.prod_empty]⟩
    rw [factorialFiltration, (γ.dpFiltration 0).eq_top_iff_one.mpr h1,
      scalarFactorial_zero M, map_one, Ideal.span_singleton_one, Ideal.top_mul]
    exact Submodule.mem_top
  · rw [factorialFiltration, Ideal.mem_span_singleton_mul] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    rw [γ.dpow_mul (dpFiltration_le_ideal γ hr.bot_lt hy)]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    refine ⟨algebraMap (𝓞 H) T (scalarFactorial M r) ^ l * γ.dpow (l + 1) y,
      (γ.dpFiltration r).mul_mem_left _ (dpFiltration_dpow_mem γ hr.bot_lt hy hn), ?_⟩
    rw [pow_succ]
    ac_rfl

/-- Paper: Complete III.4.2.3.1, p. 316. If `c_r I^{⟨r⟩} = 0`, then `x^n = 0` for all `x ∈ I`
and `n ≥ r`; in particular `I` is a nil ideal. -/
theorem isNil_of_factorialFiltration_eq_bot {M : IntegralModel c} {T : Type*} [CommRing T]
    [Algebra (𝓞 H) T] {I : Ideal T} (γ : RamifiedDividedPowers M I) (r : ℕ)
    (h : γ.factorialFiltration r = ⊥) :
    ∀ x ∈ I, (∀ n, r ≤ n → x ^ n = 0) ∧ IsNilpotent x := by
  intro x hx
  have hmem : γ.dpow r x ∈ γ.dpFiltration r := by
    refine Ideal.subset_span ⟨1, fun _ ↦ x, fun _ ↦ r, fun _ ↦ hx, ?_, ?_⟩
    · rw [Fin.sum_univ_one]
    · rw [Fin.prod_univ_one]
  have hz : x ^ r = 0 := by
    rw [← Ideal.mem_bot, ← h, factorialFiltration, Ideal.mem_span_singleton_mul,
      pow_eq_scalarFactorial_mul_dpow γ hx]
    exact ⟨γ.dpow r x, hmem, rfl⟩
  refine ⟨fun n hn ↦ ?_, ⟨r, hz⟩⟩
  calc
    x ^ n = x ^ (r + (n - r)) := congrArg (fun k ↦ x ^ k) (Nat.add_sub_of_le hn).symm
    _ = 0 := by rw [pow_add, hz, zero_mul]

end RamifiedDividedPowers

section FreeAlgDpowHelpers

private def fractionDpow {ι : Type*} (n : ℕ) (x : MvPolynomial ι H) : MvPolynomial ι H :=
  (algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹ • x ^ n

private theorem fractionDpow_mul {ι : Type*} (n : ℕ) (x y : MvPolynomial ι H) :
    fractionDpow M n (x * y) = x ^ n * fractionDpow M n y := by
  simp only [fractionDpow, mul_pow, Algebra.mul_smul_comm]

private theorem fractionDpow_add {ι : Type*} (r : ℕ) (x y : MvPolynomial ι H) :
    fractionDpow M r (x + y) = ∑ k ∈ Finset.antidiagonal r,
      algebraMap (𝓞 H) (MvPolynomial ι H) (ramifiedAddCoeff M k.1 k.2) *
        (fractionDpow M k.1 x * fractionDpow M k.2 y) := by
  rw [fractionDpow, add_pow, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ algebraMap (𝓞 H) (MvPolynomial ι H) (ramifiedAddCoeff M i j) *
        (fractionDpow M i x * fractionDpow M j y)) r]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  let f := algebraMap (𝓞 H) H
  let C := algebraMap H (MvPolynomial ι H)
  have hir : i + (r - i) = r := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h := congrArg f (ramifiedAddCoeff_spec M i (r - i))
  rw [hir] at h
  simp only [map_mul, map_natCast] at h
  have hc : (f (scalarFactorial M r))⁻¹ * (r.choose i : H) =
      f (ramifiedAddCoeff M i (r - i)) *
        ((f (scalarFactorial M i))⁻¹ * (f (scalarFactorial M (r - i)))⁻¹) := by
    rw [mul_comm _ (r.choose i : H), ← div_eq_mul_inv, ← mul_inv, ← div_eq_mul_inv]
    apply (div_eq_div_iff (scalarFactorial_map_ne_zero M r)
      (mul_ne_zero (scalarFactorial_map_ne_zero M i)
        (scalarFactorial_map_ne_zero M (r - i)))).2
    rw [h, mul_assoc]
  simp only [fractionDpow, Algebra.smul_def (R := H),
    IsScalarTower.algebraMap_apply (𝓞 H) H (MvPolynomial ι H)]
  calc
    _ = C ((f (scalarFactorial M r))⁻¹ * (r.choose i : H)) * (x ^ i * y ^ (r - i)) := by
      rw [map_mul C, map_natCast C]
      ac_rfl
    _ = _ := by rw [hc, map_mul C, map_mul C]; ac_rfl

private theorem ramifiedDividedMonomial_single {ι : Type*} (i : ι) (a : ℕ) :
    ramifiedDividedMonomial M (Finsupp.single i a) =
      MvPolynomial.monomial (Finsupp.single i a)
        (algebraMap (𝓞 H) H (scalarFactorial M a))⁻¹ := by
  rw [ramifiedDividedMonomial_on M _ (s := {i}) Finsupp.support_single_subset,
    Finset.prod_singleton, Finsupp.single_eq_same]

private theorem ramifiedDividedMonomial_prod {ι : Type*} (ν : ι →₀ ℕ) :
    ramifiedDividedMonomial M ν =
      ∏ i ∈ ν.support, ramifiedDividedMonomial M (Finsupp.single i (ν i)) := by
  rw [ramifiedDividedMonomial]
  conv_lhs =>
    arg 1
    rw [← Finsupp.sum_single ν]
  rw [Finsupp.sum, MvPolynomial.monomial_sum_prod]
  simp only [ramifiedDividedMonomial_single]

private theorem scalarFactorial_inv_mul_inv_pow (n a : ℕ) (ha : 1 ≤ a) :
    (algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹ *
        ((algebraMap (𝓞 H) H (scalarFactorial M a))⁻¹) ^ n =
      algebraMap (𝓞 H) H (ramifiedCompCoeff M n a ha) *
        (algebraMap (𝓞 H) H (scalarFactorial M (n * a)))⁻¹ := by
  have h := congrArg (algebraMap (𝓞 H) H) (ramifiedCompCoeff_spec M n a ha)
  simp only [map_mul, map_pow] at h
  rw [inv_pow, ← mul_inv, ← one_div, ← div_eq_mul_inv]
  exact (div_eq_div_iff
    (mul_ne_zero (scalarFactorial_map_ne_zero M n) (pow_ne_zero _ (scalarFactorial_map_ne_zero M a)))
    (scalarFactorial_map_ne_zero M (n * a))).2 (by rw [one_mul, h])

private theorem fractionDpow_single {ι : Type*} (i : ι) (n a : ℕ) (ha : 1 ≤ a) :
    fractionDpow M n (ramifiedDividedMonomial M (Finsupp.single i a)) =
      ramifiedCompCoeff M n a ha • ramifiedDividedMonomial M (Finsupp.single i (n * a)) := by
  rw [fractionDpow, ramifiedDividedMonomial_single, MvPolynomial.monomial_pow, Finsupp.smul_single,
    nsmul_eq_mul, Nat.cast_id, MvPolynomial.smul_monomial, smul_eq_mul,
    Algebra.smul_def (R := 𝓞 H), IsScalarTower.algebraMap_apply (𝓞 H) H (MvPolynomial ι H),
    MvPolynomial.algebraMap_eq, ramifiedDividedMonomial_single, MvPolynomial.C_mul_monomial,
    scalarFactorial_inv_mul_inv_pow M n a ha]

private theorem augIdeal_constCoeff_eq_zero {ι : Type*} {x : freeRamifiedDPAlg M ι} :
    x ∈ freeRamifiedDPAugIdeal M ι ↔ MvPolynomial.constantCoeff x.val = 0 := by
  simp only [freeRamifiedDPAugIdeal, RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.eval_zero']
  rfl

private theorem augIdeal_mem_monomial_span {ι : Type*} {x : freeRamifiedDPAlg M ι}
    (hx : x ∈ freeRamifiedDPAugIdeal M ι) :
    x.val ∈ Submodule.span (𝓞 H)
      (ramifiedDividedMonomial M '' {ν : ι →₀ ℕ | ν ≠ 0}) := by
  classical
  let S := Submodule.span (𝓞 H) (ramifiedDividedMonomial M '' {ν : ι →₀ ℕ | ν ≠ 0})
  have hx' := (mem_freeRamifiedDPAlg_iff M x.val).mp x.property
  have hspan : x.val - MvPolynomial.C (MvPolynomial.constantCoeff x.val) ∈ S := by
    refine Submodule.span_induction (p := fun p _ ↦
      p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ S) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨ν, rfl⟩
      by_cases hν : ν = 0
      · rw [hν, ramifiedDividedMonomial, MvPolynomial.monomial_zero',
          MvPolynomial.constantCoeff_C, sub_self]
        exact Submodule.zero_mem _
      · have hzero : MvPolynomial.constantCoeff (ramifiedDividedMonomial M ν) = 0 := by
          simp only [ramifiedDividedMonomial, MvPolynomial.constantCoeff_monomial, hν, ite_false]
        rw [hzero, map_zero, sub_zero]
        exact Submodule.subset_span ⟨ν, hν, rfl⟩
    · rw [map_zero, map_zero, sub_zero]
      exact S.zero_mem
    · intro p q _ _ hp hq
      rw [map_add, map_add, add_sub_add_comm]
      exact S.add_mem hp hq
    · intro b p _ hp
      have he : b • (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) =
          b • p - MvPolynomial.C (MvPolynomial.constantCoeff (b • p)) := by
        simp only [Algebra.smul_def (R := 𝓞 H),
          IsScalarTower.algebraMap_apply (𝓞 H) H (MvPolynomial ι H), MvPolynomial.algebraMap_eq,
          map_mul, MvPolynomial.constantCoeff_C, mul_sub]
      exact he ▸ S.smul_mem b hp
  simpa only [(augIdeal_constCoeff_eq_zero M).mp hx, map_zero, sub_zero] using hspan

private theorem fractionDpow_dividedMonomial_mem {ι : Type*} (n : ℕ) {ν : ι →₀ ℕ}
    (hν : ν ≠ 0) : fractionDpow M n (ramifiedDividedMonomial M ν) ∈ freeRamifiedDPAlg M ι := by
  classical
  let A := freeRamifiedDPAlg M ι
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp
    (mt Finsupp.support_eq_empty.mp hν)
  let a := ∏ j ∈ ν.support.erase i, ramifiedDividedMonomial M (Finsupp.single j (ν j))
  have ha : a ∈ A :=
    prod_mem fun j _ ↦ (freeRamifiedDPAlgGen M (Finsupp.single j (ν j))).property
  have hprod : a * ramifiedDividedMonomial M (Finsupp.single i (ν i)) =
      ramifiedDividedMonomial M ν := by
    rw [Finset.prod_erase_mul _ _ hi, ← ramifiedDividedMonomial_prod]
  rw [← hprod, fractionDpow_mul, fractionDpow_single M _ _ _
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))]
  exact A.mul_mem (A.pow_mem ha n)
    (A.smul_mem (freeRamifiedDPAlgGen M (Finsupp.single i (n * ν i))).property _)

private theorem freeRamifiedDPAlg_dpow_mem {ι : Type*} (n : ℕ) (x : freeRamifiedDPAlg M ι)
    (hx : x ∈ freeRamifiedDPAugIdeal M ι) :
    (algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹ • x.val ^ n ∈ freeRamifiedDPAlg M ι := by
  let A := freeRamifiedDPAlg M ι
  have h : ∀ n : ℕ, fractionDpow M n x.val ∈ A := by
    refine Submodule.span_induction (p := fun x _ ↦ ∀ n : ℕ, fractionDpow M n x ∈ A)
      ?_ ?_ ?_ ?_ (augIdeal_mem_monomial_span M hx)
    · rintro _ ⟨ν, hν, rfl⟩ n
      exact fractionDpow_dividedMonomial_mem M n hν
    · intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simpa only [fractionDpow, scalarFactorial_zero, map_one, inv_one, pow_zero, one_smul]
          using A.one_mem
      · simpa only [fractionDpow, zero_pow hn, smul_zero] using A.zero_mem
    · intro x y _ _ hx hy n
      rw [fractionDpow_add]
      exact sum_mem fun ij _ ↦ A.mul_mem (A.algebraMap_mem _)
        (A.mul_mem (hx ij.1) (hy ij.2))
    · intro b x _ hx n
      have hb := A.pow_mem (A.algebraMap_mem b) n
      exact (Algebra.smul_def b x).symm ▸ (fractionDpow_mul M n _ x).symm ▸
        A.mul_mem hb (hx n)
  exact h n

private theorem fractionDpow_same_mul {ι : Type*} (n m : ℕ) (x : MvPolynomial ι H) :
    fractionDpow M n x * fractionDpow M m x =
      algebraMap (𝓞 H) (MvPolynomial ι H) (ramifiedMulCoeff M n m) *
        fractionDpow M (n + m) x := by
  rw [← Algebra.smul_def (R := 𝓞 H), ← IsScalarTower.algebraMap_smul H (ramifiedMulCoeff M n m)]
  simp only [fractionDpow, smul_mul_smul_comm, ← pow_add, smul_smul]
  congr 1
  have h := congrArg (algebraMap (𝓞 H) H) (ramifiedMulCoeff_spec M n m)
  simp only [map_mul] at h
  rw [← mul_inv, ← one_div, ← div_eq_mul_inv]
  exact (div_eq_div_iff
    (mul_ne_zero (scalarFactorial_map_ne_zero M n) (scalarFactorial_map_ne_zero M m))
    (scalarFactorial_map_ne_zero M (n + m))).2 (by rw [one_mul, h])

private theorem fractionDpow_comp {ι : Type*} (n m : ℕ) (hm : 1 ≤ m) (x : MvPolynomial ι H) :
    fractionDpow M n (fractionDpow M m x) =
      algebraMap (𝓞 H) (MvPolynomial ι H) (ramifiedCompCoeff M n m hm) *
        fractionDpow M (n * m) x := by
  rw [← Algebra.smul_def (R := 𝓞 H), ← IsScalarTower.algebraMap_smul H (ramifiedCompCoeff M n m hm)]
  simp only [fractionDpow, smul_pow, smul_smul, ← pow_mul, Nat.mul_comm m n,
    scalarFactorial_inv_mul_inv_pow M n m hm]

private theorem freeRamifiedDPAlg_dpow_spec {ι : Type*} :
    ∃ γ : RamifiedDividedPowers M (freeRamifiedDPAugIdeal M ι),
      ∀ n : ℕ, ∀ x ∈ freeRamifiedDPAugIdeal M ι,
        (γ.dpow n x).val = (algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹ • x.val ^ n := by
  classical
  let A := freeRamifiedDPAlg M ι
  let I := freeRamifiedDPAugIdeal M ι
  let v := A.val
  have hv : Function.Injective v := Subtype.val_injective
  have hc (b : 𝓞 H) : v (algebraMap (𝓞 H) (freeRamifiedDPAlg M ι) b) =
      algebraMap (𝓞 H) (MvPolynomial ι H) b := v.commutes b
  let d (n : ℕ) (x : A) : A :=
    if hx : x ∈ I then ⟨fractionDpow M n (v x), freeRamifiedDPAlg_dpow_mem M n x hx⟩ else 0
  have hd (n : ℕ) (x : A) (hx : x ∈ I) : v (d n x) = fractionDpow M n (v x) := by
    simp only [d, dite_eq_left hx]
    rfl
  have hmem (n : ℕ) (x : A) (hn : n ≠ 0) (hx : x ∈ I) : d n x ∈ I := by
    refine (augIdeal_constCoeff_eq_zero M).2 ?_
    have hx' : MvPolynomial.constantCoeff (v x) = 0 := (augIdeal_constCoeff_eq_zero M).1 hx
    have he : MvPolynomial.constantCoeff (v (d n x)) = 0 := by
      rw [hd n x hx, fractionDpow, Algebra.smul_def (R := H), map_mul, map_pow]
      rw [hx', zero_pow hn, mul_zero]
    exact he
  refine ⟨{ dpow := d
            dpow_null := fun hx ↦ dite_eq_right hx
            dpow_zero := ?_
            dpow_one := ?_
            dpow_mem := fun hn hx ↦ hmem _ _ hn hx
            dpow_mul := ?_
            mul_dpow := ?_
            dpow_add := ?_
            dpow_comp := ?_ }, fun n x hx ↦ hd n x hx⟩
  · intro x hx
    apply hv
    simp only [hd 0 x hx, fractionDpow, scalarFactorial_zero, map_one, inv_one, pow_zero, one_smul]
  · intro x hx
    apply hv
    simp only [hd 1 x hx, fractionDpow, scalarFactorial_one, map_one, inv_one, pow_one, one_smul]
  · intro n a x hx
    apply hv
    rw [hd n _ (I.mul_mem_left a hx), map_mul, map_mul, map_pow, hd n x hx, fractionDpow_mul]
  · intro n m x hx
    apply hv
    simp only [map_mul, hc, hd _ x hx, fractionDpow_same_mul]
  · intro r x y hx hy
    apply hv
    simp only [hd _ _ (I.add_mem hx hy), map_add, fractionDpow_add, map_sum, map_mul,
      hc, hd _ x hx, hd _ y hy]
  · intro n m x hm hx
    apply hv
    rw [hd n _ (hmem _ _ (Nat.ne_of_gt hm) hx), hd m x hx, map_mul, v.commutes, hd (n * m) x hx,
      fractionDpow_comp M n m hm]

end FreeAlgDpowHelpers

/-- Paper: Complete III.4.2.3.1, p. 316. The canonical `A`-divided power structure on the
augmentation ideal of `Γ_A(Z)`, acting by `z ↦ z^n / c_n`. -/
def freeRamifiedDPAlgDpow (ι : Type*) :
    RamifiedDividedPowers M (freeRamifiedDPAugIdeal M ι) :=
  (freeRamifiedDPAlg_dpow_spec M (ι := ι)).choose

/-- Paper: Complete III.4.2.3.1, p. 316. On elements of the augmentation ideal of `Γ_A(Z)`,
`γ_n(z) = z^n / c_n` inside `H[Z]`. -/
theorem freeRamifiedDPAlgDpow_val {ι : Type*} (n : ℕ) {x : freeRamifiedDPAlg M ι}
    (hx : x ∈ freeRamifiedDPAugIdeal M ι) :
    ((freeRamifiedDPAlgDpow M ι).dpow n x).val =
      (algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹ • x.val ^ n :=
  (freeRamifiedDPAlg_dpow_spec M (ι := ι)).choose_spec n x hx

section FreeAlgUniversalHelpers

private theorem freeGen_prod {ι : Type*} (ν : ι →₀ ℕ) :
    freeRamifiedDPAlgGen M ν =
      ∏ i ∈ ν.support, freeRamifiedDPAlgGen M (Finsupp.single i (ν i)) := by
  let v := (freeRamifiedDPAlg M ι).val
  have hv : Function.Injective v := Subtype.val_injective
  apply hv
  rw [map_prod]
  exact ramifiedDividedMonomial_prod M ν

private theorem freeGen_mem_aug {ι : Type*} {ν : ι →₀ ℕ} (hν : ν ≠ 0) :
    freeRamifiedDPAlgGen M ν ∈ freeRamifiedDPAugIdeal M ι := by
  classical
  rw [augIdeal_constCoeff_eq_zero, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial,
    MvPolynomial.constantCoeff_monomial, ite_eq_right hν]

private theorem freeAug_mem_span {ι : Type*} {x : freeRamifiedDPAlg M ι}
    (hx : x ∈ freeRamifiedDPAugIdeal M ι) :
    x ∈ Submodule.span (𝓞 H) (freeRamifiedDPAlgGen M '' {ν : ι →₀ ℕ | ν ≠ 0}) := by
  let v := (freeRamifiedDPAlg M ι).val.toLinearMap
  have hv : Function.Injective v := Subtype.val_injective
  have he : v '' (freeRamifiedDPAlgGen M '' {ν : ι →₀ ℕ | ν ≠ 0}) =
      ramifiedDividedMonomial M '' {ν : ι →₀ ℕ | ν ≠ 0} := by
    rw [Set.image_image]
    rfl
  have hm : v x ∈
      (Submodule.span (𝓞 H) (freeRamifiedDPAlgGen M '' {ν : ι →₀ ℕ | ν ≠ 0})).map v := by
    rw [Submodule.map_span, he]
    exact augIdeal_mem_monomial_span M hx
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hm
  exact hv hyx ▸ hy

section Evaluation

variable {ι T : Type*} [CommRing T] [Algebra (𝓞 H) T] {I : Ideal T} {M : IntegralModel c}
variable (γ : RamifiedDividedPowers M I) (t : ι → T)

private def evalDividedMonomial (ν : ι →₀ ℕ) : T :=
  ∏ i ∈ ν.support, γ.dpow (ν i) (t i)

private theorem evalDividedMonomial_on (ht : ∀ i, t i ∈ I) (ν : ι →₀ ℕ) {s : Finset ι}
    (hs : ν.support ⊆ s) : evalDividedMonomial γ t ν = ∏ i ∈ s, γ.dpow (ν i) (t i) := by
  exact Finset.prod_subset hs fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, γ.dpow_zero (ht i)]

private theorem evalDividedMonomial_single (ht : ∀ i, t i ∈ I) (i : ι) (n : ℕ) :
    evalDividedMonomial γ t (Finsupp.single i n) = γ.dpow n (t i) := by
  rw [evalDividedMonomial_on γ t ht _ (s := {i}) Finsupp.support_single_subset,
    Finset.prod_singleton, Finsupp.single_eq_same]

private theorem evalDividedMonomial_mul (ht : ∀ i, t i ∈ I)
    (ν μ : ι →₀ ℕ) [DecidableEq ι] :
    evalDividedMonomial γ t ν * evalDividedMonomial γ t μ =
      (∏ i ∈ ν.support ∪ μ.support, ramifiedMulCoeff M (ν i) (μ i)) •
        evalDividedMonomial γ t (ν + μ) := by
  rw [evalDividedMonomial_on γ t ht ν (s := ν.support ∪ μ.support) Finset.subset_union_left,
    evalDividedMonomial_on γ t ht μ (s := ν.support ∪ μ.support) Finset.subset_union_right,
    evalDividedMonomial_on γ t ht (ν + μ) Finsupp.support_add, Algebra.smul_def, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ γ.mul_dpow (ht i)

private theorem evaluation_algHom (ht : ∀ i, t i ∈ I) :
    ∃ φ : freeRamifiedDPAlg M ι →ₐ[𝓞 H] T,
      ∀ ν, φ (freeRamifiedDPAlgGen M ν) = evalDividedMonomial γ t ν := by
  classical
  let A := freeRamifiedDPAlg M ι
  let G := freeRamifiedDPAlgGen M (ι := ι)
  obtain ⟨hlin, hspan⟩ := freeRamifiedDPAlg_linearIndependent M ι
  let basis := Module.Basis.mk hlin hspan.ge
  let L := basis.constr (𝓞 H) (evalDividedMonomial γ t)
  have hL (ν : ι →₀ ℕ) : L (G ν) = evalDividedMonomial γ t ν := by
    simpa only [L, basis, Module.Basis.coe_mk] using
      basis.constr_basis (𝓞 H) (evalDividedMonomial γ t) ν
  have h1 : L 1 = 1 := by
    have hG : G 0 = 1 := by
      apply Subtype.val_injective
      simp only [G, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial, Finsupp.support_zero,
        Finset.prod_empty, MvPolynomial.monomial_zero']
      rfl
    rw [← hG, hL, evalDividedMonomial, Finsupp.support_zero, Finset.prod_empty]
  have hm (x y : A) : L (x * y) = L x * L y := by
    have hs (x : A) : x ∈ Submodule.span (𝓞 H) (Set.range G) := hspan.symm ▸ Submodule.mem_top
    refine Submodule.span_induction₂ (p := fun x y _ _ ↦ L (x * y) = L x * L y)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hs x) (hs y)
    · rintro _ _ ⟨ν, rfl⟩ ⟨μ, rfl⟩
      have hG : G ν * G μ =
          (∏ i ∈ ν.support ∪ μ.support, ramifiedMulCoeff M (ν i) (μ i)) • G (ν + μ) :=
        Subtype.val_injective (ramifiedDividedMonomial_mul M ν μ)
      rw [hG, map_smul, hL, hL, hL, evalDividedMonomial_mul γ t ht]
    · intro _ _
      simp only [zero_mul, map_zero]
    · intro _ _
      simp only [mul_zero, map_zero]
    · intro _ _ _ _ _ _ hx hy
      simp only [add_mul, map_add, hx, hy]
    · intro _ _ _ _ _ _ hx hy
      simp only [mul_add, map_add, hx, hy]
    · intro b x y _ _ h
      rw [Algebra.smul_mul_assoc b x y, map_smul, h, map_smul, Algebra.smul_mul_assoc]
    · intro b x y _ _ h
      rw [Algebra.mul_smul_comm b x y, map_smul, h, map_smul, Algebra.mul_smul_comm]
  exact ⟨{ toFun := L
           map_one' := h1
           map_mul' := hm
           map_zero' := map_zero L
           map_add' := map_add L
           commutes' := fun b ↦ by
             rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one] }, hL⟩

private theorem dpow_at_zero (γ : RamifiedDividedPowers M I) (n : ℕ) :
    γ.dpow n 0 = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_left rfl, γ.dpow_zero I.zero_mem]
  · have h := γ.dpow_mul (n := n) (a := 0) I.zero_mem
    rw [mul_zero, zero_pow hn, zero_mul] at h
    rw [ite_eq_right hn, h]

private theorem evaluation_commutes_gen (ht : ∀ i, t i ∈ I)
    (φ : freeRamifiedDPAlg M ι →ₐ[𝓞 H] T)
    (hφ : ∀ ν, φ (freeRamifiedDPAlgGen M ν) = evalDividedMonomial γ t ν)
    {ν : ι →₀ ℕ} (hν : ν ≠ 0) :
    φ (freeRamifiedDPAlgGen M ν) ∈ I ∧ ∀ n,
      φ ((freeRamifiedDPAlgDpow M ι).dpow n (freeRamifiedDPAlgGen M ν)) =
        γ.dpow n (φ (freeRamifiedDPAlgGen M ν)) := by
  classical
  let G := freeRamifiedDPAlgGen M (ι := ι)
  let δ := freeRamifiedDPAlgDpow M ι
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp (mt Finsupp.support_eq_empty.mp hν)
  have hi' : 0 < ν i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  refine ⟨hφ ν ▸ I.prod_mem hi (γ.dpow_mem hi'.ne' (ht i)), fun n ↦ ?_⟩
  let a := ∏ j ∈ ν.support.erase i, G (Finsupp.single j (ν j))
  let z := G (Finsupp.single i (ν i))
  have hp : a * z = freeRamifiedDPAlgGen M ν :=
    (Finset.prod_erase_mul _ _ hi).trans (freeGen_prod M ν).symm
  have hz : z ∈ freeRamifiedDPAugIdeal M ι :=
    freeGen_mem_aug M (Finsupp.single_ne_zero.mpr hi'.ne')
  have he (m : ℕ) : φ (G (Finsupp.single i m)) = γ.dpow m (t i) :=
    (hφ _).trans (evalDividedMonomial_single γ t ht i m)
  have hzi : φ z ∈ I := (he (ν i)).symm ▸ γ.dpow_mem hi'.ne' (ht i)
  have hd : δ.dpow n z = ramifiedCompCoeff M n (ν i) hi' • G (Finsupp.single i (n * ν i)) :=
    Subtype.val_injective ((freeRamifiedDPAlgDpow_val M n hz).trans (fractionDpow_single M i n _ hi'))
  rw [← hp, δ.dpow_mul hz, map_mul, map_pow, hd, map_smul, map_mul, γ.dpow_mul hzi]
  simp only [z, he, γ.dpow_comp hi' (ht i), Algebra.smul_def]

private theorem evaluation_isDPMorphism (ht : ∀ i, t i ∈ I)
    (φ : freeRamifiedDPAlg M ι →ₐ[𝓞 H] T)
    (hφ : ∀ ν, φ (freeRamifiedDPAlgGen M ν) = evalDividedMonomial γ t ν) :
    (freeRamifiedDPAlgDpow M ι).IsDPMorphism γ φ := by
  let A := freeRamifiedDPAlg M ι
  let J := freeRamifiedDPAugIdeal M ι
  let δ := freeRamifiedDPAlgDpow M ι
  have hEval (x : A) (hx : x ∈ J) : φ x ∈ I ∧ ∀ n, φ (δ.dpow n x) = γ.dpow n (φ x) := by
    have h : x ∈ J ∧ φ x ∈ I ∧ ∀ n, φ (δ.dpow n x) = γ.dpow n (φ x) := by
      refine Submodule.span_induction (p := fun x _ ↦
        x ∈ J ∧ φ x ∈ I ∧ ∀ n, φ (δ.dpow n x) = γ.dpow n (φ x)) ?_ ?_ ?_ ?_
        (freeAug_mem_span M hx)
      · rintro _ ⟨ν, hν, rfl⟩
        exact ⟨freeGen_mem_aug M hν, evaluation_commutes_gen γ t ht φ hφ hν⟩
      · refine ⟨J.zero_mem, map_zero φ ▸ I.zero_mem, fun n ↦ ?_⟩
        rw [map_zero, dpow_at_zero δ, dpow_at_zero γ]
        split_ifs <;> first | exact map_zero φ | exact map_one φ
      · intro x y _ _ hx hy
        refine ⟨J.add_mem hx.1 hy.1, map_add φ x y ▸ I.add_mem hx.2.1 hy.2.1, fun n ↦ ?_⟩
        simp only [δ.dpow_add hx.1 hy.1, map_add, γ.dpow_add hx.2.1 hy.2.1, map_sum, map_mul,
          φ.commutes, hx.2.2, hy.2.2]
      · intro b x _ hx
        have hmul : φ (b • x) = algebraMap (𝓞 H) T b * φ x := by
          rw [Algebra.smul_def, map_mul, φ.commutes]
        refine ⟨(Algebra.smul_def b x).symm ▸ J.mul_mem_left _ hx.1,
          hmul.symm ▸ I.mul_mem_left _ hx.2.1, fun n ↦ ?_⟩
        rw [hmul, Algebra.smul_def, δ.dpow_mul hx.1, map_mul, map_pow, φ.commutes,
          γ.dpow_mul hx.2.1, hx.2.2]
    exact h.2
  exact ⟨Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (hEval x hx).1,
    fun n x hx ↦ (hEval x hx).2 n⟩

end Evaluation
end FreeAlgUniversalHelpers

/-- Paper: Complete III.4.2.3.1, p. 316. Universal property of `Γ_A(Z)`: for any `B`-algebra `T`
(possibly with torsion), any `A`-divided power ideal `(I, γ)` in `T`, and any map `t : ι → I`,
there is a unique `A`-divided power `B`-algebra homomorphism `Γ_A(Z) → T` sending `Z_i ↦ t i`. -/
theorem freeRamifiedDPAlg_universal {ι T : Type*} [CommRing T] [Algebra (𝓞 H) T]
    {I : Ideal T} (γ : RamifiedDividedPowers M I) (t : ι → T) (ht : ∀ i, t i ∈ I) :
    ∃! φ : freeRamifiedDPAlg M ι →ₐ[𝓞 H] T,
      (freeRamifiedDPAlgDpow M ι).IsDPMorphism γ φ ∧
      ∀ i : ι, φ (freeRamifiedDPAlgGen M (Finsupp.single i 1)) = t i := by
  obtain ⟨φ, hφ⟩ := evaluation_algHom γ t ht
  refine ⟨φ, ⟨evaluation_isDPMorphism γ t ht φ hφ, fun i ↦ ?_⟩, ?_⟩
  · rw [hφ, evalDividedMonomial_single γ t ht, γ.dpow_one (ht i)]
  · rintro ψ ⟨hψ, htψ⟩
    let G := freeRamifiedDPAlgGen M (ι := ι)
    let δ := freeRamifiedDPAlgDpow M ι
    have hs (i : ι) (n : ℕ) : ψ (G (Finsupp.single i n)) = φ (G (Finsupp.single i n)) := by
      have hx : G (Finsupp.single i 1) ∈ freeRamifiedDPAugIdeal M ι :=
        freeGen_mem_aug M (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)
      have hd : δ.dpow n (G (Finsupp.single i 1)) = G (Finsupp.single i n) := by
        apply Subtype.val_injective
        rw [freeRamifiedDPAlgDpow_val M n hx]
        simp only [G, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial_single, scalarFactorial_one,
          map_one, inv_one, MvPolynomial.monomial_pow, Finsupp.smul_single,
          one_pow, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [← hd, hψ.2 n _ hx, htψ, hd, hφ, evalDividedMonomial_single γ t ht]
    apply AlgHom.toLinearMap_injective
    apply LinearMap.ext_on_range (freeRamifiedDPAlg_linearIndependent M ι).2
    intro ν
    simp only [AlgHom.toLinearMap_apply, freeGen_prod M ν, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ hs i (ν i)

namespace RamifiedDividedPowers

section ExtensionHelpers

variable {M : IntegralModel c}

-- Sequences satisfying the product law can be evaluated on free divided polynomials.
-- This lets us check associativity of weighted convolution before imposing any
-- assumptions on torsion in the target.
private structure DPSeq (M : IntegralModel c) (S : Type*) [CommRing S] [Algebra (𝓞 H) S] where
  val : ℕ → S
  unit : val 0 = 1
  mul : ∀ n m, val n * val m = algebraMap (𝓞 H) S (ramifiedMulCoeff M n m) * val (n + m)

namespace DPSeq

variable {S : Type*} [CommRing S] [Algebra (𝓞 H) S] {ι : Type*}

private theorem ext {x y : DPSeq M S} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x
  cases y
  congr
  exact funext h

private def evalTerm (t : ι → DPSeq M S) (ν : ι →₀ ℕ) : S :=
  ∏ i ∈ ν.support, (t i).val (ν i)

private theorem evalTerm_on (t : ι → DPSeq M S) (ν : ι →₀ ℕ) {s : Finset ι}
    (hs : ν.support ⊆ s) : evalTerm t ν = ∏ i ∈ s, (t i).val (ν i) := by
  exact Finset.prod_subset hs fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, (t i).unit]

private theorem evalTerm_single (t : ι → DPSeq M S) (i : ι) (n : ℕ) :
    evalTerm t (Finsupp.single i n) = (t i).val n := by
  rw [evalTerm_on t _ (s := {i}) Finsupp.support_single_subset,
    Finset.prod_singleton, Finsupp.single_eq_same]

private theorem evalTerm_mul (t : ι → DPSeq M S)
    (ν μ : ι →₀ ℕ) [DecidableEq ι] :
    evalTerm t ν * evalTerm t μ =
      (∏ i ∈ ν.support ∪ μ.support, ramifiedMulCoeff M (ν i) (μ i)) •
        evalTerm t (ν + μ) := by
  rw [evalTerm_on t ν (s := ν.support ∪ μ.support) Finset.subset_union_left,
    evalTerm_on t μ (s := ν.support ∪ μ.support) Finset.subset_union_right,
    evalTerm_on t (ν + μ) Finsupp.support_add, Algebra.smul_def, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (t i).mul _ _

private theorem eval_exists (t : ι → DPSeq M S) :
    ∃ φ : freeRamifiedDPAlg M ι →ₐ[𝓞 H] S,
      ∀ ν, φ (freeRamifiedDPAlgGen M ν) = evalTerm t ν := by
  classical
  let A := freeRamifiedDPAlg M ι
  let G := freeRamifiedDPAlgGen M (ι := ι)
  obtain ⟨hlin, hspan⟩ := freeRamifiedDPAlg_linearIndependent M ι
  let basis := Module.Basis.mk hlin hspan.ge
  let L := basis.constr (𝓞 H) (evalTerm t)
  have hL (ν : ι →₀ ℕ) : L (G ν) = evalTerm t ν := by
    simpa only [L, basis, Module.Basis.coe_mk] using
      basis.constr_basis (𝓞 H) (evalTerm t) ν
  have h1 : L 1 = 1 := by
    have hG : G 0 = 1 := by
      apply Subtype.val_injective
      simp only [G, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial, Finsupp.support_zero,
        Finset.prod_empty, MvPolynomial.monomial_zero']
      rfl
    rw [← hG, hL, evalTerm, Finsupp.support_zero, Finset.prod_empty]
  have hm (x y : A) : L (x * y) = L x * L y := by
    have hs (x : A) : x ∈ Submodule.span (𝓞 H) (Set.range G) := hspan.symm ▸ Submodule.mem_top
    refine Submodule.span_induction₂ (p := fun x y _ _ ↦ L (x * y) = L x * L y)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hs x) (hs y)
    · rintro _ _ ⟨ν, rfl⟩ ⟨μ, rfl⟩
      have hG : G ν * G μ =
          (∏ i ∈ ν.support ∪ μ.support, ramifiedMulCoeff M (ν i) (μ i)) • G (ν + μ) :=
        Subtype.val_injective (ramifiedDividedMonomial_mul M ν μ)
      rw [hG, map_smul, hL, hL, hL, evalTerm_mul t]
    · intro _ _
      simp only [zero_mul, map_zero]
    · intro _ _
      simp only [mul_zero, map_zero]
    · intro _ _ _ _ _ _ hx hy
      simp only [add_mul, map_add, hx, hy]
    · intro _ _ _ _ _ _ hx hy
      simp only [mul_add, map_add, hx, hy]
    · intro b x y _ _ h
      rw [Algebra.smul_mul_assoc b x y, map_smul, h, map_smul, Algebra.smul_mul_assoc]
    · intro b x y _ _ h
      rw [Algebra.mul_smul_comm b x y, map_smul, h, map_smul, Algebra.mul_smul_comm]
  exact ⟨{ toFun := L
           map_one' := h1
           map_mul' := hm
           map_zero' := map_zero L
           map_add' := map_add L
           commutes' := fun b ↦ by
             rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one] }, hL⟩

private def eval (t : ι → DPSeq M S) := (eval_exists t).choose

private theorem eval_single (t : ι → DPSeq M S) (i : ι) (n : ℕ) :
    eval t (freeRamifiedDPAlgGen M (Finsupp.single i n)) = (t i).val n :=
  ((eval_exists t).choose_spec _).trans (evalTerm_single t i n)

variable {R : Type*} [CommRing R] [Algebra (𝓞 H) R] {I : Ideal R}
    (γ : RamifiedDividedPowers M I) (f : R →ₐ[𝓞 H] S)

private def image (x : I) : DPSeq M S where
  val n := f (γ.dpow n x.val)
  unit := by rw [γ.dpow_zero x.property, map_one]
  mul n m := by rw [← map_mul, γ.mul_dpow x.property, map_mul, f.commutes]

private def point (i : ι) : freeRamifiedDPAugIdeal M ι :=
  ⟨freeRamifiedDPAlgGen M (Finsupp.single i 1),
    freeGen_mem_aug M (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)⟩

private theorem image_point (t : ι → DPSeq M S) (i : ι) :
    image (freeRamifiedDPAlgDpow M ι) (eval t) (point i) = t i := by
  apply ext
  intro n
  have hd : (freeRamifiedDPAlgDpow M ι).dpow n (point (M := M) i).val =
      freeRamifiedDPAlgGen M (Finsupp.single i n) := by
    apply Subtype.val_injective
    rw [freeRamifiedDPAlgDpow_val M n (point i).property]
    simp only [point, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial_single, scalarFactorial_one,
      map_one, inv_one, MvPolynomial.monomial_pow, Finsupp.smul_single,
      one_pow, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  simp only [image, hd, eval_single]

private instance seqAdd : Add (DPSeq M S) where
  add x y := image (freeRamifiedDPAlgDpow M (DPSeq M S)) (eval id) (point x + point y)

private instance seqZero : Zero (DPSeq M S) where
  zero := image (freeRamifiedDPAlgDpow M (DPSeq M S)) (eval id) 0

private theorem image_sum_val (x y : I) (n : ℕ) :
    (image γ f (x + y)).val n = ∑ k ∈ Finset.antidiagonal n,
      algebraMap (𝓞 H) S (ramifiedAddCoeff M k.1 k.2) *
        ((image γ f x).val k.1 * (image γ f y).val k.2) := by
  simp only [image, Submodule.coe_add, γ.dpow_add x.property y.property, map_sum, map_mul, f.commutes]

private theorem val_add (x y : DPSeq M S) (n : ℕ) :
    (x + y).val n = ∑ k ∈ Finset.antidiagonal n,
      algebraMap (𝓞 H) S (ramifiedAddCoeff M k.1 k.2) * (x.val k.1 * y.val k.2) := by
  exact (image_sum_val (freeRamifiedDPAlgDpow M _) (eval id) (point x) (point y) n).trans
    (by rw [image_point, image_point]; rfl)

private theorem image_add (x y : I) : image γ f (x + y) = image γ f x + image γ f y :=
  ext fun n ↦ (image_sum_val γ f x y n).trans (val_add _ _ n).symm

private theorem image_zero_val (n : ℕ) : (image γ f 0).val n = if n = 0 then 1 else 0 := by
  simp only [image, Submodule.coe_zero, dpow_at_zero, apply_ite f, map_one, map_zero]

private theorem val_zero (n : ℕ) : (0 : DPSeq M S).val n = if n = 0 then 1 else 0 :=
  image_zero_val (freeRamifiedDPAlgDpow M (DPSeq M S)) (eval id) n

private theorem image_zero : image γ f 0 = 0 :=
  ext fun n ↦ (image_zero_val γ f n).trans (val_zero n).symm

private instance seqAddCommMonoid : AddCommMonoid (DPSeq M S) where
  add_assoc x y z := by
    simpa only [image_add, image_point, id_eq] using
      congrArg (image (freeRamifiedDPAlgDpow M (DPSeq M S)) (eval id))
        (add_assoc (point x) (point y) (point z))
  add_comm x y := by
    simpa only [image_add, image_point, id_eq] using
      congrArg (image (freeRamifiedDPAlgDpow M (DPSeq M S)) (eval id))
        (add_comm (point x) (point y))
  add_zero x := by
    simpa only [image_add, image_point, image_zero, id_eq] using
      congrArg (image (freeRamifiedDPAlgDpow M (DPSeq M S)) (eval id)) (add_zero (point x))
  zero_add x := by
    simpa only [image_add, image_point, image_zero, id_eq] using
      congrArg (image (freeRamifiedDPAlgDpow M (DPSeq M S)) (eval id)) (zero_add (point x))
  nsmul := nsmulRec

private def scale (a : S) (x : DPSeq M S) : DPSeq M S where
  val n := a ^ n * x.val n
  unit := by rw [pow_zero, one_mul, x.unit]
  mul n m := by rw [mul_mul_mul_comm, x.mul, ← pow_add, mul_left_comm]

private theorem scale_add (a : S) (x y : DPSeq M S) :
    scale a (x + y) = scale a x + scale a y := by
  apply ext
  intro n
  simp only [scale, val_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hk, pow_add]
  ac_rfl

private theorem add_scale (a b : S) (x : DPSeq M S) :
    scale (a + b) x = scale a x + scale b x := by
  apply ext
  intro n
  simp only [scale, val_add, add_pow, Finset.sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : ramifiedAddCoeff M i (n-i) * ramifiedMulCoeff M i (n-i) = (n.choose i : 𝓞 H) := by
    apply mul_right_cancel₀ (mul_ne_zero (scalarFactorial_ne_zero M i)
      (scalarFactorial_ne_zero M (n-i)))
    rw [mul_assoc, ramifiedMulCoeff_spec, ramifiedAddCoeff_spec,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_assoc]
  rw [mul_mul_mul_comm (a ^ i), x.mul]
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hh := congrArg (algebraMap (𝓞 H) S) h
  rw [map_mul, map_natCast] at hh
  rw [← hh]
  ac_rfl

private theorem scale_zero (a : S) : scale a (0 : DPSeq M S) = 0 := by
  apply ext
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · exact (unit _).trans (unit _).symm
  · simp only [scale, val_zero, ite_eq_right hn, mul_zero]

private theorem zero_scale (x : DPSeq M S) : scale 0 x = 0 := by
  apply ext
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · exact (unit _).trans (unit _).symm
  · simp only [scale, val_zero, ite_eq_right hn, zero_pow hn, zero_mul]

private theorem mul_scale (a b : S) (x : DPSeq M S) :
    scale (a * b) x = scale a (scale b x) := by
  apply ext
  intro n
  simp only [scale, mul_pow, mul_assoc]

private theorem one_scale (x : DPSeq M S) : scale 1 x = x := by
  apply ext
  intro n
  simp only [scale, one_pow, one_mul]

private def paired : S →+ I →+ DPSeq M S where
  toFun a := {
    toFun := fun x ↦ scale a (image γ f x)
    map_zero' := by rw [image_zero, scale_zero]
    map_add' := fun x y ↦ by rw [image_add, scale_add] }
  map_zero' := AddMonoidHom.ext fun x ↦ zero_scale _
  map_add' := fun a b ↦ AddMonoidHom.ext fun x ↦ add_scale _ _ _

variable [Algebra R S] [IsScalarTower (𝓞 H) R S]

local notation "φ" => IsScalarTower.toAlgHom (𝓞 H) R S
local notation "J" => I.map (algebraMap R S)

private theorem balanced (r : R) (a : S) (x : I) :
    paired γ φ (r • a) x = paired γ φ a (r • x) := by
  apply ext
  intro n
  simp only [paired, AddMonoidHom.coe_mk, ZeroHom.coe_mk, scale, image,
    Submodule.coe_smul_of_tower, smul_eq_mul, γ.dpow_mul x.property, map_mul, map_pow,
    IsScalarTower.coe_toAlgHom', Algebra.smul_def r a, mul_pow]
  ac_rfl

private theorem map_induct {P : S → Prop} (base : ∀ (a : S) (x : I), P (a * φ x.val))
    (add : ∀ x y, x ∈ J → y ∈ J → P x → P y → P (x + y))
    {x : S} (hx : x ∈ J) : P x := by
  suffices ∀ a : S, P (a * x) by simpa only [one_mul] using this 1
  refine Submodule.span_induction (p := fun x _ ↦ ∀ a : S, P (a * x)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩ a
    exact base a ⟨y, hy⟩
  · intro a
    simpa only [Submodule.coe_zero, map_zero] using base a 0
  · intro x y hx hy h k a
    rw [mul_add]
    exact add _ _ (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_left _ a hy) (h a) (k a)
  · intro b x _ h a
    rw [smul_eq_mul, ← mul_assoc]
    exact h _

-- Flatness identifies the tensor product with the extended ideal.
private theorem extension_data (hflat : Module.Flat R S) :
    ∃ D : S → DPSeq M S, (∀ a : S, ∀ x : I, D (a * φ x.val) = scale a (image γ φ x)) ∧
      ∀ x y, x ∈ J → y ∈ J → D (x + y) = D x + D y := by
  let E := TensorProduct.liftAddHom (paired γ φ) (balanced γ)
  let π : S ⊗[R] I →ₗ[R] S :=
    (TensorProduct.rid R S).toLinearMap.comp (I.subtype.lTensor S)
  have hinj : Function.Injective π := (TensorProduct.rid R S).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype)
  have hp (a : S) (x : I) : π (a ⊗ₜ[R] x) = a * φ x.val := by
    simp only [π, LinearMap.comp_apply, LinearMap.lTensor_tmul, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm,
      IsScalarTower.coe_toAlgHom']
  have surj (x : S) (hx : x ∈ J) : ∃ z, π z = x := by
    refine map_induct (H := H) (P := fun x : S ↦ ∃ z, π z = x) (I := I) ?_ ?_ hx
    · exact fun a y ↦ ⟨_, hp a y⟩
    · rintro _ _ _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
      exact ⟨_, map_add π z w⟩
  let D := Function.extend π E (fun _ ↦ 0)
  have he (z) : D (π z) = E z := hinj.extend_apply E _ z
  refine ⟨D, fun a x ↦ ?_, fun x y hx hy ↦ ?_⟩
  · rw [← hp, he]
    rfl
  · obtain ⟨z, rfl⟩ := surj x hx
    obtain ⟨w, rfl⟩ := surj y hy
    rw [← map_add, he, he, he, map_add]

private structure Extension (γ : RamifiedDividedPowers M I) (S : Type*) [CommRing S]
    [Algebra (𝓞 H) S] [Algebra R S] [IsScalarTower (𝓞 H) R S] where
  D : S → DPSeq M S
  base : ∀ a : S, ∀ x : I, D (a * IsScalarTower.toAlgHom (𝓞 H) R S x.val) =
    scale a (image γ (IsScalarTower.toAlgHom (𝓞 H) R S) x)
  add : ∀ x y, x ∈ I.map (algebraMap R S) → y ∈ I.map (algebraMap R S) → D (x + y) = D x + D y

variable {γ}

private theorem scaled_mem (a : S) (x : I) : a * φ x.val ∈ J :=
  Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (algebraMap R S) x.property)

private theorem Extension.smul (E : Extension γ S) (a : S) {x : S} (hx : x ∈ J) :
    E.D (a * x) = scale a (E.D x) := by
  refine map_induct (H := H) (P := fun z : S ↦ E.D (a * z) = scale a (E.D z)) ?_ ?_ hx
  · intro b y
    rw [← mul_assoc, E.base, E.base, mul_scale]
  · intro u v hu hv iu iv
    rw [mul_add, E.add _ _ (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv),
      E.add _ _ hu hv, scale_add, iu, iv]

private theorem Extension.zero (E : Extension γ S) : E.D 0 = 0 := by
  simpa only [zero_mul, zero_scale] using E.base 0 0

-- Lift the generators with their coefficients, so that composition can be
-- checked in a free algebra even when division by a factorial is impossible in S.
local notation "L" => freeRamifiedDPAugIdeal M (S × I)
local notation "δ" => freeRamifiedDPAlgDpow M (S × I)

variable (γ)

private def scaledEval : freeRamifiedDPAlg M (S × I) →ₐ[𝓞 H] S :=
  eval fun i : S × I ↦ scale i.1 (image γ φ i.2)

private theorem scaledEval_single (i : S × I) (m : ℕ) :
    scaledEval γ (freeRamifiedDPAlgGen M (Finsupp.single i m)) =
      i.1 ^ m * φ (γ.dpow m i.2.val) :=
  eval_single (fun j : S × I ↦ scale j.1 (image γ φ j.2)) i m

private theorem scaledEval_surj {x : S} (hx : x ∈ J) :
    ∃ u ∈ L, scaledEval γ u = x := by
  refine map_induct (H := H) (P := fun x : S ↦ ∃ u ∈ L, scaledEval γ u = x) ?_ ?_ hx
  · intro a y
    refine ⟨(point (M := M) (a, y)).val, (point _).property, ?_⟩
    simp only [point, scaledEval_single, pow_one, γ.dpow_one y.property]
  · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨_, (L).add_mem hu hv, map_add _ _ _⟩

variable {γ}

private theorem Extension.eval_gen (E : Extension γ S) {ν : (S × I) →₀ ℕ} (hν : ν ≠ 0) :
    scaledEval γ (freeRamifiedDPAlgGen M ν) ∈ J ∧ ∀ n,
      scaledEval γ ((δ).dpow n (freeRamifiedDPAlgGen M ν)) =
        (E.D (scaledEval γ (freeRamifiedDPAlgGen M ν))).val n := by
  classical
  let G := freeRamifiedDPAlgGen M (ι := S × I)
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp (mt Finsupp.support_eq_empty.mp hν)
  have hm := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let a := ∏ j ∈ ν.support.erase i, G (Finsupp.single j (ν j))
  let z := G (Finsupp.single i (ν i))
  have hp : a * z = freeRamifiedDPAlgGen M ν :=
    (Finset.prod_erase_mul _ _ hi).trans (freeGen_prod M ν).symm
  have hz : z ∈ L := freeGen_mem_aug M (Finsupp.single_ne_zero.mpr hm.ne')
  let y : I := ⟨γ.dpow (ν i) i.2.val, γ.dpow_mem hm.ne' i.2.property⟩
  have he : scaledEval γ z = i.1 ^ ν i * φ y.val := scaledEval_single γ i _
  have hmem : scaledEval γ z ∈ J := he.symm ▸ scaled_mem (H := H) _ y
  rw [← hp, map_mul]
  refine ⟨Ideal.mul_mem_left _ _ hmem, fun n ↦ ?_⟩
  have hd : (δ).dpow n z = ramifiedCompCoeff M n (ν i) hm • G (Finsupp.single i (n * ν i)) :=
    Subtype.val_injective ((freeRamifiedDPAlgDpow_val M n hz).trans (fractionDpow_single M i n _ hm))
  rw [(δ).dpow_mul hz, map_mul, map_pow, hd, map_smul, E.smul _ hmem, he, E.base]
  simp only [G, scaledEval_single, scale, image, y, γ.dpow_comp hm i.2.property, map_mul,
    AlgHom.commutes, Algebra.smul_def, ← pow_mul, mul_comm (ν i) n]
  rw [mul_left_comm (algebraMap (𝓞 H) S (ramifiedCompCoeff M n (ν i) hm)) (i.1 ^ (n * ν i))]

private theorem Extension.eval_aug (E : Extension γ S) {u : freeRamifiedDPAlg M (S × I)}
    (hu : u ∈ L) : scaledEval γ u ∈ J ∧
      ∀ n, scaledEval γ ((δ).dpow n u) = (E.D (scaledEval γ u)).val n := by
  let F := scaledEval (S := S) γ
  suffices u ∈ L ∧ F u ∈ J ∧ ∀ n, F ((δ).dpow n u) = (E.D (F u)).val n from this.2
  refine Submodule.span_induction (p := fun x _ ↦
    x ∈ L ∧ F x ∈ J ∧ ∀ n, F ((δ).dpow n x) = (E.D (F x)).val n) ?_ ?_ ?_ ?_
    (freeAug_mem_span M hu)
  · rintro _ ⟨ν, hν, rfl⟩
    exact ⟨freeGen_mem_aug M hν, E.eval_gen hν⟩
  · refine ⟨(L).zero_mem, (map_zero F).symm ▸ (J).zero_mem, fun n ↦ ?_⟩
    rw [map_zero, E.zero, val_zero, dpow_at_zero, apply_ite F, map_one, map_zero]
  · intro x y _ _ hx hy
    rw [map_add]
    refine ⟨(L).add_mem hx.1 hy.1, (J).add_mem hx.2.1 hy.2.1, fun n ↦ ?_⟩
    simp only [(δ).dpow_add hx.1 hy.1, E.add _ _ hx.2.1 hy.2.1, val_add, map_sum, map_mul,
      F.commutes, hx.2.2, hy.2.2]
  · intro b x _ hx
    rw [Algebra.smul_def, map_mul]
    refine ⟨(L).mul_mem_left _ hx.1, (J).mul_mem_left _ hx.2.1, fun n ↦ ?_⟩
    rw [(δ).dpow_mul hx.1, map_mul, map_pow, E.smul _ hx.2.1, hx.2.2]
    rfl

private theorem Extension.one (E : Extension γ S) {x : S} (hx : x ∈ J) :
    (E.D x).val 1 = x := by
  obtain ⟨u, hu, rfl⟩ := scaledEval_surj γ hx
  rw [← (E.eval_aug hu).2, (δ).dpow_one hu]

private theorem Extension.mem (E : Extension γ S) {x : S} (hx : x ∈ J) {n : ℕ} (hn : n ≠ 0) :
    (E.D x).val n ∈ J := by
  obtain ⟨u, hu, rfl⟩ := scaledEval_surj γ hx
  rw [← (E.eval_aug hu).2]
  exact (E.eval_aug ((δ).dpow_mem hn hu)).1

private theorem Extension.comp (E : Extension γ S) {x : S} (hx : x ∈ J) {n m : ℕ} (hm : 1 ≤ m) :
    (E.D ((E.D x).val m)).val n =
      algebraMap (𝓞 H) S (ramifiedCompCoeff M n m hm) * (E.D x).val (n * m) := by
  obtain ⟨u, hu, rfl⟩ := scaledEval_surj γ hx
  rw [← (E.eval_aug hu).2, ← (E.eval_aug ((δ).dpow_mem (by omega : m ≠ 0) hu)).2,
    (δ).dpow_comp hm hu, map_mul, AlgHom.commutes, (E.eval_aug hu).2]

private theorem Extension.powers (E : Extension γ S) :
    ∃ η : RamifiedDividedPowers M J, γ.IsDPMorphism η φ := by
  classical
  let d := fun (n : ℕ) (x : S) ↦ if x ∈ J then (E.D x).val n else 0
  have hd (n : ℕ) {x : S} (hx : x ∈ J) : d n x = (E.D x).val n := ite_eq_left hx
  refine ⟨⟨d, fun h ↦ ite_eq_right h, fun h ↦ (hd 0 h).trans (unit _),
    fun h ↦ (hd 1 h).trans (E.one h), ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩
  · intro n x hn hx
    rw [hd _ hx]
    exact E.mem hx hn
  · intro n a x hx
    rw [hd _ ((J).mul_mem_left a hx), hd _ hx, E.smul _ hx]
    rfl
  · intro n m x hx
    rw [hd _ hx, hd _ hx, hd _ hx, mul]
  · intro n x y hx hy
    simp only [hd _ ((J).add_mem hx hy), hd _ hx, hd _ hy, E.add _ _ hx hy, val_add]
  · intro n m x hm hx
    rw [hd _ hx, hd _ (E.mem hx (by omega : m ≠ 0)), hd _ hx, E.comp hx hm]
  · intro n x hx
    have he : E.D (φ x) = image γ φ ⟨x, hx⟩ := by
      simpa only [one_mul, one_scale] using E.base 1 ⟨x, hx⟩
    exact ((hd n (show φ x ∈ J from Ideal.mem_map_of_mem (algebraMap R S) hx)).trans
      (congrArg (fun z ↦ z.val n) he)).symm

end DPSeq

variable {R S : Type*} [CommRing R] [Algebra (𝓞 H) R] [CommRing S] [Algebra (𝓞 H) S]
    {I : Ideal R} (γ : RamifiedDividedPowers M I)

private theorem filtration_mul_le (a b : ℕ) :
    γ.dpFiltration a * γ.dpFiltration b ≤ γ.dpFiltration (a + b) := by
  rw [dpFiltration, dpFiltration, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨k, x, d, hx, hd, rfl⟩, _, ⟨l, y, e, hy, he, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨k + l, Fin.append x y, Fin.append d e, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (motive := fun j ↦ Fin.append x y j ∈ I) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact hx j
    · intro j
      rw [Fin.append_right]
      exact hy j
  · rw [Fin.sum_univ_add]
    simpa only [Fin.append_left, Fin.append_right] using Nat.add_le_add hd he
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

private theorem filtration_map_mul (f : R →+* S) {a b : ℕ} {x y : S}
    (hx : x ∈ (γ.dpFiltration a).map f) (hy : y ∈ (γ.dpFiltration b).map f) :
    x * y ∈ (γ.dpFiltration (a + b)).map f := by
  apply Ideal.map_mono (filtration_mul_le γ a b)
  rw [Ideal.map_mul]
  exact Ideal.mul_mem_mul hx hy

variable [Algebra R S] [IsScalarTower (𝓞 H) R S]

local notation "ψ" => IsScalarTower.toAlgHom (𝓞 H) R S
local notation "K" => I.map (algebraMap R S)

private theorem extension_filtration {η : RamifiedDividedPowers M K} (h : γ.IsDPMorphism η ψ)
    {x : S} (hx : x ∈ K) : ∀ n, η.dpow n x ∈ (γ.dpFiltration n).map (ψ).toRingHom := by
  refine DPSeq.map_induct (H := H) (P := fun x : S ↦
    ∀ n, η.dpow n x ∈ (γ.dpFiltration n).map (ψ).toRingHom) ?_ ?_ hx
  · intro a y n
    have hy : ψ y.val ∈ K := Ideal.mem_map_of_mem (algebraMap R S) y.property
    rw [η.dpow_mul hy, ← h.2 _ _ y.property]
    apply Ideal.mul_mem_left
    apply Ideal.mem_map_of_mem
    refine Ideal.subset_span ⟨1, fun _ ↦ y.val, fun _ ↦ n, fun _ ↦ y.property, ?_, ?_⟩
    · rw [Fin.sum_univ_one]
    · rw [Fin.prod_univ_one]
  · intro u v hu hv iu iv n
    rw [η.dpow_add hu hv]
    refine Ideal.sum_mem _ fun k hk ↦ Ideal.mul_mem_left _ _ ?_
    rw [← Finset.mem_antidiagonal.mp hk]
    exact filtration_map_mul γ _ (iu _) (iv _)

private theorem extension_bound {η : RamifiedDividedPowers M K} (h : γ.IsDPMorphism η ψ)
    (r : ℕ) (hr : γ.factorialFiltration r = ⊥) : η.factorialFiltration r = ⊥ := by
  let f := (ψ).toRingHom
  have hfil : η.dpFiltration r ≤ (γ.dpFiltration r).map f := by
    rw [dpFiltration, Ideal.span_le]
    rintro _ ⟨k, x, d, hx, hd, rfl⟩
    have hprod (s : Finset (Fin k)) : (∏ i ∈ s, η.dpow (d i) (x i)) ∈
        (γ.dpFiltration (∑ i ∈ s, d i)).map f := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, ← map_one f]
        apply Ideal.mem_map_of_mem
        refine Ideal.subset_span ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, Nat.zero_le _, ?_⟩
        rw [Finset.univ_eq_empty, Finset.prod_empty]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        exact filtration_map_mul γ _ (extension_filtration γ h (hx i) _) ih
    have hle : γ.dpFiltration (∑ i, d i) ≤ γ.dpFiltration r := by
      apply Ideal.span_mono
      rintro _ ⟨j, y, e, hy, he, rfl⟩
      exact ⟨j, y, e, hy, hd.trans he, rfl⟩
    exact Ideal.map_mono hle (hprod Finset.univ)
  have he : (γ.factorialFiltration r).map f = ⊥ := by rw [hr, Ideal.map_bot]
  rw [factorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    show f (algebraMap (𝓞 H) R (scalarFactorial M r)) = _ from
      (ψ).commutes (scalarFactorial M r)] at he
  exact le_bot_iff.mp ((Ideal.mul_mono_right hfil).trans he.le)

private theorem extension_unique {η ε : RamifiedDividedPowers M K}
    (hη : γ.IsDPMorphism η ψ) (hε : γ.IsDPMorphism ε ψ) : η = ε := by
  have h (x : S) (hx : x ∈ K) : ∀ n, η.dpow n x = ε.dpow n x := by
    refine DPSeq.map_induct (H := H) (P := fun x : S ↦ ∀ n, η.dpow n x = ε.dpow n x)
      ?_ ?_ hx
    · intro a y n
      have hy : ψ y.val ∈ K := Ideal.mem_map_of_mem (algebraMap R S) y.property
      rw [η.dpow_mul hy, ε.dpow_mul hy, ← hη.2 _ _ y.property, ← hε.2 _ _ y.property]
    · intro u v hu hv iu iv n
      simp only [η.dpow_add hu hv, ε.dpow_add hu hv, iu, iv]
  have hfun : η.dpow = ε.dpow := by
    funext n x
    by_cases hx : x ∈ K
    · exact h x hx n
    · rw [η.dpow_null hx, ε.dpow_null hx]
  cases η
  cases ε
  congr

end ExtensionHelpers

/-- Paper: Complete III.4.2.3.2, p. 316. Unique extension of `A`-divided powers along a flat
algebra extension `T → T'`, preserving the factorial bound `c_r I^{⟨r⟩} = 0`. -/
theorem existsUnique_extend_flat {M : IntegralModel c} {T T' : Type*} [CommRing T] [Algebra (𝓞 H) T]
    [CommRing T'] [Algebra (𝓞 H) T'] [Algebra T T'] [IsScalarTower (𝓞 H) T T']
    (hflat : Module.Flat T T') {I : Ideal T} (γ : RamifiedDividedPowers M I) :
    ∃! δ : RamifiedDividedPowers M (I.map (algebraMap T T')),
      γ.IsDPMorphism δ (IsScalarTower.toAlgHom (𝓞 H) T T') ∧
      ∀ r : ℕ, γ.factorialFiltration r = ⊥ → δ.factorialFiltration r = ⊥ := by
  obtain ⟨D, hb, ha⟩ := DPSeq.extension_data γ hflat
  let E : DPSeq.Extension γ T' := ⟨D, hb, ha⟩
  obtain ⟨δ, hδ⟩ := E.powers
  exact ⟨δ, ⟨hδ, extension_bound γ hδ⟩, fun _ h ↦ extension_unique γ h.1 hδ⟩

end RamifiedDividedPowers

/-! ### Universal bounded `A`-divided envelopes and the smooth fraction description `(III.4.2.3.4)` -/

/-- Paper: Complete III.4.2.3.2, (III.4.2.3.4), p. 317; III.4.2.3.4, p. 318. Universal property of
the `A`-divided envelope `D` of `(P, J)` with bound `c_r I^{⟨r⟩} = 0` (`r ≥ 1`), valid for all
target `A`-divided pairs `(T, K, δ)` (possibly with torsion). -/
@[expose] def IsUniversalRamifiedDPEnvelope.{u} {P D : Type u} [CommRing P] [Algebra (𝓞 H) P]
    [CommRing D] [Algebra (𝓞 H) D] (J : Ideal P) (r : ℕ+) (I : Ideal D)
    (γ : RamifiedDividedPowers M I) (φ : P →ₐ[𝓞 H] D) : Prop :=
  (∃ hJ : J.map φ.toRingHom ≤ I,
    Function.Bijective (Ideal.quotientMap I φ.toRingHom (Ideal.map_le_iff_le_comap.mp hJ))) ∧
  γ.factorialFiltration r.val = ⊥ ∧
  ∀ (T : Type u) [CommRing T] [Algebra (𝓞 H) T] (K : Ideal T) (δ : RamifiedDividedPowers M K),
    δ.factorialFiltration r.val = ⊥ →
    ∀ g : P →ₐ[𝓞 H] T, J.map g.toRingHom ≤ K →
      ∃! ψ : D →ₐ[𝓞 H] T, ψ.comp φ = g ∧ γ.IsDPMorphism δ ψ

/-- Paper: Complete III.4.2.3.4, p. 319. Compatible universal `A`-divided envelope over a
`B`-algebra `B_0` carrying an `A`-divided ideal `(J_0, γ_0)` annihilating `P / J`. -/
@[expose] def IsUniversalCompatibleRamifiedDPEnvelope.{u} {B₀ P D : Type u}
    [CommRing B₀] [Algebra (𝓞 H) B₀]
    [CommRing P] [Algebra (𝓞 H) P] [Algebra B₀ P] [IsScalarTower (𝓞 H) B₀ P]
    [CommRing D] [Algebra (𝓞 H) D] [Algebra B₀ D] [IsScalarTower (𝓞 H) B₀ D]
    {J₀ : Ideal B₀} (γ₀ : RamifiedDividedPowers M J₀)
    (J : Ideal P) (r : ℕ+) (I : Ideal D) (γ : RamifiedDividedPowers M I)
    (φ : P →ₐ[B₀] D) : Prop :=
  (∃ hJ : J.map φ.toRingHom ≤ I,
    Function.Bijective (Ideal.quotientMap I φ.toRingHom (Ideal.map_le_iff_le_comap.mp hJ))) ∧
  γ₀.IsDPMorphism γ (IsScalarTower.toAlgHom (𝓞 H) B₀ D) ∧
  γ.factorialFiltration r.val = ⊥ ∧
  ∀ (T : Type u) [CommRing T] [Algebra (𝓞 H) T] [Algebra B₀ T] [IsScalarTower (𝓞 H) B₀ T]
    (K : Ideal T) (δ : RamifiedDividedPowers M K),
    γ₀.IsDPMorphism δ (IsScalarTower.toAlgHom (𝓞 H) B₀ T) →
    δ.factorialFiltration r.val = ⊥ →
    ∀ g : P →ₐ[B₀] T, J.map g.toRingHom ≤ K →
      ∃! ψ : D →ₐ[B₀] T, ψ.comp φ = g ∧
        γ.IsDPMorphism δ (ψ.restrictScalars (𝓞 H))

section EnvelopeConstruction

universe u v

variable {B₀ : Type v} {P : Type u} [CommRing B₀] [Algebra (𝓞 H) B₀]
variable [CommRing P] [Algebra (𝓞 H) P] [Algebra B₀ P] [IsScalarTower (𝓞 H) B₀ P]
variable {J₀ : Ideal B₀} (γ₀ : RamifiedDividedPowers M J₀) (J : Ideal P) (r : ℕ+)

/-- A bounded target together with a compatible map from the presented algebra. -/
private structure EnvelopeTest where
  T : Type u
  [ring : CommRing T]
  [base : Algebra (𝓞 H) T]
  [relativeBase : Algebra B₀ T]
  [tower : IsScalarTower (𝓞 H) B₀ T]
  ideal : Ideal T
  powers : RamifiedDividedPowers M ideal
  map : P →ₐ[B₀] T
  map_le : J.map map.toRingHom ≤ ideal
  compatible : γ₀.IsDPMorphism powers (IsScalarTower.toAlgHom (𝓞 H) B₀ T)
  bound : powers.factorialFiltration r.val = ⊥

attribute [local instance] EnvelopeTest.ring EnvelopeTest.base EnvelopeTest.relativeBase
  EnvelopeTest.tower

variable {M γ₀ J r}

local notation "Poly" => MvPolynomial (ℕ+ × J) P

private def EnvelopeTest.eval (t : EnvelopeTest M γ₀ J r) : Poly →ₐ[B₀] t.T where
  __ := MvPolynomial.eval₂Hom t.map.toRingHom
    (fun k : ℕ+ × J ↦ t.powers.dpow k.1.val (t.map k.2.val))
  commutes' b := by
    rw [IsScalarTower.algebraMap_apply B₀ P Poly, MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans (t.map.commutes b)

private theorem EnvelopeTest.eval_C (t : EnvelopeTest M γ₀ J r) (p : P) :
    t.eval (MvPolynomial.C p) = t.map p :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem EnvelopeTest.eval_X (t : EnvelopeTest M γ₀ J r) (k : ℕ+ × J) :
    t.eval (MvPolynomial.X k) = t.powers.dpow k.1.val (t.map k.2.val) :=
  MvPolynomial.eval₂Hom_X' _ _ _

variable (J) in
private def envelopePolynomialIdeal : Ideal Poly :=
  Ideal.span (Set.range MvPolynomial.X ∪ MvPolynomial.C '' (J : Set P))

variable (J) in
private theorem envelopePolynomialIdeal_C {p : P} (hp : p ∈ J) :
    MvPolynomial.C p ∈ envelopePolynomialIdeal J :=
  Ideal.subset_span (Or.inr ⟨p, hp, rfl⟩)

variable (J) in
private theorem envelopePolynomialIdeal_X (k : ℕ+ × J) :
    MvPolynomial.X k ∈ envelopePolynomialIdeal J :=
  Ideal.subset_span (Or.inl ⟨k, rfl⟩)

private theorem EnvelopeTest.eval_mem (t : EnvelopeTest M γ₀ J r)
    {p : Poly} (hp : p ∈ envelopePolynomialIdeal J) : t.eval p ∈ t.ideal := by
  refine (Ideal.span_le.mpr ?_ : envelopePolynomialIdeal J ≤ t.ideal.comap t.eval.toRingHom) hp
  rintro _ (⟨k, rfl⟩ | ⟨p, hp, rfl⟩)
  · have hk : t.map k.2.val ∈ t.ideal := t.map_le (Ideal.mem_map_of_mem t.map.toRingHom k.2.property)
    exact Ideal.mem_comap.mpr (t.eval_X k ▸ t.powers.dpow_mem k.1.pos.ne' hk)
  · have hp' : t.map p ∈ t.ideal := t.map_le (Ideal.mem_map_of_mem t.map.toRingHom hp)
    exact Ideal.mem_comap.mpr (t.eval_C p ▸ hp')

private theorem EnvelopeTest.eval_algebraMap (t : EnvelopeTest M γ₀ J r) (b : 𝓞 H) :
    t.eval (algebraMap (𝓞 H) Poly b) = algebraMap (𝓞 H) t.T b :=
  (t.eval.restrictScalars (𝓞 H)).commutes b

private theorem envelopePolynomial_dpow {p : Poly} (hp : p ∈ envelopePolynomialIdeal J) :
    ∀ n : ℕ, ∃ q : Poly, (n ≠ 0 → q ∈ envelopePolynomialIdeal J) ∧
      ∀ t : EnvelopeTest M γ₀ J r, t.eval q = t.powers.dpow n (t.eval p) := by
  classical
  let L := envelopePolynomialIdeal J
  refine Submodule.span_induction (p := fun p _ ↦ ∀ n : ℕ,
    ∃ q : Poly, (n ≠ 0 → q ∈ L) ∧
      ∀ t : EnvelopeTest M γ₀ J r, t.eval q = t.powers.dpow n (t.eval p))
    ?_ ?_ ?_ ?_ hp
  · rintro _ (⟨k, rfl⟩ | ⟨p, hp, rfl⟩) n
    · rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨1, fun h ↦ (h rfl).elim, fun t ↦
          (map_one t.eval).trans (t.powers.dpow_zero (t.eval_mem (envelopePolynomialIdeal_X J k))).symm⟩
      · let q : ℕ+ × J := (⟨n * k.1.val, Nat.mul_pos (Nat.pos_of_ne_zero hn) k.1.pos⟩, k.2)
        refine ⟨algebraMap (𝓞 H) Poly (ramifiedCompCoeff M n k.1.val k.1.pos) * MvPolynomial.X q,
          fun _ ↦ L.mul_mem_left _ (envelopePolynomialIdeal_X J q), fun t ↦ ?_⟩
        have hk : t.map k.2.val ∈ t.ideal := t.map_le (Ideal.mem_map_of_mem t.map.toRingHom k.2.property)
        rw [map_mul, t.eval_algebraMap, t.eval_X q, t.eval_X k, t.powers.dpow_comp k.1.pos hk]
        rfl
    · rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨1, fun h ↦ (h rfl).elim, fun t ↦
          (map_one t.eval).trans (t.powers.dpow_zero (t.eval_mem (envelopePolynomialIdeal_C J hp))).symm⟩
      · let q : ℕ+ × J := (⟨n, Nat.pos_of_ne_zero hn⟩, ⟨p, hp⟩)
        exact ⟨MvPolynomial.X q, fun _ ↦ envelopePolynomialIdeal_X J q, fun t ↦
          (t.eval_X q).trans (congrArg (t.powers.dpow n) (t.eval_C p).symm)⟩
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨1, fun h ↦ (h rfl).elim, fun t ↦ ?_⟩
      rw [map_one, map_zero, t.powers.dpow_zero t.ideal.zero_mem]
    · refine ⟨0, fun _ ↦ L.zero_mem, fun t ↦ ?_⟩
      rw [map_zero, dpow_at_zero, ite_eq_right hn]
  · intro x y hx hy ihx ihy n
    choose a ha ha' using ihx
    choose b hb hb' using ihy
    refine ⟨∑ k ∈ Finset.antidiagonal n, algebraMap (𝓞 H) Poly (ramifiedAddCoeff M k.1 k.2) *
      (a k.1 * b k.2), fun hn ↦ L.sum_mem fun k hk ↦ L.mul_mem_left _ ?_, fun t ↦ ?_⟩
    · by_cases h : k.1 = 0
      · exact L.mul_mem_left _ (hb _ (by have := Finset.mem_antidiagonal.mp hk; omega))
      · exact L.mul_mem_right _ (ha _ h)
    · rw [map_sum, map_add, t.powers.dpow_add (t.eval_mem hx) (t.eval_mem hy)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, t.eval_algebraMap, ha', hb']
  · intro a x hx ih n
    obtain ⟨y, hy, he⟩ := ih n
    refine ⟨a ^ n * y, fun hn ↦ L.mul_mem_left _ (hy hn), fun t ↦ ?_⟩
    rw [smul_eq_mul, map_mul, map_pow, he, map_mul, t.powers.dpow_mul (t.eval_mem hx)]

variable (M γ₀ J r) in
/-- The ideal of polynomials that vanish under evaluation in every bounded target. -/
private def envelopeRelations : Ideal Poly :=
  sInf (Set.range fun t : EnvelopeTest M γ₀ J r ↦ RingHom.ker t.eval.toRingHom)

private theorem mem_envelopeRelations {p : Poly} :
    p ∈ envelopeRelations M γ₀ J r ↔ ∀ t : EnvelopeTest M γ₀ J r, t.eval p = 0 := by
  rw [envelopeRelations, Ideal.mem_sInf]
  exact ⟨fun h t ↦ h ⟨t, rfl⟩, by rintro h _ ⟨t, rfl⟩; exact h t⟩

private theorem envelopePowers {D : Type u} [CommRing D] [Algebra (𝓞 H) D] [Algebra B₀ D]
    [IsScalarTower (𝓞 H) B₀ D] (I : Ideal D) (e : ∀ t : EnvelopeTest M γ₀ J r, D →ₐ[B₀] t.T)
    (hsep : ∀ x y : D, (∀ t, e t x = e t y) → x = y)
    (hmap : ∀ t x, x ∈ I → e t x ∈ t.ideal)
    (hclosed : ∀ n x, x ∈ I → ∃ y, (n ≠ 0 → y ∈ I) ∧
      ∀ t, e t y = t.powers.dpow n (e t x)) :
    ∃ δ : RamifiedDividedPowers M I,
      ∀ t, δ.IsDPMorphism t.powers ((e t).restrictScalars (𝓞 H)) := by
  classical
  let d (n : ℕ) (x : D) := if hx : x ∈ I then (hclosed n x hx).choose else 0
  have hd (n : ℕ) (x : D) (hx : x ∈ I) (t : EnvelopeTest M γ₀ J r) :
      e t (d n x) = t.powers.dpow n (e t x) := by
    simpa only [d, dite_eq_left hx] using (hclosed n x hx).choose_spec.2 t
  have hm (n : ℕ) (x : D) (hn : n ≠ 0) (hx : x ∈ I) : d n x ∈ I := by
    simpa only [d, dite_eq_left hx] using (hclosed n x hx).choose_spec.1 hn
  have hc (t : EnvelopeTest M γ₀ J r) (b : 𝓞 H) :
      e t (algebraMap (𝓞 H) D b) = algebraMap (𝓞 H) t.T b :=
    ((e t).restrictScalars (𝓞 H)).commutes b
  refine ⟨{ dpow := d
            dpow_null := fun hx ↦ dite_eq_right hx
            dpow_zero := ?_
            dpow_one := ?_
            dpow_mem := fun hn hx ↦ hm _ _ hn hx
            dpow_mul := ?_
            mul_dpow := ?_
            dpow_add := ?_
            dpow_comp := ?_ },
    fun t ↦ ⟨Ideal.map_le_iff_le_comap.mpr (hmap t), fun n x hx ↦ hd n x hx t⟩⟩
  · intro x hx
    exact hsep _ _ fun t ↦ by rw [hd 0 x hx, map_one, t.powers.dpow_zero (hmap t x hx)]
  · intro x hx
    exact hsep _ _ fun t ↦ by rw [hd 1 x hx, t.powers.dpow_one (hmap t x hx)]
  · intro n a x hx
    exact hsep _ _ fun t ↦ by
      rw [hd _ _ (I.mul_mem_left a hx), map_mul, map_mul, map_pow, hd _ _ hx,
        t.powers.dpow_mul (hmap t x hx)]
  · intro n m x hx
    exact hsep _ _ fun t ↦ by
      simp only [map_mul, hd _ _ hx, hc, t.powers.mul_dpow (hmap t x hx)]
  · intro n x y hx hy
    exact hsep _ _ fun t ↦ by
      simp only [hd _ _ (I.add_mem hx hy), map_add, t.powers.dpow_add (hmap t x hx) (hmap t y hy),
        map_sum, map_mul, hc, hd _ _ hx, hd _ _ hy]
  · intro n m x hm' hx
    exact hsep _ _ fun t ↦ by
      rw [hd _ _ (hm m x (Nat.ne_of_gt hm') hx), hd _ _ hx, map_mul, hc, hd _ _ hx,
        t.powers.dpow_comp hm' (hmap t x hx)]

private theorem envelopePowers_factorial_bound {D : Type u} [CommRing D] [Algebra (𝓞 H) D]
    [Algebra B₀ D] [IsScalarTower (𝓞 H) B₀ D] {I : Ideal D} (δ : RamifiedDividedPowers M I)
    (e : ∀ t : EnvelopeTest M γ₀ J r, D →ₐ[B₀] t.T)
    (hsep : ∀ x y : D, (∀ t, e t x = e t y) → x = y)
    (hd : ∀ t, δ.IsDPMorphism t.powers ((e t).restrictScalars (𝓞 H))) :
    δ.factorialFiltration r.val = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [RamifiedDividedPowers.factorialFiltration, Ideal.mem_span_singleton_mul] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  apply Ideal.mem_bot.mpr (hsep _ _ fun t ↦ ?_)
  have he : δ.dpFiltration r.val ≤ (t.powers.dpFiltration r.val).comap (e t).toRingHom := by
    rw [RamifiedDividedPowers.dpFiltration, Ideal.span_le]
    rintro _ ⟨k, x, n, hx, hn, rfl⟩
    refine Ideal.mem_comap.mpr ?_
    change e t (∏ i, δ.dpow (n i) (x i)) ∈ t.powers.dpFiltration r.val
    rw [map_prod]
    refine Ideal.subset_span ⟨k, fun i ↦ e t (x i), n,
      fun i ↦ (hd t).1 (Ideal.mem_map_of_mem _ (hx i)), hn, ?_⟩
    exact Finset.prod_congr rfl fun i _ ↦ (hd t).2 _ _ (hx i)
  rw [map_zero, ← Ideal.mem_bot, ← t.bound, RamifiedDividedPowers.factorialFiltration,
    Ideal.mem_span_singleton_mul]
  have hc := ((e t).restrictScalars (𝓞 H)).commutes (scalarFactorial M r.val)
  exact ⟨e t y, he hy, by rw [map_mul]; exact congrArg (· * e t y) hc.symm⟩

private theorem envelopePowers_extends_base {D : Type u} [CommRing D] [Algebra (𝓞 H) D]
    [Algebra B₀ D] [IsScalarTower (𝓞 H) B₀ D] {I : Ideal D} (δ : RamifiedDividedPowers M I)
    (e : ∀ t : EnvelopeTest M γ₀ J r, D →ₐ[B₀] t.T)
    (hsep : ∀ x y : D, (∀ t, e t x = e t y) → x = y)
    (hd : ∀ t, δ.IsDPMorphism t.powers ((e t).restrictScalars (𝓞 H)))
    (hm : ∀ x ∈ J₀, algebraMap B₀ D x ∈ I) :
    γ₀.IsDPMorphism δ (IsScalarTower.toAlgHom (𝓞 H) B₀ D) := by
  refine ⟨Ideal.map_le_iff_le_comap.mpr hm, fun n x hx ↦ hsep _ _ fun t ↦ ?_⟩
  have hc (b : B₀) : e t (algebraMap B₀ D b) = algebraMap B₀ t.T b := (e t).commutes b
  have he : e t (δ.dpow n (algebraMap B₀ D x)) =
      t.powers.dpow n (e t (algebraMap B₀ D x)) := (hd t).2 n _ (hm x hx)
  simp only [IsScalarTower.toAlgHom_apply, he, hc]
  exact t.compatible.2 n x hx

private def quotientEnvelopeTest (hJ₀ : J₀.map (algebraMap B₀ P) ≤ J) :
    EnvelopeTest M γ₀ J r where
  T := P ⧸ J
  ideal := ⊥
  powers := RamifiedDividedPowers.bot M (P ⧸ J)
  map := Ideal.Quotient.mkₐ B₀ J
  map_le := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact fun _ hx ↦ Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  compatible := by
    let f := IsScalarTower.toAlgHom (𝓞 H) B₀ (P ⧸ J)
    have hz (x : B₀) (hx : x ∈ J₀) : f x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJ₀ (Ideal.mem_map_of_mem _ hx))
    refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ Ideal.mem_bot.mpr (hz x hx)), ?_⟩
    intro n x hx
    rw [hz x hx, dpow_at_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [γ₀.dpow_zero hx, map_one, ite_eq_left rfl]
    · rw [ite_eq_right hn]
      exact hz _ (γ₀.dpow_mem hn hx)
  bound := le_antisymm
    (Ideal.mul_le_right.trans (RamifiedDividedPowers.dpFiltration_le_ideal _ r.pos)) bot_le

private theorem envelope_quotient_bijective {D : Type u} [CommRing D] [Algebra B₀ D]
    (q : Poly →ₐ[B₀] D) (hq : Function.Surjective q)
    (e₀ : D →ₐ[B₀] P ⧸ J)
    (he₀ : ∀ p, e₀ (q (MvPolynomial.C p)) = Ideal.Quotient.mk J p)
    (hzero : ∀ d ∈ (envelopePolynomialIdeal J).map q.toRingHom, e₀ d = 0) :
    let I := (envelopePolynomialIdeal J).map q.toRingHom
    let φ := q.comp (IsScalarTower.toAlgHom B₀ P Poly)
    ∀ hJ : J ≤ I.comap φ.toRingHom,
      Function.Bijective (Ideal.quotientMap I φ.toRingHom hJ) := by
  intro I φ hJ
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq] at hxy
    have hφ (p : P) : e₀ (φ.toRingHom p) = Ideal.Quotient.mk J p := he₀ p
    have hz : e₀ (φ.toRingHom x - φ.toRingHom y) = 0 := hzero _ hxy
    rw [map_sub, hφ x, hφ y, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hz
    exact Ideal.Quotient.eq.mpr hz
  · intro z
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := hq d
    let f := (Ideal.Quotient.mk I).comp q.toRingHom
    have hf : f = f.comp (MvPolynomial.C.comp MvPolynomial.constantCoeff) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_C]
      · intro k
        simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem _ (envelopePolynomialIdeal_X J k))
    exact ⟨Ideal.Quotient.mk J (MvPolynomial.constantCoeff p), (DFunLike.congr_fun hf p).symm⟩

private theorem existsCompatibleEnvelope (hJ₀ : J₀.map (algebraMap B₀ P) ≤ J) :
    let K := envelopeRelations M γ₀ J r
    let D := Poly ⧸ K
    let q := Ideal.Quotient.mkₐ B₀ K
    let I := (envelopePolynomialIdeal J).map q.toRingHom
    let φ := q.comp (IsScalarTower.toAlgHom B₀ P Poly)
    ∃ δ : RamifiedDividedPowers M (I : Ideal D),
      (∃ hJ : J.map φ.toRingHom ≤ I, Function.Bijective
        (Ideal.quotientMap I φ.toRingHom (Ideal.map_le_iff_le_comap.mp hJ))) ∧
      γ₀.IsDPMorphism δ (IsScalarTower.toAlgHom (𝓞 H) B₀ D) ∧
      δ.factorialFiltration r.val = ⊥ ∧
      ∀ (T : Type u) [CommRing T] [Algebra (𝓞 H) T] [Algebra B₀ T]
        [IsScalarTower (𝓞 H) B₀ T] (I' : Ideal T) (δ' : RamifiedDividedPowers M I'),
        γ₀.IsDPMorphism δ' (IsScalarTower.toAlgHom (𝓞 H) B₀ T) →
        δ'.factorialFiltration r.val = ⊥ → ∀ f : P →ₐ[B₀] T, J.map f.toRingHom ≤ I' →
          ∃! ψ : D →ₐ[B₀] T, ψ.comp φ = f ∧ δ.IsDPMorphism δ' (ψ.restrictScalars (𝓞 H)) := by
  intro K D q I φ
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  let e (t : EnvelopeTest M γ₀ J r) :=
    Ideal.Quotient.liftₐ K t.eval fun _ h ↦ mem_envelopeRelations.mp h t
  have he (t : EnvelopeTest M γ₀ J r) (p : Poly) : e t (q p) = t.eval p := rfl
  have hsep (x y : D) (hxy : ∀ t, e t x = e t y) : x = y := by
    obtain ⟨p, rfl⟩ := hq x
    obtain ⟨q', rfl⟩ := hq y
    refine Ideal.Quotient.eq.mpr (mem_envelopeRelations.mpr fun t ↦ ?_)
    rw [map_sub, ← he, ← he, hxy t, sub_self]
  have hmap (t : EnvelopeTest M γ₀ J r) (x : D) (hx : x ∈ I) : e t x ∈ t.ideal := by
    obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective q.toRingHom hq).mp hx
    exact t.eval_mem hp
  have hclosed (n : ℕ) (x : D) (hx : x ∈ I) : ∃ y : D, (n ≠ 0 → y ∈ I) ∧
      ∀ t, e t y = t.powers.dpow n (e t x) := by
    obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective q.toRingHom hq).mp hx
    obtain ⟨y, hy, hey⟩ := envelopePolynomial_dpow (γ₀ := γ₀) (r := r) hp n
    exact ⟨q y, fun hn ↦ Ideal.mem_map_of_mem _ (hy hn), hey⟩
  obtain ⟨δ, hδ⟩ := envelopePowers I e hsep hmap hclosed
  have hd (t : EnvelopeTest M γ₀ J r) (n : ℕ) (x : D) (hx : x ∈ I) :
      e t (δ.dpow n x) = t.powers.dpow n (e t x) := (hδ t).2 n x hx
  have hφ (p : P) : φ p = q (MvPolynomial.C p) := rfl
  have heφ (t : EnvelopeTest M γ₀ J r) (p : P) : e t (φ p) = t.map p :=
    (he t _).trans (t.eval_C p)
  have hJ : J.map φ.toRingHom ≤ I :=
    Ideal.map_le_iff_le_comap.mpr fun p hp ↦ Ideal.mem_map_of_mem _ (envelopePolynomialIdeal_C J hp)
  have hm (x : B₀) (hx : x ∈ J₀) : algebraMap B₀ D x ∈ I := by
    rw [← φ.commutes x]
    exact hJ (Ideal.mem_map_of_mem φ.toRingHom
      (hJ₀ (Ideal.mem_map_of_mem (algebraMap B₀ P) hx)))
  let t₀ := quotientEnvelopeTest (M := M) (γ₀ := γ₀) (r := r) hJ₀
  refine ⟨δ, ⟨hJ, envelope_quotient_bijective q hq (e t₀) (heφ t₀) (hmap t₀) _⟩,
    envelopePowers_extends_base δ e hsep hδ hm,
    envelopePowers_factorial_bound δ e hsep hδ, ?_⟩
  · intro T _ _ _ _ I' δ' hcompat hbound f hf
    let t : EnvelopeTest M γ₀ J r := ⟨T, I', δ', f, hf, hcompat, hbound⟩
    refine ⟨e t, ⟨AlgHom.ext (heφ t), hδ t⟩, ?_⟩
    rintro ψ ⟨hψ, hψ'⟩
    have hψφ (x : P) : ψ (φ x) = f x := DFunLike.congr_fun hψ x
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro p
      exact (hψφ p).trans (heφ t p).symm
    · intro k
      have hk : φ k.2.val ∈ I := hJ (Ideal.mem_map_of_mem φ.toRingHom k.2.property)
      have hgen : q (MvPolynomial.X k) = δ.dpow k.1.val (φ k.2.val) := by
        apply hsep
        intro t'
        rw [he, t'.eval_X, hd _ _ _ hk, heφ]
      calc
        ψ (q (MvPolynomial.X k)) = ψ (δ.dpow k.1.val (φ k.2.val)) := congrArg ψ hgen
        _ = δ'.dpow k.1.val (f k.2.val) := by
          exact ((hψ'.2 _ _ hk).trans (congrArg (δ'.dpow k.1.val) (hψφ k.2.val)))
        _ = e t (q (MvPolynomial.X k)) := (t.eval_X k).symm

end EnvelopeConstruction

/-- Paper: Complete III.4.2.3.4, p. 318. Existence of the universal bounded `A`-divided envelope
of any pair `(P, J)` over `B` at level `r ≥ 1`. -/
theorem exists_universalRamifiedDPEnvelope.{u} {P : Type u} [CommRing P] [Algebra (𝓞 H) P]
    (J : Ideal P) (r : ℕ+) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra (𝓞 H) D) (I : Ideal D)
      (γ : RamifiedDividedPowers M I) (φ : P →ₐ[𝓞 H] D),
      IsUniversalRamifiedDPEnvelope M J r I γ φ := by
  let basePowers := RamifiedDividedPowers.bot M (𝓞 H)
  have hJ₀ : (⊥ : Ideal (𝓞 H)).map (algebraMap (𝓞 H) P) ≤ J := by
    rw [Ideal.map_bot]
    exact bot_le
  obtain ⟨δ, hquot, _, hbound, htest⟩ :=
    existsCompatibleEnvelope (γ₀ := basePowers) (r := r) hJ₀
  refine ⟨_, inferInstance, inferInstance, _, δ, _, hquot, hbound, ?_⟩
  intro T _ _ I η hη f hf
  have hbase : basePowers.IsDPMorphism η (IsScalarTower.toAlgHom (𝓞 H) (𝓞 H) T) := by
    refine ⟨by rw [Ideal.map_bot]; exact bot_le, fun n x hx ↦ ?_⟩
    rw [Ideal.mem_bot] at hx
    subst x
    rw [dpow_at_zero, map_zero, dpow_at_zero]
    split_ifs <;> first | exact map_zero _ | exact map_one _
  exact htest T I η hbase hη f hf

/-- Paper: Complete III.4.2.3.4, p. 319. Existence of the compatible universal bounded `A`-divided
envelope over any `B`-algebra `B_0` with an `A`-divided ideal `(J_0, γ_0)` annihilating `P / J`. -/
theorem exists_universalCompatibleRamifiedDPEnvelope.{u} {B₀ P : Type u}
    [CommRing B₀] [Algebra (𝓞 H) B₀]
    [CommRing P] [Algebra (𝓞 H) P] [Algebra B₀ P] [IsScalarTower (𝓞 H) B₀ P]
    {J₀ : Ideal B₀} (γ₀ : RamifiedDividedPowers M J₀)
    (J : Ideal P) (hJ₀ : J₀.map (algebraMap B₀ P) ≤ J) (r : ℕ+) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra (𝓞 H) D) (_ : Algebra B₀ D)
      (_ : IsScalarTower (𝓞 H) B₀ D) (I : Ideal D)
      (γ : RamifiedDividedPowers M I) (φ : P →ₐ[B₀] D),
      IsUniversalCompatibleRamifiedDPEnvelope M γ₀ J r I γ φ := by
  obtain ⟨δ, hδ⟩ := existsCompatibleEnvelope (γ₀ := γ₀) (r := r) hJ₀
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, _, δ, _, hδ⟩

/-- Paper: Complete III.4.2.3.2, (III.4.2.3.4), p. 317. The order ideal
`N_r = D_0 ∩ J^r (P_0 ⊗_B H)` inside the special-fibre divided algebra `D_0 = ramifiedPDEnvelope M J`. -/
@[expose] def ramifiedPDOrderIdeal {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) (r : ℕ) : Ideal (ramifiedPDEnvelope M J) :=
  ((J ^ r).map (Algebra.TensorProduct.includeLeft :
    P₀ →ₐ[𝓞 H] TensorProduct (𝓞 H) P₀ H).toRingHom).comap (ramifiedPDEnvelope M J).val.toRingHom

/-- Paper: Complete III.4.2.3.2, (III.4.2.3.4), p. 317. The factorial-level ideal `c_r N_r`
inside `D_0 = ramifiedPDEnvelope M J`. -/
@[expose] def ramifiedPDLevelIdeal {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) (r : ℕ) : Ideal (ramifiedPDEnvelope M J) :=
  Ideal.span {algebraMap (𝓞 H) (ramifiedPDEnvelope M J) (scalarFactorial M r)} *
    ramifiedPDOrderIdeal M J r

/-- Paper: Complete III.4.2.3.2, (III.4.2.3.4), p. 317. The level-`r` quotient `D_0 / (c_r N_r)`
as a structured type (`CommRing` and `B`-algebra via `inferInstanceAs`). -/
@[expose] def ramifiedPDLevelQuot {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) (r : ℕ) : Type :=
  ramifiedPDEnvelope M J ⧸ ramifiedPDLevelIdeal M J r

instance instCommRingRamifiedPDLevelQuot {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) (r : ℕ) : CommRing (ramifiedPDLevelQuot M J r) :=
  inferInstanceAs (CommRing (ramifiedPDEnvelope M J ⧸ ramifiedPDLevelIdeal M J r))

instance instAlgebraBRamifiedPDLevelQuot {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) (r : ℕ) : Algebra (𝓞 H) (ramifiedPDLevelQuot M J r) :=
  inferInstanceAs (Algebra (𝓞 H) (ramifiedPDEnvelope M J ⧸ ramifiedPDLevelIdeal M J r))

/-- Paper: Complete III.4.2.3.2, (III.4.2.3.4), p. 317. Canonical `B`-algebra homomorphism
`P_0 → D_0 / (c_r N_r)`. -/
def polyToRamifiedPDLevelQuot {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) (r : ℕ) : P₀ →ₐ[𝓞 H] ramifiedPDLevelQuot M J r :=
  (Ideal.Quotient.mkₐ (𝓞 H) (ramifiedPDLevelIdeal M J r)).comp
    (IsScalarTower.toAlgHom (𝓞 H) P₀ (ramifiedPDEnvelope M J))

/-- Paper: Complete III.4.2.3.2, (III.4.2.3.4), p. 317. Characterizing evaluation of
`polyToRamifiedPDLevelQuot`. -/
theorem polyToRamifiedPDLevelQuot_apply {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) (r : ℕ) (x : P₀) :
    polyToRamifiedPDLevelQuot M J r x =
      Ideal.Quotient.mk (ramifiedPDLevelIdeal M J r) (algebraMap P₀ (ramifiedPDEnvelope M J) x) :=
  by rfl

section QuotientPowers

variable {M : IntegralModel c} {S T : Type} [CommRing S] [Algebra (𝓞 H) S]
    [CommRing T] [Algebra (𝓞 H) T] {I : Ideal S}
    (γ : RamifiedDividedPowers M I) (q : S →ₐ[𝓞 H] T)

-- Two representatives differ by an element with the same divided powers
-- modulo the kernel as zero. Compare the two addition formulas termwise.
private theorem powers_congr_quotient (hk : RingHom.ker q.toRingHom ≤ I)
    (hs : ∀ n : ℕ, n ≠ 0 → ∀ x, q x = 0 → q (γ.dpow n x) = 0)
    {x y : S} (hx : x ∈ I) (h : q x = q y) (n : ℕ) :
    q (γ.dpow n x) = q (γ.dpow n y) := by
  have hz : q (y - x) = 0 := (map_sub q _ _).trans (sub_eq_zero.mpr h.symm)
  have hm : y - x ∈ I := hk hz
  have hd (m) : q (γ.dpow m 0) = q (γ.dpow m (y - x)) := by
    rcases eq_or_ne m 0 with rfl | hn
    · rw [γ.dpow_zero I.zero_mem, γ.dpow_zero hm]
    · rw [hs m hn _ (map_zero q), hs m hn _ hz]
  calc
    _ = q (γ.dpow n (x + 0)) := by rw [add_zero]
    _ = q (γ.dpow n (x + (y - x))) := by
      simp only [γ.dpow_add hx I.zero_mem, γ.dpow_add hx hm, map_sum, map_mul, hd]
    _ = _ := by rw [add_sub_cancel]

private theorem quotient_powers (hq : Function.Surjective q)
    (hk : RingHom.ker q.toRingHom ≤ I)
    (hs : ∀ n : ℕ, n ≠ 0 → ∀ x, q x = 0 → q (γ.dpow n x) = 0) :
    ∃ δ : RamifiedDividedPowers M (I.map q.toRingHom), γ.IsDPMorphism δ q := by
  classical
  let K := I.map q.toRingHom
  have lift (x : T) (hx : x ∈ K) : ∃ y ∈ I, q y = x :=
    (Ideal.mem_map_iff_of_surjective _ hq).mp hx
  let d (n : ℕ) (x : T) := if h : x ∈ K then q (γ.dpow n (lift x h).choose) else 0
  have hd (n : ℕ) {x : S} (hx : x ∈ I) : d n (q x) = q (γ.dpow n x) := by
    have hm : q x ∈ K := Ideal.mem_map_of_mem _ hx
    simp only [d, dite_eq_left hm]
    exact powers_congr_quotient γ q hk hs (lift _ hm).choose_spec.1 (lift _ hm).choose_spec.2 _
  refine ⟨⟨d, fun hx ↦ dite_eq_right hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    le_rfl, fun n x hx ↦ (hd n hx).symm⟩
  · intro x hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx, γ.dpow_zero hx, map_one]
  · intro x hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx, γ.dpow_one hx]
  · intro n x hn hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx]
    exact Ideal.mem_map_of_mem _ (γ.dpow_mem hn hx)
  · intro n a x hxq
    obtain ⟨a, rfl⟩ := hq a
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [← map_mul, hd _ (I.mul_mem_left a hx), γ.dpow_mul hx, hd _ hx, map_mul, map_pow]
  · intro n m x hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    simp only [hd _ hx, ← map_mul, γ.mul_dpow hx]
    rw [map_mul, q.commutes]
  · intro n x y hxq hyq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    obtain ⟨y, hy, rfl⟩ := lift y hyq
    rw [← map_add, hd _ (I.add_mem hx hy), γ.dpow_add hx hy]
    simp only [hd _ hx, hd _ hy, map_sum, map_mul, q.commutes]
  · intro n m x hm hxq
    obtain ⟨x, hx, rfl⟩ := lift x hxq
    rw [hd _ hx, hd _ (γ.dpow_mem (Nat.ne_of_gt hm) hx), γ.dpow_comp hm hx,
      map_mul, q.commutes, hd _ hx]

private theorem quotient_powers_bound (hq : Function.Surjective q)
    {δ : RamifiedDividedPowers M (I.map q.toRingHom)} (hδ : γ.IsDPMorphism δ q) (r : ℕ)
    (h : γ.factorialFiltration r ≤ RingHom.ker q.toRingHom) : δ.factorialFiltration r = ⊥ := by
  have hf : δ.dpFiltration r ≤ (γ.dpFiltration r).map q.toRingHom := by
    rw [RamifiedDividedPowers.dpFiltration, Ideal.span_le]
    rintro _ ⟨k, x, n, hx, hn, rfl⟩
    choose y hy he using fun i ↦
      (show ∃ y ∈ I, q y = x i from (Ideal.mem_map_iff_of_surjective _ hq).mp (hx i))
    have hz : (∏ i, δ.dpow (n i) (x i)) = q (∏ i, γ.dpow (n i) (y i)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hδ.2 _ _ (hy i), he]
    rw [hz]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, y, n, hy, hn, rfl⟩)
  have he : (γ.factorialFiltration r).map q.toRingHom ≤ ⊥ :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ Ideal.mem_bot.mpr (h hx)
  rw [RamifiedDividedPowers.factorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    show q.toRingHom (algebraMap (𝓞 H) S (scalarFactorial M r)) = _ from
      q.commutes (scalarFactorial M r)] at he
  exact le_bot_iff.mp ((Ideal.mul_mono_right hf).trans he)

end QuotientPowers

section LevelHelpers

variable {M : IntegralModel c} {R ι T : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing T] [Algebra (𝓞 H) T]
local notation "B" => 𝓞 H
local notation "P" => MvPolynomial ι B
local notation "A" => freeRamifiedDPAlg M ι
local notation "Q" => R ⊗[B] H
local notation "V" => R ⊗[B] A
local notation "W" => MvPolynomial ι Q
local notation "ιR" => (Algebra.TensorProduct.includeLeft : R →ₐ[B] Q)
local notation "ιH" => (Algebra.TensorProduct.includeRight : H →ₐ[B] Q)
local notation "ιA" => (Algebra.TensorProduct.includeRight : A →ₐ[B] V)
local notation "ιP" => (Algebra.TensorProduct.includeLeft : P →ₐ[B] P ⊗[B] H)
local notation "G" => freeRamifiedDPAlgGen M (ι := ι)

-- Use increments in all ambient variables. Flatness keeps the divided
-- monomial coefficients visible in the rational polynomial ring.
private def expandDP (M : IntegralModel c) (R ι : Type) [CommRing R] [Algebra B R] :
    R ⊗[B] freeRamifiedDPAlg M ι →ₐ[B] MvPolynomial ι (R ⊗[B] H) :=
  ((MvPolynomial.rTensorAlgEquiv (R := B) (S := R) (N := H) (σ := ι)).restrictScalars B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B R) (freeRamifiedDPAlg M ι).val)

private theorem expand_coeff (a : R) (p : A) (ν : ι →₀ ℕ) :
    (expandDP M R ι (a ⊗ₜ[B] p)).coeff ν = a ⊗ₜ[B] p.val.coeff ν := by
  simp only [expandDP, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom]
  exact MvPolynomial.coeff_rTensorAlgEquiv_tmul (R := B) a p.val ν

private theorem expand_inj [Module.Flat B R] :
    Function.Injective (expandDP M R ι) :=
  (MvPolynomial.rTensorAlgEquiv (R := B) (S := R) (N := H) (σ := ι)).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap ((A).val.toLinearMap) Subtype.val_injective)

private theorem coe_inj [Module.Flat B R] : Function.Injective ιR := by
  intro a b h
  apply Module.Flat.tensorProduct_mk_injective B R H
  exact congrArg (Algebra.TensorProduct.comm B R H) h

private theorem expand_coeff_zero [Module.Flat B R] (a : R) (ν : ι →₀ ℕ)
    (h : (expandDP M R ι (a ⊗ₜ[B] G ν)).coeff ν = 0) : a = 0 := by
  classical
  rw [expand_coeff, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial,
    MvPolynomial.coeff_monomial, ite_eq_left rfl] at h
  let b := ∏ i ∈ ν.support, (algebraMap B H (scalarFactorial M (ν i)))⁻¹
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (scalarFactorial_map_ne_zero M _)
  apply coe_inj (H := H)
  rw [map_zero]
  have he : ιR a * ιH b = 0 := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact h
  exact ((isUnit_iff_ne_zero.mpr hb).map ιH).mul_left_inj.mp (he.trans (zero_mul _).symm)

private theorem expand_support (x : V) :
    ∃ s : Finset (ι →₀ ℕ), ∃ a : (ι →₀ ℕ) → R, x = ∑ ν ∈ s, a ν ⊗ₜ[B] G ν := by
  classical
  let b := Module.Basis.mk (freeRamifiedDPAlg_linearIndependent M ι).1
    (freeRamifiedDPAlg_linearIndependent M ι).2.ge
  let b' := b.baseChange R
  refine ⟨(b'.repr x).support, b'.repr x, ?_⟩
  have h := (b'.linearCombination_repr x).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa only [b', b, Module.Basis.baseChange_apply, Module.Basis.coe_mk,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

private theorem expand_high [Module.Flat B R] {K : Ideal T} (η : RamifiedDividedPowers M K)
    (e : V →ₐ[B] T) (z : ι → T) (hz : ∀ i, z i ∈ K)
    (he : ∀ ν, e (ιA (G ν)) = ∏ i ∈ ν.support, η.dpow (ν i) (z i))
    {r : ℕ} {x : V} (hx : expandDP M R ι x ∈ MvPolynomial.idealOfVars ι Q ^ r) :
    e x ∈ η.dpFiltration r := by
  classical
  obtain ⟨s, a, rfl⟩ := expand_support x
  rw [map_sum]
  refine Ideal.sum_mem _ fun ν hν ↦ ?_
  by_cases h : r ≤ ν.degree
  · have eq : a ν ⊗ₜ[B] G ν = (a ν ⊗ₜ[B] (1 : ↥(A))) * ιA (G ν) := by
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    rw [eq, map_mul, he]
    apply Ideal.mul_mem_left
    let l := ν.support.equivFin
    refine Ideal.subset_span ⟨ν.support.card, fun i ↦ z (l.symm i), fun i ↦ ν (l.symm i),
      fun i ↦ hz _, ?_, ?_⟩
    · rw [Equiv.sum_comp l.symm (fun i ↦ ν i.val), Finset.sum_coe_sort]
      exact h
    · rw [← Finset.prod_coe_sort]
      exact (Equiv.prod_comp l.symm (fun i ↦ η.dpow (ν i.val) (z i.val))).symm
  · have h0 := (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mp hx ν (lt_of_not_ge h)
    rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem ν hν] at h0
    · rw [expand_coeff_zero _ _ h0, TensorProduct.zero_tmul, map_zero]
      exact Ideal.zero_mem _
    · intro μ _ hμ
      rw [expand_coeff, freeRamifiedDPAlgGen_val, ramifiedDividedMonomial,
        MvPolynomial.coeff_monomial, ite_eq_right hμ, TensorProduct.tmul_zero]

local notation "Y" => A ⊗[B] R
local notation "leftA" => (Algebra.TensorProduct.includeLeft : A →ₐ[B] Y)
local notation "rightR" => (Algebra.TensorProduct.includeRight : R →ₐ[B] Y)
local notation "σ" => (Algebra.TensorProduct.comm B (A) R)
local notation "U" => Ideal.map (AlgHom.toRingHom leftA) (freeRamifiedDPAugIdeal M ι)
local notation "ξ" => AlgHom.comp (expandDP M R ι) (AlgEquiv.toAlgHom σ)
local notation "Xg" => (fun i : ι ↦ G (Finsupp.single i 1))

private theorem gen_eq_X (i : ι) : (Xg i).val = MvPolynomial.X i := by
  rw [freeRamifiedDPAlgGen_val, ramifiedDividedMonomial,
    Finsupp.support_single _ Nat.one_ne_zero, Finset.prod_singleton,
    Finsupp.single_eq_same, scalarFactorial_one, map_one, inv_one]
  rfl

private theorem expand_X (i : ι) : ξ (leftA (Xg i)) = MvPolynomial.X i := by
  classical
  ext ν
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.comm_tmul, expand_coeff, gen_eq_X, MvPolynomial.X,
    MvPolynomial.coeff_monomial, TensorProduct.tmul_ite,
    Algebra.TensorProduct.one_def]

private theorem gen_mem (i : ι) : Xg i ∈ freeRamifiedDPAugIdeal M ι := by
  rw [freeRamifiedDPAugIdeal, RingHom.mem_ker, RingHom.comp_apply]
  change MvPolynomial.eval (fun _ : ι ↦ (0 : H)) (Xg i).val = 0
  rw [gen_eq_X, MvPolynomial.eval_X]

private theorem taylor_mem {S : Type} [CommRing S] [Algebra B S] (u : ι → R)
    (s : R →ₐ[B] S) (v : ι → S) (L : Ideal S) (hv : ∀ i, v i ∈ L)
    {p : P} (hp : p ∈ RingHom.ker (MvPolynomial.aeval (R := B) u).toRingHom) :
    MvPolynomial.aeval (fun i ↦ s (u i) + v i) p ∈ L := by
  let q := Ideal.Quotient.mkₐ B L
  have h : q.comp (MvPolynomial.aeval (R := B) (fun i ↦ s (u i) + v i)) =
      (q.comp s).comp (MvPolynomial.aeval (R := B) u) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add,
      show q (v i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hv i), add_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hp' : MvPolynomial.aeval u p = 0 := hp
  have h0 := DFunLike.congr_fun h p
  simp only [AlgHom.comp_apply, hp', map_zero] at h0
  exact h0

private theorem expand_order (u : ι → R) (p : P)
    (hp : p ∈ RingHom.ker (MvPolynomial.aeval (R := B) u).toRingHom) :
    ξ (MvPolynomial.aeval (fun i ↦ rightR (u i) + leftA (Xg i)) p) ∈
      MvPolynomial.idealOfVars ι Q := by
  let s := (ξ).comp rightR
  have he : (ξ).comp (MvPolynomial.aeval (R := B) (fun i ↦ rightR (u i) + leftA (Xg i))) =
      MvPolynomial.aeval (R := B) (fun i ↦ s (u i) + MvPolynomial.X i) := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, expand_X, MvPolynomial.aeval_X]
    rfl
  rw [← AlgHom.comp_apply, he]
  exact taylor_mem u s MvPolynomial.X (MvPolynomial.idealOfVars ι Q)
    (fun i ↦ Ideal.subset_span ⟨i, rfl⟩) hp

private theorem coeff_unit {S : Type} [CommRing S] [Algebra B S] (j : H →ₐ[B] S) (n : ℕ) :
    IsUnit (algebraMap B S (scalarFactorial M n)) := by
  rw [← j.commutes]
  exact (isUnit_iff_ne_zero.mpr (scalarFactorial_map_ne_zero M n)).map j

private theorem tensor_fraction (p : P) (n : ℕ) :
    algebraMap B (P ⊗[B] H) (scalarFactorial M n) *
      ((p ^ n) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹) = (ιP p) ^ n := by
  let j : H →ₐ[B] P ⊗[B] H := Algebra.TensorProduct.includeRight
  rw [← j.commutes, ← map_pow]
  simp only [j, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ (scalarFactorial_map_ne_zero M n)]

variable (u : ι → R)

local notation "J" => RingHom.ker (AlgHom.toRingHom (MvPolynomial.aeval (R := B) u))
local notation "D" => ramifiedPDEnvelope M J
local notation "t" => (MvPolynomial.aeval (R := B) (fun i ↦ rightR (u i) + leftA (Xg i)))
local notation "pD" => (IsScalarTower.toAlgHom B P (D))

-- Construct the Taylor map on the rational ambient algebra. To restrict it
-- to D₀, it suffices to lift each generator integrally. The factorial is
-- cancelled only in the rational polynomial ring.
private theorem lift_taylor [Module.Flat B R] (δ : RamifiedDividedPowers M U) :
    ∃ b : D →ₐ[B] Y, b.comp pD = t ∧
      (∀ r : ℕ, ∀ x ∈ ramifiedPDOrderIdeal M J r,
        ξ (b x) ∈ MvPolynomial.idealOfVars ι Q ^ r) := by
  let j := (IsScalarTower.toAlgHom B Q W).comp ιH
  let v := (ξ).comp t
  let h := Algebra.TensorProduct.lift v j (fun _ _ ↦ Commute.all _ _)
  have hh (x : P) : h (ιP x) = v x := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hinj : Function.Injective ξ := expand_inj.comp (σ).injective
  have he (x : P ⊗[B] H) (hx : x ∈ D) : h x ∈ (ξ).range := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ h x ∈ (ξ).range) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, hf, n, _, rfl⟩
      have hmem : t f ∈ U :=
        taylor_mem u rightR _ _ (fun i ↦ Ideal.mem_map_of_mem _ (gen_mem (M := M) i)) hf
      refine ⟨δ.dpow n (t f), (coeff_unit (M := M) j n).mul_right_inj.mp ?_⟩
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← (ξ).commutes, ← map_mul,
        ← δ.pow_eq_scalarFactorial_mul_dpow hmem, (ξ).commutes, ← h.commutes, ← map_mul,
        tensor_fraction, map_pow, map_pow h, hh]
      rfl
    · intro p
      exact ⟨t p, (hh p).symm⟩
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact mul_mem hx hy
  let d := (h.comp ((D).val.restrictScalars B)).codRestrict (ξ).range fun x ↦ he _ x.property
  let e := AlgEquiv.ofInjective ξ hinj
  let b := e.symm.toAlgHom.comp d
  have hb (x : D) : ξ (b x) = h x.val :=
    congrArg Subtype.val (e.apply_symm_apply (d x))
  refine ⟨b, AlgHom.ext fun x ↦ hinj ((hb (pD x)).trans (hh x)), fun r x hx ↦ ?_⟩
  rw [hb]
  have hle : (J).map (ιP).toRingHom ≤
      (MvPolynomial.idealOfVars ι Q).comap h.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    exact Ideal.mem_comap.mpr (Ideal.mem_comap.mpr ((hh p).symm ▸ expand_order (M := M) u p hp))
  have hmem : x.val ∈ ((J) ^ r).map (ιP).toRingHom := hx
  have hm := Ideal.mem_map_of_mem h.toRingHom hmem
  rw [Ideal.map_pow, Ideal.map_pow] at hm
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle) _ hm

-- Only the image of the finitely generated presentation ideal has to be
-- nilpotent for this lift. The full target ideal may be merely nil.
private theorem smooth_increments [Finite ι] [Algebra.Smooth B R]
    (hu : Function.Surjective (MvPolynomial.aeval (R := B) u))
    {K : Ideal T} (η : RamifiedDividedPowers M K) (r : ℕ) (hr : η.factorialFiltration r = ⊥)
    (f : P →ₐ[B] T) (hf : (J).map f.toRingHom ≤ K) :
    ∃ s : R →ₐ[B] T, ∀ i, f (MvPolynomial.X i) - s (u i) ∈ K := by
  let L := (J).map f.toRingHom
  have hfg : L.FG := Ideal.FG.map (IsNoetherian.noetherian _) _
  have hn : IsNilpotent L := (Ideal.FG.isNilpotent_iff_le_nilradical hfg).mpr fun x hx ↦
    (η.isNil_of_factorialFiltration_eq_bot r hr x (hf hx)).2
  let q := Ideal.Quotient.mkₐ B L
  let π := MvPolynomial.aeval (R := B) u
  have hk : J ≤ RingHom.ker (q.comp f).toRingHom := fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.toRingHom hx)
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_lift L hn
    (AlgHom.liftOfSurjective π hu (q.comp f) hk)
  refine ⟨s, fun i ↦ hf (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  have hi : π (MvPolynomial.X i) = u i := MvPolynomial.aeval_X _ _
  have h : q (s (u i)) = q (f (MvPolynomial.X i)) := by
    rw [← hi, ← AlgHom.comp_apply, hs, AlgHom.liftOfSurjective_apply]
    rfl
  exact (map_sub q _ _).trans (sub_eq_zero.mpr h.symm)

private theorem extend_compat {K : Ideal T} (η : RamifiedDividedPowers M K)
    {δ : RamifiedDividedPowers M U}
    (hδ : (freeRamifiedDPAlgDpow M ι).IsDPMorphism δ leftA)
    (e : Y →ₐ[B] T) (he : (freeRamifiedDPAlgDpow M ι).IsDPMorphism η (e.comp leftA)) :
    δ.IsDPMorphism η e := by
  have hle : (U).map e.toRingHom ≤ K := by
    rw [Ideal.map_map]
    exact he.1
  have hk (x) (hx : x ∈ U) : e x ∈ K := hle (Ideal.mem_map_of_mem _ hx)
  refine ⟨hle, fun n x hx ↦ ?_⟩
  suffices ∀ m, e (δ.dpow m x) = η.dpow m (e x) from this n
  refine Submodule.span_induction (p := fun x _ ↦ ∀ m, e (δ.dpow m x) = η.dpow m (e x))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩ m
    exact (congrArg e (hδ.2 m a ha).symm).trans (he.2 m a ha)
  · intro m
    have h0 := (freeRamifiedDPAugIdeal M ι).zero_mem
    have h := (congrArg e (hδ.2 m 0 h0).symm).trans (he.2 m 0 h0)
    simpa only [AlgHom.comp_apply, map_zero] using h
  · intro x y hx hy ix iy m
    simp only [δ.dpow_add hx hy, map_add, η.dpow_add (hk _ hx) (hk _ hy), map_sum, map_mul,
      e.commutes, ix, iy]
  · intro a x hx ix m
    rw [smul_eq_mul, δ.dpow_mul hx, map_mul, map_pow, ix, map_mul, η.dpow_mul (hk _ hx)]

private theorem gen_eval {K : Ideal T} (η : RamifiedDividedPowers M K)
    (z : ι → T)
    (e : A →ₐ[B] T) (he : (freeRamifiedDPAlgDpow M ι).IsDPMorphism η e)
    (hX : ∀ i, e (Xg i) = z i) (ν : ι →₀ ℕ) :
    e (G ν) = ∏ i ∈ ν.support, η.dpow (ν i) (z i) := by
  have hprod : G ν = ∏ i ∈ ν.support, (freeRamifiedDPAlgDpow M ι).dpow (ν i) (Xg i) := by
    apply (show Function.Injective (A).val from Subtype.val_injective)
    rw [map_prod]
    simp only [Subalgebra.val_apply, freeRamifiedDPAlgDpow_val M _ (gen_mem _), gen_eq_X]
    simp only [freeRamifiedDPAlgGen_val, ramifiedDividedMonomial, MvPolynomial.X,
      MvPolynomial.monomial_pow, Finsupp.smul_single, one_pow,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs =>
      arg 1
      rw [← Finsupp.sum_single ν]
    rw [Finsupp.sum, MvPolynomial.monomial_sum_prod]
  rw [hprod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (he.2 _ _ (gen_mem i)).trans (congrArg _ (hX i))

private theorem taylor_evaluation [Module.Flat B R] {K : Ideal T} (η : RamifiedDividedPowers M K)
    (f : P →ₐ[B] T) (s : R →ₐ[B] T) (hz : ∀ i, f (MvPolynomial.X i) - s (u i) ∈ K)
    {δ : RamifiedDividedPowers M U}
    (hδ : (freeRamifiedDPAlgDpow M ι).IsDPMorphism δ leftA) :
    ∃ e : Y →ₐ[B] T, e.comp t = f ∧ δ.IsDPMorphism η e ∧
      ∀ (r : ℕ) (x : Y), ξ x ∈ MvPolynomial.idealOfVars ι Q ^ r → e x ∈ η.dpFiltration r := by
  let z (i : ι) := f (MvPolynomial.X i) - s (u i)
  obtain ⟨l, ⟨hl, hX⟩, _⟩ := freeRamifiedDPAlg_universal M η z hz
  let e := Algebra.TensorProduct.lift l s (fun _ _ ↦ Commute.all _ _)
  have he (a : A) : e (leftA a) = l a := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  refine ⟨e, ?_, extend_compat η hδ e ((show e.comp leftA = l from AlgHom.ext he).symm ▸ hl), ?_⟩
  · ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, he, hX,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact add_sub_cancel _ _
  · intro r x hx
    let e' := e.comp (σ).symm.toAlgHom
    have he' (ν : ι →₀ ℕ) : e' (ιA (G ν)) = ∏ i ∈ ν.support, η.dpow (ν i) (z i) :=
      (he _).trans (gen_eval η z l hl hX ν)
    have h := expand_high η e' z hz he' (r := r) (x := σ x) hx
    simpa only [e', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using h

private theorem lift_taylor_gen [Module.Flat B R] (δ : RamifiedDividedPowers M U)
    (b : D →ₐ[B] Y) (hb : b.comp pD = t) (f : P) (hf : f ∈ J) (n : ℕ) (x : D)
    (hx : x.val = (f ^ n) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹) :
    b x = δ.dpow n (t f) := by
  let j := (IsScalarTower.toAlgHom B Q W).comp ιH
  have hinj : Function.Injective ξ := expand_inj.comp (σ).injective
  have hmem : t f ∈ U :=
    taylor_mem u rightR _ _ (fun i ↦ Ideal.mem_map_of_mem _ (gen_mem (M := M) i)) hf
  have hpow : algebraMap B (D) (scalarFactorial M n) * x = (pD f) ^ n := by
    let w := (D).val.restrictScalars B
    apply (show Function.Injective w from Subtype.val_injective)
    rw [map_mul, w.commutes, map_pow, show w x = _ from hx]
    exact tensor_fraction f n
  apply hinj
  apply (coeff_unit (M := M) j n).mul_right_inj.mp
  rw [← (ξ).commutes, ← map_mul, ← map_mul, ← δ.pow_eq_scalarFactorial_mul_dpow hmem,
    ← b.commutes, ← map_mul, hpow, map_pow b, ← AlgHom.comp_apply b, hb]

-- Evaluate at the differences between the prescribed variables and their
-- smooth lifts. Rational order gives the integral filtration estimate.
private theorem fraction_map [Finite ι] [Algebra.Smooth B R] [Module.Flat B R]
    (hu : Function.Surjective (MvPolynomial.aeval (R := B) u))
    {K : Ideal T} (η : RamifiedDividedPowers M K) (r : ℕ) (hr : η.factorialFiltration r = ⊥)
    (f : P →ₐ[B] T) (hf : (J).map f.toRingHom ≤ K) :
    ∃ l : D →ₐ[B] T, l.comp pD = f ∧
      (∀ p ∈ J, ∀ n : ℕ, ∀ x : D,
        x.val = (p ^ n) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹ →
          l x = η.dpow n (f p)) ∧
      (∀ k : ℕ, ∀ x ∈ ramifiedPDOrderIdeal M J k, l x ∈ η.dpFiltration k) ∧
      ramifiedPDLevelIdeal M J r ≤ RingHom.ker l.toRingHom := by
  obtain ⟨s, hz⟩ := smooth_increments u hu η r hr f hf
  have hflat : Module.Flat (A) (Y) := inferInstance
  obtain ⟨δ, ⟨hδ, _⟩, _⟩ :=
    RamifiedDividedPowers.existsUnique_extend_flat hflat (freeRamifiedDPAlgDpow M ι)
  obtain ⟨b, hb, horder⟩ := lift_taylor u δ
  obtain ⟨e, he, hdp, hh⟩ := taylor_evaluation u η f s hz (δ := δ) hδ
  have hfil (k : ℕ) (x) (hx : x ∈ ramifiedPDOrderIdeal M J k) :
      e (b x) ∈ η.dpFiltration k := hh _ _ (horder _ _ hx)
  refine ⟨e.comp b, ?_, ?_, hfil, ?_⟩
  · rw [AlgHom.comp_assoc, hb, he]
  · intro p hp n x hx
    have hmem : t p ∈ U :=
      taylor_mem u rightR _ _ (fun i ↦ Ideal.mem_map_of_mem _ (gen_mem (M := M) i)) hp
    rw [AlgHom.comp_apply, lift_taylor_gen u δ b hb p hp n x hx, hdp.2 _ _ hmem,
      ← AlgHom.comp_apply e, he]
  · intro x hx
    rw [ramifiedPDLevelIdeal, Ideal.mem_span_singleton_mul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hm : (e.comp b) (algebraMap B (D) (scalarFactorial M r) * y) ∈ η.factorialFiltration r := by
      rw [map_mul, AlgHom.commutes, RamifiedDividedPowers.factorialFiltration,
        Ideal.mem_span_singleton_mul]
      exact ⟨_, hfil _ _ hy, rfl⟩
    rw [hr] at hm
    exact Ideal.mem_bot.mp hm

variable (M) in
private def fracGen (a : ℕ+ × J) : D :=
  ⟨(a.2.val ^ a.1.val) ⊗ₜ[B] (algebraMap B H (scalarFactorial M a.1.val))⁻¹,
    Algebra.subset_adjoin ⟨a.2.val, a.2.property, a.1.val, a.1.pos, rfl⟩⟩

local notation "N" => ramifiedPDOrderIdeal M J 1
local notation "L" => Ideal.span (Set.range (fracGen M u))

private theorem frac_adjoin {C : D → Prop} (gen : ∀ a, C (fracGen M u a))
    (base : ∀ p, C (pD p)) (add : ∀ x y, C x → C y → C (x + y))
    (mul : ∀ x y, C x → C y → C (x * y)) (x : D) : C x := by
  rcases x with ⟨x, hx⟩
  refine Algebra.adjoin_induction (p := fun x hx ↦ C ⟨x, hx⟩) ?_ base
    (fun _ _ _ _ ↦ add _ _) (fun _ _ _ _ ↦ mul _ _) hx
  rintro _ ⟨p, hp, n, hn, rfl⟩
  exact gen (⟨n, hn⟩, ⟨p, hp⟩)

private theorem frac_representative (x : D) : ∃ p, x - pD p ∈ L := by
  refine frac_adjoin u (C := fun x ↦ ∃ p, x - pD p ∈ L) ?_ ?_ ?_ ?_ x
  · intro a
    exact ⟨0, by rw [map_zero, sub_zero]; exact Ideal.subset_span ⟨a, rfl⟩⟩
  · intro p
    exact ⟨p, by rw [sub_self]; exact Ideal.zero_mem _⟩
  · rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, by rw [map_add, add_sub_add_comm]; exact (L).add_mem hp hq⟩
  · rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p * q, ?_⟩
    rw [map_mul, show x * y - pD p * pD q = (x - pD p) * y + pD p * (y - pD q) by ring]
    exact (L).add_mem ((L).mul_mem_right y hp) ((L).mul_mem_left _ hq)

private theorem frac_span_le : L ≤ N := by
  rw [Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  rw [ramifiedPDOrderIdeal, pow_one]
  have hpow := Ideal.pow_mem_of_mem (J) a.2.property _ a.1.pos
  have h := ((J).map (ιP).toRingHom).mul_mem_right
    ((1 : P) ⊗ₜ[B] (algebraMap B H (scalarFactorial M a.1.val))⁻¹)
    (show ιP (a.2.val ^ a.1.val) ∈ (J).map (ιP).toRingHom from
      Ideal.mem_map_of_mem _ hpow)
  rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one] at h
  exact h

private theorem frac_base_iff [Module.Flat B R] (p : P) : pD p ∈ N ↔ p ∈ J := by
  let π := MvPolynomial.aeval (R := B) u
  let h := Algebra.TensorProduct.lift ((ιR).comp π) ιH (fun _ _ ↦ Commute.all _ _)
  have hh (q : P) : h (ιP q) = ιR (π q) := by
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hle : (J).map (ιP).toRingHom ≤ RingHom.ker h.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro q hq
    exact (hh q).trans ((congrArg ιR (show π q = 0 from hq)).trans (map_zero _))
  rw [ramifiedPDOrderIdeal, pow_one]
  constructor
  · intro hp
    have h0 : h (ιP p) = 0 := hle (show ιP p ∈ (J).map (ιP).toRingHom from hp)
    exact coe_inj (H := H) (((hh p).symm.trans h0).trans (map_zero _).symm)
  · exact fun hp ↦ Ideal.mem_map_of_mem (ιP).toRingHom hp

private theorem frac_span_eq [Module.Flat B R] : L = N := by
  apply le_antisymm (frac_span_le u)
  intro x hx
  obtain ⟨p, hp⟩ := frac_representative u x
  have h : pD p ∈ N := by
    simpa only [sub_sub_cancel] using (N).sub_mem hx (frac_span_le u hp)
  have h1 : pD p = fracGen M u (1, ⟨p, (frac_base_iff u p).mp h⟩) := by
    apply Subtype.val_injective
    simp only [fracGen, show (1 : ℕ+).val = 1 from rfl, pow_one, scalarFactorial_one, map_one, inv_one]
    rfl
  have hg : pD p ∈ L := Ideal.subset_span ⟨_, h1.symm⟩
  simpa only [sub_add_cancel] using (L).add_mem hp hg

-- The embedding in the rational polynomial algebra makes the divided
-- power operations unique before descent through the factorial ideal.
private def ratEmbed : D →ₐ[B] MvPolynomial ι H :=
  ((MvPolynomial.algebraTensorAlgEquiv B H).restrictScalars B).toAlgHom.comp
    ((Algebra.TensorProduct.comm B P H).toAlgHom.comp ((D).val.restrictScalars B))

private theorem ratEmbed_inj : Function.Injective (ratEmbed (M := M) u) :=
  (MvPolynomial.algebraTensorAlgEquiv B H).injective.comp
    ((Algebra.TensorProduct.comm B P H).injective.comp Subtype.val_injective)

private theorem fracGen_eq (a : ℕ+ × J) :
    ratEmbed u (fracGen M u a) = fractionDpow M a.1.val (ratEmbed u (pD a.2.val)) := by
  let f : P →+* MvPolynomial ι H := MvPolynomial.map (algebraMap B H)
  have h (p : P) : ratEmbed (M := M) u (pD p) = f p := by
    exact (MvPolynomial.algebraTensorAlgEquiv_tmul B H 1 p).trans (one_smul _ _)
  rw [h, fractionDpow]
  exact (MvPolynomial.algebraTensorAlgEquiv_tmul B H _ (a.2.val ^ a.1.val)).trans
    (congrArg (fun p ↦ (algebraMap B H (scalarFactorial M a.1.val))⁻¹ • p)
      (map_pow f _ _))

-- On a divided generator, closure is exactly the composition identity.
-- Extend by the addition and scaling laws to the order-one ideal.
private theorem rat_closed [Module.Flat B R] {x : D} (hx : x ∈ N) :
    ∀ n, ∃ y : D, (n ≠ 0 → y ∈ N) ∧ ratEmbed u y = fractionDpow M n (ratEmbed u x) := by
  let v := ratEmbed (M := M) u
  rw [← frac_span_eq u] at hx
  refine Submodule.span_induction (p := fun x _ ↦
    ∀ n, ∃ y : D, (n ≠ 0 → y ∈ N) ∧ v y = fractionDpow M n (v x)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩ n
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, fun hn ↦ (hn rfl).elim, by
        rw [map_one, fractionDpow, scalarFactorial_zero, map_one, inv_one, pow_zero, one_smul]⟩
    let b : ℕ+ × J := (⟨n * a.1.val, Nat.mul_pos (Nat.pos_of_ne_zero hn) a.1.pos⟩, a.2)
    refine ⟨algebraMap B (D) (ramifiedCompCoeff M n a.1.val a.1.pos) * fracGen M u b,
      fun _ ↦ (N).mul_mem_left _ (frac_span_le u (Ideal.subset_span ⟨b, rfl⟩)), ?_⟩
    rw [map_mul, v.commutes, fracGen_eq, fracGen_eq, fractionDpow_comp _ _ _ a.1.pos]
    rfl
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, fun hn ↦ (hn rfl).elim, by
        rw [map_one, fractionDpow, scalarFactorial_zero, map_one, inv_one, pow_zero, one_smul]⟩
    exact ⟨0, fun _ ↦ (N).zero_mem, by rw [map_zero, fractionDpow, zero_pow hn, smul_zero]⟩
  · intro x y _ _ ix iy n
    choose a ha ea using ix
    choose b hb eb using iy
    refine ⟨∑ k ∈ Finset.antidiagonal n, algebraMap B (D) (ramifiedAddCoeff M k.1 k.2) *
      (a k.1 * b k.2), fun hn ↦ (N).sum_mem fun k hk ↦ (N).mul_mem_left _ ?_, ?_⟩
    · by_cases h : k.1 = 0
      · exact (N).mul_mem_left _ (hb _ (by have := Finset.mem_antidiagonal.mp hk; omega))
      · exact (N).mul_mem_right _ (ha _ h)
    · simp only [map_sum, map_mul, v.commutes, ea, eb, map_add, fractionDpow_add]
  · intro a x _ ih n
    obtain ⟨y, hy, he⟩ := ih n
    refine ⟨a ^ n * y, fun h ↦ (N).mul_mem_left _ (hy h), ?_⟩
    rw [smul_eq_mul, map_mul, map_pow, he, map_mul, fractionDpow_mul]

private theorem rat_powers [Module.Flat B R] :
    ∃ γ : RamifiedDividedPowers M N, ∀ a : ℕ+ × J,
      γ.dpow a.1.val (pD a.2.val) = fracGen M u a := by
  classical
  let I := N
  let v := ratEmbed (M := M) u
  have hv : Function.Injective v := ratEmbed_inj (M := M) u
  have hc := v.commutes
  let d (n : ℕ) (x : D) := if hx : x ∈ I then (rat_closed u hx n).choose else 0
  have hd (n : ℕ) (x : D) (hx : x ∈ I) : v (d n x) = fractionDpow M n (v x) := by
    simpa only [d, dite_eq_left hx] using (rat_closed u hx n).choose_spec.2
  have hmem (n : ℕ) (x : D) (hn : n ≠ 0) (hx : x ∈ I) : d n x ∈ I := by
    simpa only [d, dite_eq_left hx] using (rat_closed u hx n).choose_spec.1 hn
  refine ⟨{ dpow := d
            dpow_null := fun hx ↦ dite_eq_right hx
            dpow_zero := ?_
            dpow_one := ?_
            dpow_mem := fun hn hx ↦ hmem _ _ hn hx
            dpow_mul := ?_
            mul_dpow := ?_
            dpow_add := ?_
            dpow_comp := ?_ }, ?_⟩
  · intro x hx
    apply hv
    simp only [hd 0 x hx, fractionDpow, scalarFactorial_zero, map_one, inv_one, pow_zero, one_smul]
  · intro x hx
    apply hv
    simp only [hd 1 x hx, fractionDpow, scalarFactorial_one, map_one, inv_one, pow_one, one_smul]
  · intro n a x hx
    apply hv
    rw [hd n _ (I.mul_mem_left a hx), map_mul, map_mul, map_pow, hd n x hx, fractionDpow_mul]
  · intro n m x hx
    apply hv
    simp only [map_mul, hc, hd _ x hx, fractionDpow_same_mul]
  · intro r x y hx hy
    apply hv
    simp only [hd _ _ (I.add_mem hx hy), map_add, fractionDpow_add, map_sum, map_mul,
      hc, hd _ x hx, hd _ y hy]
  · intro n m x hm hx
    apply hv
    rw [hd n _ (hmem _ _ (Nat.ne_of_gt hm) hx), hd m x hx, map_mul, v.commutes, hd (n * m) x hx,
      fractionDpow_comp M n m hm]

  · intro a
    apply hv
    exact (hd _ _ ((frac_base_iff u _).mpr a.2.property)).trans (fracGen_eq u a).symm

local notation "Ω" => Ideal.map (AlgHom.toRingHom ιP) J
local notation "vD" => AlgHom.restrictScalars B (Subalgebra.val (D))

private theorem order_iff (x : D) (n : ℕ) :
    x ∈ ramifiedPDOrderIdeal M J n ↔ vD x ∈ (Ω) ^ n := by
  rw [ramifiedPDOrderIdeal, Ideal.map_pow]
  rfl

private theorem positive_order {r : ℕ} (hr : 0 < r) : ramifiedPDOrderIdeal M J r ≤ N := by
  intro x hx
  rw [order_iff] at hx
  rw [order_iff, pow_one]
  exact Ideal.pow_le_self hr.ne' hx

private theorem order_power (γ : RamifiedDividedPowers M N)
    {x : D} (hx : x ∈ N) (n r : ℕ) :
    γ.dpow n x ∈ ramifiedPDOrderIdeal M J r ↔ (vD x) ^ n ∈ (Ω) ^ r := by
  let j : H →ₐ[B] P ⊗[B] H := Algebra.TensorProduct.includeRight
  rw [order_iff, ← Ideal.unit_mul_mem_iff_mem _ (coeff_unit (M := M) j n),
    ← (vD).commutes, ← map_mul, ← γ.pow_eq_scalarFactorial_mul_dpow hx, map_pow]

private theorem filtration_order (γ : RamifiedDividedPowers M N) (r : ℕ) :
    γ.dpFiltration r ≤ ramifiedPDOrderIdeal M J r := by
  rw [RamifiedDividedPowers.dpFiltration, Ideal.span_le]
  rintro _ ⟨k, x, d, hx, hd, rfl⟩
  apply (order_iff u _ _).mpr
  rw [map_prod]
  apply Ideal.pow_le_pow_right hd
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Ideal.prod_mem_prod fun i _ ↦ ?_
  rw [← order_iff, order_power u γ (hx i)]
  have hi := (order_iff u _ _).mp (hx i)
  rw [pow_one] at hi
  exact Ideal.pow_mem_pow hi _

private theorem level_stable (γ : RamifiedDividedPowers M N) (r : ℕ+) {n : ℕ} (hn : n ≠ 0)
    {x : D} (hx : x ∈ ramifiedPDLevelIdeal M J r.val) :
    γ.dpow n x ∈ ramifiedPDLevelIdeal M J r.val := by
  rw [ramifiedPDLevelIdeal, Ideal.mem_span_singleton_mul] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  have him : y ∈ N := positive_order u r.pos hy
  have hmem : γ.dpow n y ∈ ramifiedPDOrderIdeal M J r.val :=
    (order_power u γ him _ _).mpr (Ideal.pow_mem_of_mem _ ((order_iff u _ _).mp hy)
      _ (Nat.pos_of_ne_zero hn))
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [γ.dpow_mul him, pow_succ', mul_assoc]
  exact ⟨_, Ideal.mul_mem_left _ _ hmem, rfl⟩

private theorem frac_morphism [Module.Flat B R] {K : Ideal T}
    (γ : RamifiedDividedPowers M N)
    (hγ : ∀ a : ℕ+ × J, γ.dpow a.1.val (pD a.2.val) = fracGen M u a)
    (η : RamifiedDividedPowers M K) (e : D →ₐ[B] T)
    (hgen : ∀ a : ℕ+ × J, e (fracGen M u a) = η.dpow a.1.val (e (pD a.2.val)))
    (hle : (N).map e.toRingHom ≤ K) : γ.IsDPMorphism η e := by
  have hk (x) (hx : x ∈ N) : e x ∈ K := hle (Ideal.mem_map_of_mem _ hx)
  have hgen' (p) (hp : p ∈ J) (m : ℕ) :
      e (γ.dpow m (pD p)) = η.dpow m (e (pD p)) := by
    rcases eq_or_ne m 0 with rfl | hm
    · have h := (frac_base_iff (M := M) u p).mpr hp
      rw [γ.dpow_zero h, map_one, η.dpow_zero (hk _ h)]
    let a : ℕ+ × J := (⟨m, Nat.pos_of_ne_zero hm⟩, ⟨p, hp⟩)
    exact (congrArg e (hγ a)).trans (hgen a)
  refine ⟨hle, fun n x hx ↦ ?_⟩
  suffices ∀ m, e (γ.dpow m x) = η.dpow m (e x) from this n
  rw [← frac_span_eq u] at hx
  refine Submodule.span_induction (p := fun x _ ↦ ∀ m, e (γ.dpow m x) = η.dpow m (e x))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩ m
    have h := (frac_base_iff (M := M) u _).mpr a.2.property
    rw [← hγ, γ.dpow_comp a.1.pos h, map_mul, e.commutes, hgen' _ a.2.property,
      hgen' _ a.2.property, η.dpow_comp a.1.pos (hk _ h)]
  · intro m
    simpa only [map_zero] using hgen' 0 (J).zero_mem m
  · intro x y hx hy ix iy m
    have h := frac_span_le u hx
    have k := frac_span_le u hy
    simp only [γ.dpow_add h k, map_sum, map_add, η.dpow_add (hk _ h) (hk _ k),
      map_mul, e.commutes, ix, iy]
  · intro a x hx ix m
    have h := frac_span_le u hx
    rw [smul_eq_mul, γ.dpow_mul h, map_mul, map_pow, ix, map_mul, η.dpow_mul (hk _ h)]

private theorem frac_ext [Module.Flat B R] {K : Ideal T}
    (γ : RamifiedDividedPowers M N)
    (hγ : ∀ a : ℕ+ × J, γ.dpow a.1.val (pD a.2.val) = fracGen M u a)
    (η : RamifiedDividedPowers M K) (e e' : D →ₐ[B] T)
    (he : γ.IsDPMorphism η e) (he' : γ.IsDPMorphism η e')
    (h : e.comp pD = e'.comp pD) : e = e' := by
  have hb (p : P) : e (pD p) = e' (pD p) := DFunLike.congr_fun h p
  refine AlgHom.ext (frac_adjoin u (C := fun x ↦ e x = e' x) ?_ hb ?_ ?_)
  · intro a
    have hmem := (frac_base_iff (M := M) u _).mpr a.2.property
    rw [← hγ, he.2 _ _ hmem, he'.2 _ _ hmem, hb]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro x y hx hy
    rw [map_mul, map_mul, hx, hy]

private theorem frac_quot_bijective [Module.Flat B R] (q : D →ₐ[B] T)
    (hq : Function.Surjective q) (hk : RingHom.ker q.toRingHom ≤ N) :
    let I := (N).map q.toRingHom
    let φ := q.comp pD
    ∃ hJ : (J).map φ.toRingHom ≤ I,
      Function.Bijective (Ideal.quotientMap I φ.toRingHom (Ideal.map_le_iff_le_comap.mp hJ)) := by
  intro I φ
  have hJ : (J).map φ.toRingHom ≤ I :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      Ideal.mem_map_of_mem q.toRingHom ((frac_base_iff u x).mpr hx)
  refine ⟨hJ, Ideal.quotientMap_injective' ?_, ?_⟩
  · intro p hp
    apply (frac_base_iff (M := M) u p).mp
    have he : I.comap q.toRingHom = N :=
      (Ideal.comap_map_of_surjective q.toRingHom hq _).trans (sup_eq_left.mpr hk)
    exact he ▸ (show pD p ∈ I.comap q.toRingHom from hp)
  · intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hq a
    obtain ⟨p, hp⟩ := frac_representative u x
    refine ⟨Ideal.Quotient.mk _ p, ?_⟩
    rw [Ideal.quotientMap_mk]
    symm
    apply Ideal.Quotient.eq.mpr
    have h : q (x - pD p) ∈ I := Ideal.mem_map_of_mem _ (frac_span_le u hp)
    rw [map_sub] at h
    exact h

private theorem frac_quot_morphism {S : Type} [CommRing S] [Algebra B S]
    (q : D →ₐ[B] S) (hq : Function.Surjective q)
    {γ : RamifiedDividedPowers M N} {δ : RamifiedDividedPowers M ((N).map q.toRingHom)}
    (hδ : γ.IsDPMorphism δ q) {K : Ideal T} (η : RamifiedDividedPowers M K)
    (e : S →ₐ[B] T) : δ.IsDPMorphism η e ↔ γ.IsDPMorphism η (e.comp q) := by
  have hm : ((N).map q.toRingHom).map e.toRingHom = (N).map (e.comp q).toRingHom :=
    Ideal.map_map _ _
  constructor
  · intro he
    refine ⟨hm ▸ he.1, fun n x hx ↦ ?_⟩
    rw [AlgHom.comp_apply, hδ.2 _ _ hx, he.2 _ (q x) (Ideal.mem_map_of_mem q.toRingHom hx)]
    rfl
  · intro he
    refine ⟨hm.symm ▸ he.1, fun n x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := (show ∃ y ∈ N, q y = x from
      (Ideal.mem_map_iff_of_surjective _ hq).mp hx)
    rw [← hδ.2 _ _ hy]
    exact he.2 n y hy

private theorem frac_factor [Finite ι] [Algebra.Smooth B R] [Module.Flat B R]
    (hu : Function.Surjective (MvPolynomial.aeval (R := B) u)) (r : ℕ+)
    (γ : RamifiedDividedPowers M N)
    (hγ : ∀ a : ℕ+ × J, γ.dpow a.1.val (pD a.2.val) = fracGen M u a)
    {K : Ideal T} (η : RamifiedDividedPowers M K) (hr : η.factorialFiltration r.val = ⊥)
    (f : P →ₐ[B] T) (hf : (J).map f.toRingHom ≤ K) :
    ∃ l : D →ₐ[B] T, l.comp pD = f ∧ γ.IsDPMorphism η l ∧
      ramifiedPDLevelIdeal M J r.val ≤ RingHom.ker l.toRingHom := by
  obtain ⟨l, hl, hgen, hfil, hk⟩ := fraction_map u hu η _ hr f hf
  refine ⟨l, hl, frac_morphism u γ hγ η l ?_ ?_, hk⟩
  · intro a
    rw [← AlgHom.comp_apply l, hl]
    exact hgen _ a.2.property _ _ rfl
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact RamifiedDividedPowers.dpFiltration_le_ideal η Nat.one_pos (hfil 1 x hx)

private theorem frac_universal [Finite ι] [Algebra.Smooth B R] [Module.Flat B R]
    (hu : Function.Surjective (MvPolynomial.aeval (R := B) u)) (r : ℕ+)
    {S : Type} [CommRing S] [Algebra B S] (q : D →ₐ[B] S) (hq : Function.Surjective q)
    (hk : RingHom.ker q.toRingHom = ramifiedPDLevelIdeal M J r.val) :
    ∃ δ : RamifiedDividedPowers M ((N).map q.toRingHom),
      IsUniversalRamifiedDPEnvelope M J r _ δ (q.comp pD) := by
  obtain ⟨γ, hγ⟩ := rat_powers (M := M) u
  have hle : RingHom.ker q.toRingHom ≤ N := by
    rw [hk]
    exact Ideal.mul_le_right.trans (positive_order u r.pos)
  have hs (n : ℕ) (hn : n ≠ 0) (x) (hx : q x = 0) : q (γ.dpow n x) = 0 := by
    have hm : x ∈ RingHom.ker q.toRingHom := hx
    rw [hk] at hm
    exact (show γ.dpow n x ∈ RingHom.ker q.toRingHom by rw [hk]; exact level_stable u γ r hn hm)
  obtain ⟨δ, hδ⟩ := quotient_powers γ q hq hle hs
  have hb : γ.factorialFiltration r.val ≤ RingHom.ker q.toRingHom := by
    rw [hk]
    exact Ideal.mul_mono_right (filtration_order u γ _)
  refine ⟨δ, frac_quot_bijective u q hq hle, quotient_powers_bound γ q hq hδ _ hb, ?_⟩
  intro T _ _ K η hr f hf
  obtain ⟨l, hl, hd, hlk⟩ := frac_factor u hu r γ hγ η hr f hf
  let e := AlgHom.liftOfSurjective q hq l (hk.le.trans hlk)
  have he : e.comp q = l := AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨e, ⟨?_, (frac_quot_morphism u q hq hδ η e).mpr (he.symm ▸ hd)⟩, ?_⟩
  · rw [← AlgHom.comp_assoc, he, hl]
  · rintro e' ⟨he', hη⟩
    have eq := frac_ext u γ hγ η (e'.comp q) l
      ((frac_quot_morphism u q hq hδ η e').mp hη) hd
      (by rw [AlgHom.comp_assoc, he', hl])
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact DFunLike.congr_fun (eq.trans he.symm) x

end LevelHelpers

/-- Paper: Complete III.4.2.3.2, (III.4.2.3.4), p. 317. For a smooth affine `Spec R` and a
polynomial presentation `P_0 ↠ R` with kernel `J`, `D_0 / (c_r N_r)` (`r ≥ 1`) carries an
`A`-divided power structure on the image of `N_1` making it the universal `A`-divided thickening
with bound `c_r I^{⟨r⟩} = 0`. -/
theorem ramifiedPDLevelQuot_isUniversal {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (MvPolynomial.aeval (R := 𝓞 H) u)) (r : ℕ+) :
    let P₀ := MvPolynomial ι (𝓞 H)
    let J := RingHom.ker (MvPolynomial.aeval (R := 𝓞 H) u).toRingHom
    let I : Ideal (ramifiedPDLevelQuot M J r.val) :=
      (ramifiedPDOrderIdeal M J 1).map (Ideal.Quotient.mk (ramifiedPDLevelIdeal M J r.val))
    ∃ γ : RamifiedDividedPowers M I,
      IsUniversalRamifiedDPEnvelope M J r I γ (polyToRamifiedPDLevelQuot M J r.val) := by
  intro P₀ J _
  let q := Ideal.Quotient.mkₐ (𝓞 H) (ramifiedPDLevelIdeal M (P₀ := P₀) J r.val)
  have hk : RingHom.ker q.toRingHom = ramifiedPDLevelIdeal M J r.val :=
    Ideal.ext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem
  exact frac_universal u hu r q Ideal.Quotient.mk_surjective hk

end RamifiedDividedPowersDef

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

section RationalMonomial

local notation "B" => 𝓞 ℚ

private theorem rationalDividedMonomial_nonintegral (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum B),
      v.asIdeal.absNorm = p ∧ scalarFactorial M p ≠ 0 ∧ ¬ IsUnit (scalarFactorial M p) ∧
      (freeRamifiedDPAlgGen M (Finsupp.single () p)).val ∉
        Set.range (MvPolynomial.map (algebraMap B ℚ) : MvPolynomial Unit B →+* _) ∧
      freeRamifiedDPAlgGen M (Finsupp.single () 1) ∈ freeRamifiedDPAugIdeal M Unit ∧
      freeRamifiedDPAlgGen M (Finsupp.single () 1) ≠ 0 := by
  obtain ⟨g, c, v, _, M, _, _, _, _, hv, _⟩ := multiplicativeGroup_divisionSeries_witness p hp
  have hq : qFactorialVal p p = 1 := by
    rw [qFactorialVal, Finset.sum_eq_single 1]
    · rw [pow_one, Nat.div_self hp.pos]
    · intro j hj hj1
      have hj' : 1 < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 hj1.symm
      exact Nat.div_eq_of_lt (by simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt hj')
    · intro h
      exact (h (Finset.mem_Icc.mpr ⟨le_rfl, hp.one_lt.le⟩)).elim
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  have hval := (scalarFactorial_valuation M hw p).2
  rw [hv, hq] at hval
  have hmem : scalarFactorial M p ∈ v.asIdeal := by
    apply (v.valuation_lt_one_iff_mem (K := ℚ) _).mp
    rw [hval]
    exact WithZero.exp_lt_one_iff.mpr (by decide)
  have hnu : ¬ IsUnit (scalarFactorial M p) := fun h ↦
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem h)
  refine ⟨g, c, M, v, hv, scalarFactorial_ne_zero M p, hnu, ?_, gen_mem (), ?_⟩
  · rintro ⟨a, ha⟩
    rw [freeRamifiedDPAlgGen_val, ramifiedDividedMonomial_single] at ha
    let b := algebraMap B ℚ (scalarFactorial M p)
    have hb : b ≠ 0 := scalarFactorial_map_ne_zero M p
    have heq : algebraMap B ℚ (a.coeff (Finsupp.single () p)) = b⁻¹ := by
      simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_monomial,
        ite_eq_left rfl, ite_true, b] using
        congrArg (fun a : MvPolynomial Unit ℚ ↦ a.coeff (Finsupp.single () p)) ha
    apply hnu
    refine IsUnit.of_mul_eq_one (a.coeff (Finsupp.single () p)) ((IsFractionRing.injective B ℚ) ?_)
    rw [map_mul, heq, map_one, mul_inv_cancel₀ hb]
  · intro h
    exact MvPolynomial.X_ne_zero () ((gen_eq_X (M := M) ()).symm.trans (congrArg Subtype.val h))

end RationalMonomial

section OneVariableOrder

private theorem x_survives_ramifiedPDLevel {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (r : ℕ) (hr : 1 < r) :
    let J : Ideal (MvPolynomial Unit (𝓞 H)) := Ideal.span {MvPolynomial.X ()}
    polyToRamifiedPDLevelQuot M J r (MvPolynomial.X ()) ≠ 0 := by
  intro J h
  rw [polyToRamifiedPDLevelQuot_apply] at h
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h
  have hn : algebraMap (MvPolynomial Unit (𝓞 H)) (ramifiedPDEnvelope M J) (MvPolynomial.X ()) ∈
      ramifiedPDOrderIdeal M J r := Ideal.mul_le_right hm
  let ι : MvPolynomial Unit (𝓞 H) →ₐ[𝓞 H] TensorProduct (𝓞 H) (MvPolynomial Unit (𝓞 H)) H :=
    Algebra.TensorProduct.includeLeft
  have hJ : ι (MvPolynomial.X ()) ∈ (J ^ r).map ι.toRingHom := hn
  let f : MvPolynomial Unit (𝓞 H) →ₐ[𝓞 H] Polynomial H :=
    MvPolynomial.aeval (fun _ : Unit ↦ Polynomial.X)
  have : IsScalarTower (𝓞 H) (𝓞 H) (Polynomial H) :=
    IsScalarTower.of_algebraMap_eq fun b ↦ by rw [Algebra.algebraMap_self, RingHom.id_apply]
  let e : TensorProduct (𝓞 H) (MvPolynomial Unit (𝓞 H)) H →ₐ[𝓞 H] Polynomial H :=
    Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom (𝓞 H) H (Polynomial H))
      fun _ _ ↦ Commute.all _ _
  have hX : e (ι (MvPolynomial.X ())) = Polynomial.X := by
    simp only [e, ι, f, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
      map_one, mul_one, MvPolynomial.aeval_X]
  have hxmem : e (ι (MvPolynomial.X ())) ∈ ((J ^ r).map ι.toRingHom).map e.toRingHom :=
    Ideal.mem_map_of_mem e.toRingHom hJ
  have hdef : J = Ideal.span {MvPolynomial.X ()} := rfl
  have hX' : e.toRingHom (ι.toRingHom (MvPolynomial.X ())) = Polynomial.X := hX
  rw [Ideal.map_map, Ideal.map_pow, hdef, Ideal.map_span, Set.image_singleton,
    RingHom.comp_apply, hX',
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, hX] at hxmem
  have hz := Polynomial.X_pow_dvd_iff.mp hxmem 1 hr
  rw [Polynomial.coeff_X_one] at hz
  exact one_ne_zero hz

end OneVariableOrder

section ZeroIdeal

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem zeroIdeal_bound (T : Type*) [CommRing T] [Algebra (𝓞 H) T] (r : ℕ+) :
    (RamifiedDividedPowers.bot M T).factorialFiltration r.val = ⊥ := by
  exact le_antisymm (Ideal.mul_le_right.trans
    (RamifiedDividedPowers.dpFiltration_le_ideal _ r.pos)) bot_le

private theorem zeroIdeal_isDPMorphism {T U : Type*} [CommRing T] [Algebra (𝓞 H) T]
    [CommRing U] [Algebra (𝓞 H) U] {I : Ideal U}
    (γ : RamifiedDividedPowers M I) (f : T →ₐ[𝓞 H] U) :
    (RamifiedDividedPowers.bot M T).IsDPMorphism γ f := by
  refine ⟨by rw [Ideal.map_bot]; exact bot_le, ?_⟩
  intro n x hx
  rw [Ideal.mem_bot] at hx
  subst x
  rw [dpow_at_zero, map_zero, dpow_at_zero]
  split_ifs <;> first | exact map_zero _ | exact map_one _

private theorem zeroIdeal_identity_witness :
    let B := 𝓞 H
    let γ := RamifiedDividedPowers.bot M B
    let f := AlgHom.id B B
    Module.Flat B B ∧ γ.IsDPMorphism γ f ∧
      IsUniversalRamifiedDPEnvelope M ⊥ 1 ⊥ γ f ∧
      IsUniversalCompatibleRamifiedDPEnvelope M γ ⊥ 1 ⊥ γ f := by
  intro B γ f
  have hId : (⊥ : Ideal B).map f.toRingHom ≤ ⊥ := by rw [Ideal.map_bot]
  have hQuot : Function.Bijective (Ideal.quotientMap ⊥ f.toRingHom
      (Ideal.map_le_iff_le_comap.mp hId)) := by
    have h : Ideal.quotientMap ⊥ f.toRingHom (Ideal.map_le_iff_le_comap.mp hId) =
        RingHom.id (B ⧸ (⊥ : Ideal B)) := Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
    rw [h]
    exact Function.bijective_id
  have hγ := zeroIdeal_isDPMorphism M γ f
  refine ⟨inferInstance, hγ, ⟨⟨hId, hQuot⟩, zeroIdeal_bound M B 1, ?_⟩,
    ⟨⟨hId, hQuot⟩, hγ, zeroIdeal_bound M B 1, ?_⟩⟩
  · intro T _ _ K δ _ ψ _
    exact ⟨ψ, ⟨ψ.comp_id, zeroIdeal_isDPMorphism M δ ψ⟩, fun τ hτ ↦ τ.comp_id.symm.trans hτ.1⟩
  · intro T _ base _ _ K δ _ _ ψ _
    refine ⟨ψ, ⟨ψ.comp_id, ?_⟩, fun τ hτ ↦ τ.comp_id.symm.trans hτ.1⟩
    -- The compatible target has two algebra structures over the same ring.
    -- Its divided powers use the first one.
    let _ : Algebra (𝓞 H) T := base
    refine ⟨by rw [Ideal.map_bot]; exact bot_le, ?_⟩
    intro n x hx
    rw [Ideal.mem_bot] at hx
    subst x
    rw [dpow_at_zero, map_zero, dpow_at_zero]
    split_ifs <;> first | exact map_zero _ | exact map_one _

end ZeroIdeal

section OneVariable

variable (H : Type) [Field H] [NumberField H]

private theorem ker_eval_zero :
    RingHom.ker (MvPolynomial.aeval (R := 𝓞 H) (fun _ : Unit ↦ (0 : 𝓞 H))).toRingHom =
      Ideal.span {MvPolynomial.X ()} := by
  let J : Ideal (MvPolynomial Unit (𝓞 H)) := Ideal.span {MvPolynomial.X ()}
  let s := IsScalarTower.toAlgHom (𝓞 H) (𝓞 H) (MvPolynomial Unit (𝓞 H))
  have h : MvPolynomial.aeval (R := 𝓞 H) (fun i : Unit ↦ s 0 + MvPolynomial.X i) =
      AlgHom.id (𝓞 H) (MvPolynomial Unit (𝓞 H)) := by
    ext i
    rw [MvPolynomial.aeval_X, map_zero, zero_add, AlgHom.id_apply]
  apply le_antisymm
  · intro p hp
    have hm := taylor_mem (fun _ : Unit ↦ (0 : 𝓞 H)) s MvPolynomial.X J
      (fun i ↦ Ideal.subset_span (Set.mem_singleton_iff.mpr (by cases i; rfl))) hp
    rw [h] at hm
    exact hm
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact MvPolynomial.aeval_X _ _

end OneVariable

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.3.1: over `F = H = ℚ` at
any rational prime `p`, `Γ_A(Z)` in one variable contains the genuine non-polynomial divided
monomial `Z^{⟨p⟩} = Z^p / c_p` (with `c_p ≠ 0`, `¬ IsUnit c_p`), carries a nontrivial
`RamifiedDividedPowers` structure on its augmentation ideal, and the smooth presentation
`B[Z] → B` (`Z ↦ 0`) has nontrivial level-`(p+1)` quotient `D_0 / (c_{p+1} N_{p+1})`. -/
theorem ramifiedDividedPowers_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)),
      v.asIdeal.absNorm = p ∧
      scalarFactorial M p ≠ 0 ∧
      ¬ IsUnit (scalarFactorial M p) ∧
      (freeRamifiedDPAlgGen M (Finsupp.single () p)).val ∉
        Set.range (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) : MvPolynomial Unit (𝓞 ℚ) →+* _) ∧
      freeRamifiedDPAlgGen M (Finsupp.single () 1) ∈ freeRamifiedDPAugIdeal M Unit ∧
      freeRamifiedDPAlgGen M (Finsupp.single () 1) ≠ 0 ∧
      Nonempty (RamifiedDividedPowers M (freeRamifiedDPAugIdeal M Unit)) ∧
      Nonempty (RamifiedDividedPowers M (⊥ : Ideal (𝓞 ℚ))) ∧
      (∀ r : ℕ+, (RamifiedDividedPowers.bot M (𝓞 ℚ)).factorialFiltration r.val = ⊥) ∧
      (let B := 𝓞 ℚ
       let γ := RamifiedDividedPowers.bot M B
       let f := AlgHom.id B B
       Module.Flat B B ∧ γ.IsDPMorphism γ f ∧
         IsUniversalRamifiedDPEnvelope M ⊥ 1 ⊥ γ f ∧
         IsUniversalCompatibleRamifiedDPEnvelope M γ ⊥ 1 ⊥ γ f) ∧
      (let J : Ideal (MvPolynomial Unit (𝓞 ℚ)) := Ideal.span {MvPolynomial.X ()}
       let r : ℕ+ := ⟨p + 1, Nat.succ_pos p⟩
       let I := (ramifiedPDOrderIdeal M J 1).map (Ideal.Quotient.mk (ramifiedPDLevelIdeal M J r.val))
       (∃ γ : RamifiedDividedPowers M I,
          IsUniversalRamifiedDPEnvelope M J r I γ (polyToRamifiedPDLevelQuot M J r.val)) ∧
       polyToRamifiedPDLevelQuot M J r.val (MvPolynomial.X ()) ≠ 0) := by
  obtain ⟨g, c, M, v, hv, hn, hu, hmon, hm, hx⟩ := rationalDividedMonomial_nonintegral p hp
  refine ⟨g, c, M, v, hv, hn, hu, hmon, hm, hx, ⟨freeRamifiedDPAlgDpow M Unit⟩,
    ⟨RamifiedDividedPowers.bot M (𝓞 ℚ)⟩, zeroIdeal_bound M _, zeroIdeal_identity_witness M, ?_⟩
  intro _ r _
  refine ⟨?_, x_survives_ramifiedPDLevel M (p + 1) (by have := hp.pos; omega)⟩
  let u := fun _ : Unit ↦ (0 : 𝓞 ℚ)
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := 𝓞 ℚ) u) := by
    intro a
    exact ⟨MvPolynomial.C a, MvPolynomial.aeval_C _ _⟩
  have h := ramifiedPDLevelQuot_isUniversal M (by infer_instance) u hsurj r
  dsimp only [u] at h
  rw [ker_eval_zero] at h
  exact h

end NonVacuityWitness

end Masullo.ADIII
