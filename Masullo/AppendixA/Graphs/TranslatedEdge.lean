module

public import Masullo.AppendixA.Graphs.ModuleBasis
import Masullo.AppendixA.Graphs.TranslatedEdge_Imports

/-! Complete, Appendix A.

ADI v1, §3.3. The later obstruction is needed only by this leaf. -/

public section
noncomputable section
namespace Masullo.ADI.Graph
local notation "P[" n "]" => MvPolynomial (Fin n) (Polynomial ℤ)

open Masullo.ADII (h qInt)
local notation "S" => Polynomial ℤ
local notation "AA" => P[1+2]
local notation "LL" => Localization (scalarDenoms AA)
local notation "ι" => algebraMap AA LL
local notation "Xb" => (MvPolynomial.X 0 : P[1])
local notation "Cb" => (MvPolynomial.C : S →+* P[1])
local notation "qS" => (Polynomial.X : S)

/-! The proof below follows the paper's reduction but makes the one-variable obstruction of
ADI §5 explicit. By the addition law, `P₄(g−f) − P₂(f)²` lies in the graph module. The
recursion for `Y · P_n(f)` writes `[2]_q P₂(f)²` as a finite `B`-expansion whose constant
coefficient is `h²qX²`. Injectivity of the completed inclusion and uniqueness of expansions then
force `[2]_q c = h²qX² + h³c'` in `B`, which fails after `q ↦ T+1`, `X ↦ 1` (it would give
`2c₂ = 1` in `ℤ`). -/

section

/-- The translation tuple `(X+1, X+2)` of Lemma 3.3.20. -/
private def tw : Fin 2 → P[1] := fun i ↦ MvPolynomial.X 0 + ((i.val : P[1]) + 1)

local notation "PP" => presentation tw
local notation "Pf" => symbol tw 0
local notation "Pg" => symbol tw 1


private theorem tw_mixed_pair (m n : ℕ) : mixed tw ![m, n] = symbol tw 0 m * symbol tw 1 n := by
  simp only [mixed, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem tw_pair_mem (p : AA) (m n : ℕ) : ι p * (symbol tw 0 m * symbol tw 1 n) ∈ span tw := by
  rw [← tw_mixed_pair, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private theorem tw_equation_mem (i : Fin 2) : equation tw i ∈ RingHom.ker (PP).ε.toRingHom := by
  rw [(presentation_spec tw).1, ker_augment]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem tw_qInt_unit (n : ℕ) : IsUnit (ι (algebraMap S AA (qInt (n + 1)))) :=
  IsLocalization.map_units LL (⟨_, Submonoid.subset_closure ⟨n, rfl⟩⟩ : scalarDenoms AA)

private theorem tw_power_zero_arg (k : ℕ) (hk : k ≠ 0) : (PP).power k 0 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hr := (PP).power_rec 0 (zero_mem _) (Nat.succ_pos n)
  rw [map_zero] at hr
  have hs : ∑ j ∈ Finset.Icc 1 (n + 1), ι (algebraMap S AA h ^ (j - 1) * (PP).lambda.lambda j 0) *
      (PP).power (n + 1 - j) 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [TauCeti.PreLambdaStructure.lambda_apply_zero_of_ne_zero _ (by
      have := (Finset.mem_Icc.mp hj).1; omega), mul_zero, map_zero, zero_mul]
  rw [hs] at hr
  exact (tw_qInt_unit n).mul_right_eq_zero.mp hr


private theorem tw_third_minus_square :
    (PP).power 4 (ι (equation tw 1 - equation tw 0)) - Pf 2 ^ 2 ∈ span tw := by
  have h0 := tw_equation_mem 0
  have hz := (PP).power_add _ _ (tw_equation_mem 1) (neg_mem h0) 4
  have hr2 := (PP).power_add _ _ h0 (neg_mem h0) 2
  have hr3 := (PP).power_add _ _ h0 (neg_mem h0) 3
  have hr4 := (PP).power_add _ _ h0 (neg_mem h0) 4
  rw [add_neg_cancel, map_zero, tw_power_zero_arg _ (by norm_num)] at hr2 hr3 hr4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, (PP).power_zero,
    (PP).power_one, Nat.reduceSub, Nat.sub_zero, map_neg, one_mul, mul_one]
    at hz hr2 hr3 hr4
  simp only [symbol]
  rw [sub_eq_add_neg (equation tw 1), hz]
  set e := ι (equation tw 0) with he
  set f := ι (equation tw 1) with hf
  have hQ2 : (PP).power 2 (-e) = e ^ 2 - (PP).power 2 e := by linear_combination -hr2
  have hQ3 : (PP).power 3 (-e) = -e ^ 3 + 2 * e * (PP).power 2 e - (PP).power 3 e := by
    linear_combination -hr3 - e * hQ2
  have hQ4 : (PP).power 4 (-e) = -(PP).power 4 e + 2 * e * (PP).power 3 e -
      3 * e ^ 2 * (PP).power 2 e + e ^ 4 + (PP).power 2 e ^ 2 := by
    linear_combination -hr4 - e * hQ3 - (PP).power 2 e * hQ2
  have hE : (PP).power 4 (-e) + f * (PP).power 3 (-e) + (PP).power 2 f * (PP).power 2 (-e) +
      (PP).power 3 f * -e + (PP).power 4 f - (PP).power 2 e ^ 2 =
      ι (-1) * (Pf 4 * Pg 0) + ι (2 * equation tw 0) * (Pf 3 * Pg 0) +
      ι (-3 * equation tw 0 ^ 2) * (Pf 2 * Pg 0) + ι (equation tw 0 ^ 4) * (Pf 0 * Pg 0) +
      ι (-1) * (Pf 3 * Pg 1) + ι (2 * equation tw 0) * (Pf 2 * Pg 1) +
      ι (-equation tw 0 ^ 3) * (Pf 0 * Pg 1) + ι (equation tw 0 ^ 2) * (Pf 0 * Pg 2) +
      ι (-1) * (Pf 2 * Pg 2) + ι (-equation tw 0) * (Pf 0 * Pg 3) + ι 1 * (Pf 0 * Pg 4) := by
    simp only [symbol, map_mul, map_neg, map_pow, map_one, map_ofNat, (PP).power_zero,
      (PP).power_one, ← he, ← hf]
    linear_combination hQ4 + f * hQ3 + (PP).power 2 f * hQ2
  rw [hE]
  repeat' apply Submodule.add_mem
  all_goals exact tw_pair_mem _ _ _


private theorem tw_left0 : left 1 2 (tw 0) = MvPolynomial.X (Fin.castAdd 2 0) + 1 := by
  simp only [tw, left, Fin.val_zero, Nat.cast_zero, zero_add, map_add, map_one,
    MvPolynomial.rename_X]

private theorem tw_lambda_one : (PP).lambda.lambda 1 (left 1 2 (tw 0)) =
    MvPolynomial.X (Fin.castAdd 2 0) + 1 := by
  rw [TauCeti.PreLambdaStructure.lambda_one, tw_left0]

private theorem tw_lambda_add (r : ℕ) : (PP).lambda.lambda (r + 2) (left 1 2 (tw 0)) =
    MvPolynomial.X (Fin.castAdd 2 0) * (PP).lambda.lambda (r + 1) 1 +
      (PP).lambda.lambda (r + 2) 1 := by
  have hX : (PP).lambda.IsLine (MvPolynomial.X (Fin.castAdd 2 0)) := (presentation_spec tw).2.2 _
  rw [tw_left0, TauCeti.PreLambdaStructure.lambda_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun i _ ↦ by rw [hX.lambda_eq_zero (by omega), zero_mul]]
  simp only [TauCeti.PreLambdaStructure.lambda_one, TauCeti.PreLambdaStructure.lambda_zero,
    Nat.sub_zero, one_mul, zero_add, show r + 2 - (0 + 1) = r + 1 by omega]

private theorem tw_lambda_two : (PP).lambda.lambda 2 (left 1 2 (tw 0)) =
    MvPolynomial.X (Fin.castAdd 2 0) := by
  have h1 : (PP).lambda.IsLine 1 := (PP).special.isLine_one
  rw [tw_lambda_add 0, h1.lambda_eq_zero le_rfl, TauCeti.PreLambdaStructure.lambda_one,
    mul_one, add_zero]

private theorem tw_lambda_big (r : ℕ) (hr : 3 ≤ r) : (PP).lambda.lambda r (left 1 2 (tw 0)) = 0 := by
  have h1 : (PP).lambda.IsLine 1 := (PP).special.isLine_one
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show r + 3 = (r + 1) + 2 by omega, tw_lambda_add, h1.lambda_eq_zero (by omega),
    h1.lambda_eq_zero (by omega), mul_zero, add_zero]

private theorem tw_mul_symbol :
    ι (MvPolynomial.X (Fin.natAdd 1 0)) * Pf 1 = ι (MvPolynomial.C (qInt 2)) * Pf 2 +
      (ι (MvPolynomial.C Polynomial.X) * (ι (MvPolynomial.X (Fin.castAdd 2 0)) + 1) * Pf 1 +
        ι (MvPolynomial.C h) * ι (MvPolynomial.X (Fin.castAdd 2 0))) ∧
    ι (MvPolynomial.X (Fin.natAdd 1 0)) * Pf 2 = ι (MvPolynomial.C (qInt 3)) * Pf 3 +
      (ι (MvPolynomial.C Polynomial.X) ^ 2 * (ι (MvPolynomial.X (Fin.castAdd 2 0)) + 1) * Pf 2 +
        ι (MvPolynomial.C h) * ι (MvPolynomial.C Polynomial.X) *
          ι (MvPolynomial.X (Fin.castAdd 2 0)) * Pf 1) ∧
    ι (MvPolynomial.X (Fin.natAdd 1 0)) * Pf 3 = ι (MvPolynomial.C (qInt 4)) * Pf 4 +
      (ι (MvPolynomial.C Polynomial.X) ^ 3 * (ι (MvPolynomial.X (Fin.castAdd 2 0)) + 1) * Pf 3 +
        ι (MvPolynomial.C h) * ι (MvPolynomial.C Polynomial.X) ^ 2 *
          ι (MvPolynomial.X (Fin.castAdd 2 0)) * Pf 2) := by
  have h1 := mul_symbol tw 0 1
  have h2 := mul_symbol tw 0 2
  have h3 := mul_symbol tw 0 3
  rw [show Finset.Icc 1 (1 + 1) = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton] at h1
  rw [show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h2
  rw [show Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h3
  simp only [tw_lambda_one, tw_lambda_two, tw_lambda_big 3 (by norm_num),
    tw_lambda_big 4 (by norm_num),
    show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl, show (3 + 1 : ℕ) = 4 from rfl,
    Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one, mul_zero, map_zero, zero_mul, add_zero,
    map_mul, map_add, map_one, map_pow, symbol, (PP).power_zero] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

private theorem tw_square_identity :
    ι (MvPolynomial.C (qInt 2)) * Pf 2 ^ 2 =
      ι (left 1 2 (Cb (h ^ 2 * qS) * Xb ^ 2)) +
      ι (left 1 2 (Cb (h * qS * (qS ^ 2 - 1)) * Xb * (Xb + 1))) * Pf 1 +
      ι (left 1 2 (Cb (qInt 3 * h * qS ^ 2) * Xb + Cb (qS ^ 4) * (Xb + 1) ^ 2 +
        Cb (h * qS * qInt 2) * Xb - Cb ((1 + qS) * qS ^ 2) * (Xb + 1) ^ 2 +
        Cb qS * (Xb + 1) ^ 2 - Cb h * Xb)) * Pf 2 +
      ι (left 1 2 (Cb (qInt 3 * (qS ^ 3 + qS ^ 2 - 1 - qS)) * (Xb + 1))) * Pf 3 +
      ι (left 1 2 (Cb (qInt 3 * qInt 4))) * Pf 4 := by
  obtain ⟨E1, E2, E3⟩ := tw_mul_symbol
  have hs1 : Pf 1 = ι (MvPolynomial.X (Fin.natAdd 1 0)) -
      (ι (MvPolynomial.X (Fin.castAdd 2 0)) + 1) := by
    rw [symbol, (PP).power_one, equation, tw_left0, map_sub, map_add, map_one]
  simp only [left, map_mul, map_add, map_sub, map_pow, map_one, MvPolynomial.rename_C,
    MvPolynomial.rename_X]
  set y := ι (MvPolynomial.X (Fin.natAdd 1 0))
  set x := ι (MvPolynomial.X (Fin.castAdd 2 0))
  set q := ι (MvPolynomial.C qS)
  set hh := ι (MvPolynomial.C h)
  set k3 := ι (MvPolynomial.C (qInt 3))
  linear_combination (-Pf 2 + hh * q * x) * E1 + (y - (1 + q) * (x + 1) + q ^ 2 * (x + 1)) * E2 +
    k3 * E3 + (y - q * (x + 1)) * Pf 2 * hs1

private theorem tw_no_solution (α β : Polynomial ℤ) :
    (Polynomial.X + 2) * α ≠ Polynomial.X ^ 2 * (Polynomial.X + 1) + Polynomial.X ^ 3 * β := by
  intro H
  have hX : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
  have step (γ : Polynomial ℤ) (hγ : 2 * γ.eval 0 = 0) : ∃ δ, γ = Polynomial.X * δ := by
    refine Polynomial.X_dvd_iff.mpr ?_
    rw [Polynomial.coeff_zero_eq_eval_zero]
    omega
  obtain ⟨α₁, rfl⟩ := step α (by
    have := congrArg (Polynomial.eval 0) H
    simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, zero_add, Polynomial.eval_pow,
      Polynomial.eval_one, ne_eq, not_false_eq_true, zero_pow, mul_one, zero_mul, add_zero] using this)
  have H1 : (Polynomial.X + 2) * α₁ = Polynomial.X * (Polynomial.X + 1) + Polynomial.X ^ 2 * β :=
    mul_left_cancel₀ hX (by linear_combination H)
  obtain ⟨α₂, rfl⟩ := step α₁ (by
    have := congrArg (Polynomial.eval 0) H1
    simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, zero_add, Polynomial.eval_pow,
      Polynomial.eval_one, ne_eq, not_false_eq_true, zero_pow, mul_one, zero_mul, add_zero] using this)
  have H2 : (Polynomial.X + 2) * α₂ = Polynomial.X + 1 + Polynomial.X * β :=
    mul_left_cancel₀ hX (by linear_combination H1)
  have := congrArg (Polynomial.eval 0) H2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
    zero_add, Polynomial.eval_one, zero_mul, add_zero] at this
  omega

private theorem tw_expansion_add (c c' : (Fin 2 → ℕ) →₀ P[1]) :
    expansion tw (c + c') = expansion tw c + expansion tw c' :=
  Finsupp.sum_add_index' (fun _ ↦ by rw [map_zero, map_zero, zero_mul])
    (fun _ _ _ ↦ by rw [map_add, map_add, add_mul])

private theorem tw_expansion_smul (b : P[1]) (c : (Fin 2 → ℕ) →₀ P[1]) :
    expansion tw (b • c) = ι (left 1 2 b) * expansion tw c := by
  rw [expansion, expansion, Finsupp.sum_smul_index' (fun _ ↦ by rw [map_zero, map_zero, zero_mul]),
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, map_mul, map_mul, mul_assoc]

private theorem tw_expansion_single (ν : Fin 2 → ℕ) (b : P[1]) :
    expansion tw (Finsupp.single ν b) = ι (left 1 2 b) * mixed tw ν := by
  rw [expansion, Finsupp.sum_single_index (by rw [map_zero, map_zero, zero_mul])]

private theorem tw_idx_ne (n : ℕ) (hn : n ≠ 0) : (![n, 0] : Fin 2 → ℕ) ≠ ![0, 0] := fun H ↦
  hn (by simpa only [Matrix.cons_val_zero] using congr_fun H 0)

/-- The coefficient vector of `[2]_q · P₂(f)²`. -/
private def twSquareCoeffs : (Fin 2 → ℕ) →₀ P[1] :=
  Finsupp.single ![0, 0] (Cb (h ^ 2 * qS) * Xb ^ 2) +
  Finsupp.single ![1, 0] (Cb (h * qS * (qS ^ 2 - 1)) * Xb * (Xb + 1)) +
  Finsupp.single ![2, 0] (Cb (qInt 3 * h * qS ^ 2) * Xb + Cb (qS ^ 4) * (Xb + 1) ^ 2 +
        Cb (h * qS * qInt 2) * Xb - Cb ((1 + qS) * qS ^ 2) * (Xb + 1) ^ 2 +
        Cb qS * (Xb + 1) ^ 2 - Cb h * Xb) +
  Finsupp.single ![3, 0] (Cb (qInt 3 * (qS ^ 3 + qS ^ 2 - 1 - qS)) * (Xb + 1)) +
  Finsupp.single ![4, 0] (Cb (qInt 3 * qInt 4))

private theorem tw_square_expansion :
    ι (MvPolynomial.C (qInt 2)) * Pf 2 ^ 2 = expansion tw twSquareCoeffs := by
  have hs'0 : Pg 0 = 1 := (PP).power_zero _
  have hs0 : Pf 0 = 1 := (PP).power_zero _
  rw [twSquareCoeffs]
  simp only [tw_expansion_add, tw_expansion_single, tw_mixed_pair, hs'0, hs0, mul_one]
  exact tw_square_identity

private theorem tw_square_coeff : twSquareCoeffs ![0, 0] = Cb (h ^ 2 * qS) * Xb ^ 2 := by
  simp only [twSquareCoeffs, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (tw_idx_ne 1 one_ne_zero).symm, Finsupp.single_eq_of_ne (tw_idx_ne 2 two_ne_zero).symm,
    Finsupp.single_eq_of_ne (tw_idx_ne 3 three_ne_zero).symm, Finsupp.single_eq_of_ne (tw_idx_ne 4 four_ne_zero).symm,
    add_zero]

/-- Specialize `q ↦ T + 1` (so `h ↦ T`) and `X ↦ 1`. -/
private def twSigma : P[1] →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)) fun _ ↦ 1

private theorem twSigma_C (a : S) : twSigma (Cb a) = Polynomial.eval₂ Polynomial.C (Polynomial.X + 1) a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem twSigma_X : twSigma Xb = 1 := MvPolynomial.eval₂Hom_X' _ _ _

private theorem tw_coeff_contradiction (α β : P[1])
    (H : Cb (qInt 2) * α = Cb (h ^ 2 * qS) * Xb ^ 2 + Cb (h ^ 3) * β) : False := by
  have H' := congrArg twSigma H
  simp only [map_add, map_mul, map_pow, twSigma_C, twSigma_X, h, Masullo.ADII.qInt_eq_sum,
    Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_one,
    pow_zero, pow_one, zero_add, one_pow, mul_one, add_sub_cancel_right] at H'
  exact tw_no_solution (twSigma α) (twSigma β) (by linear_combination H')

/-- Paper: Complete Lemma A.3.3.23, p. 482. For Y=X+1, Z=X+2, the fourth corrected power
of Z−Y−1 lies outside the completed simultaneous module for the two differences
based at X. Membership is tested inside the completed scalar localization. -/
theorem translated_third_edge :
    let t : Fin 2 → P[1] := fun i ↦ MvPolynomial.X 0 + ((i.val : P[1]) + 1)
    let A := P[1+2]
    let L := Localization (scalarDenoms A)
    let v := equation t 1 - equation t 0
    let z := (presentation t).power 4 (algebraMap A L v)
    AdicCompletion.of (hIdeal A) L z ∉ Set.range (AdicCompletion.map (hIdeal A) (span t).subtype) := by
  show AdicCompletion.of (hIdeal AA) LL ((PP).power 4 (ι (equation tw 1 - equation tw 0))) ∉
    Set.range (AdicCompletion.map (hIdeal AA) (span tw).subtype)
  rintro ⟨x, hx⟩
  let u : span tw := ⟨_, tw_third_minus_square⟩
  let m : span tw := ⟨ι (MvPolynomial.C (qInt 2)) * Pf 2 ^ 2, (mem_span_iff tw _).mpr
    ⟨_, tw_square_expansion.symm⟩⟩
  have hy : (algebraMap S AA (qInt 2)) • (x - AdicCompletion.of (hIdeal AA) (span tw) u) =
      AdicCompletion.of (hIdeal AA) (span tw) m := by
    apply (completion_closure tw).1
    rw [LinearMap.map_smul_of_tower, map_sub, hx, AdicCompletion.map_of, AdicCompletion.map_of,
      ← map_sub, ← map_smul]
    congr 1
    simp only [Submodule.subtype_apply, u, m, sub_sub_cancel, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (hIdeal AA) (span tw) 3 x)
  have h3 := congrArg (AdicCompletion.eval (hIdeal AA) (span tw) 3) hy
  rw [map_smul, map_sub, ← hw, AdicCompletion.eval_of, AdicCompletion.eval_of, Submodule.mkQ_apply,
    Submodule.mkQ_apply, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, hIdeal, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h3
  obtain ⟨r, -, hr⟩ := h3
  have hv := congrArg Subtype.val hr
  obtain ⟨c, hc⟩ := (mem_span_iff tw _).mp (w - u).prop
  obtain ⟨c', hc'⟩ := (mem_span_iff tw _).mp r.prop
  have hlC (a : S) : ι (left 1 2 (Cb a)) = ι (algebraMap S AA a) := by
    rw [left, MvPolynomial.rename_C, MvPolynomial.algebraMap_eq]
  have hexp : expansion tw (Cb (qInt 2) • c) = expansion tw (twSquareCoeffs + Cb (h ^ 3) • c') := by
    rw [tw_expansion_smul, tw_expansion_add, tw_expansion_smul, hc, hc', ← tw_square_expansion,
      hlC, hlC]
    have hu : (u : LL) = (PP).power 4 (ι (equation tw 1 - equation tw 0)) - Pf 2 ^ 2 := rfl
    have hm : (m : LL) = ι (MvPolynomial.C (qInt 2)) * Pf 2 ^ 2 := rfl
    simp only [Submodule.coe_sub, Submodule.coe_smul, Algebra.smul_def, map_pow] at hv ⊢
    rw [hu, hm] at hv
    linear_combination -hv
  have hcoef := congrArg (· ![0, 0]) (expansion_injective tw hexp)
  simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, tw_square_coeff] at hcoef
  exact tw_coeff_contradiction _ _ hcoef

end

end Masullo.ADI.Graph
