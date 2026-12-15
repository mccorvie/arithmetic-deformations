module

public import Masullo.AppendixA.CoordinateChange.FlagFaceMaps
public import Masullo.AppendixA.Graphs.RankOneComposition
public import Mathlib.Algebra.DualNumber
import Masullo.AppendixA.CoordinateChange.LiftGraphExamples_Imports

/-! Complete, Appendix A.

ADI v1, §§3.1–3.4. Concrete coefficient tests and roofs for enlarged targets. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory Limits
open scoped Classical TensorProduct
attribute [local instance] HasDerivedCategory.standard
open Masullo.ADII (h)
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

section purePowersHelpers
open MvPolynomial Finsupp

private abbrev ppM1 : Fin 2 →₀ ℕ := single 0 2 + single 1 1
private abbrev ppM2 : Fin 2 →₀ ℕ := single 0 1 + single 1 2

/-- The integral functional `coeff(u²v) - coeff(uv²)`. -/
private def ppPsi (g : MvPolynomial (Fin 2) ℤ) : ℤ := (g).coeff (ppM1) - (g).coeff (ppM2)

private lemma ppFin2_ext {x y : Fin 2 →₀ ℕ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ Finsupp.ext fun i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma ppDegree (x : Fin 2 →₀ ℕ) : x.degree = x 0 + x 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma ppPsi_eq_zero {g : MvPolynomial (Fin 2) ℤ} {k : ℕ} (hk : 4 ≤ k)
    (hg : g ∈ idealOfVars (Fin 2) ℤ ^ k) : ppPsi g = 0 := by
  rw [mem_pow_idealOfVars_iff'] at hg
  rw [ppPsi, hg ppM1 (by simp [ppDegree]; omega), hg ppM2 (by simp [ppDegree]; omega), sub_zero]

private lemma ppPsi_add (f g : MvPolynomial (Fin 2) ℤ) : ppPsi (f + g) = ppPsi f + ppPsi g := by
  simp only [ppPsi, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

private lemma ppPsi_smul (c : ℤ) (f : MvPolynomial (Fin 2) ℤ) : ppPsi (C c * f) = c * ppPsi f := by
  simp only [ppPsi, coeff_C_mul]; ring

/-- Linear part of an element of the variable ideal. -/
private def ppLin (c0 c1 : ℤ) : MvPolynomial (Fin 2) ℤ :=
  monomial (single 0 1) c0 + monomial (single 1 1) c1

private lemma ppLin_mem (c0 c1 : ℤ) : ppLin c0 c1 ∈ idealOfVars (Fin 2) ℤ := by
  rw [← pow_one (idealOfVars (Fin 2) ℤ), mem_pow_idealOfVars_iff']
  intro x hx
  rw [ppDegree] at hx
  have : x = 0 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
  subst this
  simp [ppLin, coeff_monomial]

private lemma ppDecomp {a : MvPolynomial (Fin 2) ℤ} (ha : a ∈ idealOfVars (Fin 2) ℤ) :
    a - ppLin ((a).coeff (single 0 1)) ((a).coeff (single 1 1)) ∈ idealOfVars (Fin 2) ℤ ^ 2 := by
  rw [← pow_one (idealOfVars (Fin 2) ℤ), mem_pow_idealOfVars_iff'] at ha
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [ppDegree] at hx
  rw [AddMonoidAlgebra.coeff_sub_apply, ppLin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial]
  rcases (by omega : x 0 + x 1 = 0 ∨ (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1)) with h | h | h
  · have hx0 : x = 0 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
    subst hx0
    simp [ha 0 (by simp)]
  · have hx0 : x = single 0 1 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
    subst hx0
    simp [ppFin2_ext]
  · have hx0 : x = single 1 1 := ppFin2_ext.2 ⟨by simp; omega, by simp; omega⟩
    subst hx0
    simp [ppFin2_ext]

private lemma ppPsi_lin_sq (c0 c1 : ℤ) : ppPsi (ppLin c0 c1 ^ 2) = 0 := by
  simp only [ppPsi, ppLin, sq, add_mul, mul_add, monomial_mul_monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    ppFin2_ext]
  simp

private lemma ppPsi_lin_cube (c0 c1 : ℤ) :
    ppPsi (ppLin c0 c1 ^ 3) = 3 * (c0 * c1 * (c0 - c1)) := by
  simp only [ppPsi, ppLin, pow_succ, pow_zero, one_mul, add_mul, mul_add, monomial_mul_monomial,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ppFin2_ext]
  simp
  ring

private lemma ppMain {a : MvPolynomial (Fin 2) ℤ} (ha : a ∈ idealOfVars (Fin 2) ℤ) (n : ℕ) :
    (n.factorial : ℤ) ∣ ppPsi (a ^ n) := by
  set L := ppLin ((a).coeff (single 0 1)) ((a).coeff (single 1 1)) with hL
  have hr := ppDecomp ha
  rw [← hL] at hr
  set r := a - L with hrdef
  have hLm : L ∈ idealOfVars (Fin 2) ℤ := ppLin_mem _ _
  have har : a = L + r := by rw [hrdef]; ring
  match n with
  | 0 => simp [ppPsi, coeff_one]  -- check
  | 1 => simp
  | 2 =>
    have h4 : r ^ 2 ∈ idealOfVars (Fin 2) ℤ ^ 4 := by
      simpa [← pow_mul] using Ideal.pow_mem_pow hr 2
    have : a ^ 2 = L ^ 2 + C 2 * (L * r) + r ^ 2 := by rw [har]; simp only [map_ofNat]; ring
    rw [this, ppPsi_add, ppPsi_add, ppPsi_smul, ppPsi_lin_sq, ppPsi_eq_zero le_rfl h4]
    exact ⟨ppPsi (L * r), by simp⟩
  | 3 =>
    have h4 : 3 * (L ^ 2 * r) + 3 * (L * r ^ 2) + r ^ 3 ∈ idealOfVars (Fin 2) ℤ ^ 4 := by
      have hL2 : L ^ 2 ∈ idealOfVars (Fin 2) ℤ ^ 2 := Ideal.pow_mem_pow hLm 2
      have hr2 : r ^ 2 ∈ idealOfVars (Fin 2) ℤ ^ 4 := by
        simpa [← pow_mul] using Ideal.pow_mem_pow hr 2
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · refine Ideal.mul_mem_left _ _ ?_
        simpa [← pow_add] using Ideal.mul_mem_mul hL2 hr
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hr2)
      · rw [pow_succ]; exact Ideal.mul_mem_right _ _ hr2
    have : a ^ 3 = L ^ 3 + (3 * (L ^ 2 * r) + 3 * (L * r ^ 2) + r ^ 3) := by rw [har]; ring
    rw [this, ppPsi_add, ppPsi_eq_zero le_rfl h4, add_zero, ppPsi_lin_cube]
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ((a).coeff (single 0 1)) * ((a).coeff (single 1 1)) *
        (((a).coeff (single 0 1)) - ((a).coeff (single 1 1))) := by
      rcases Int.even_or_odd ((a).coeff (single 0 1)) with h0 | h0 <;>
      rcases Int.even_or_odd ((a).coeff (single 1 1)) with h1 | h1
      · exact (h0.mul_right _).mul_right _ |>.two_dvd
      · exact (h0.mul_right _).mul_right _ |>.two_dvd
      · exact (h1.mul_left _).mul_right _ |>.two_dvd
      · exact ((h0.sub_odd h1).mul_left _).two_dvd
    exact ⟨k, by rw [hk]; simp [Nat.factorial]; ring⟩
  | n + 4 =>
    rw [ppPsi_eq_zero (k := n + 4) (by omega) (Ideal.pow_mem_pow ha _)]
    exact dvd_zero _

end purePowersHelpers

/-- Paper: Complete Remark A.3.1.8, p. 467. After specializing both source coordinates to zero,
the integral span of pure divided powers of elements of (u,v) misses u²v/2. -/
theorem Graph.pure_powers_miss_mixed :
    let A := MvPolynomial (Fin 2) ℤ
    let B := MvPolynomial (Fin 2) ℚ
    let I : Ideal A := Ideal.span (Set.range MvPolynomial.X)
    let red : A →+* B := MvPolynomial.map (Int.castRingHom ℚ)
    let u : B := MvPolynomial.X 0
    let v : B := MvPolynomial.X 1
    (1/2 : ℚ) • (u^2*v) ∉ Submodule.span ℤ
      {z : B | ∃ (n : ℕ) (a : A), a ∈ I ∧ z = (n.factorial : ℚ)⁻¹ • (red a)^n} := by
  intro A B I red u v hmem
  let φ : B →ₗ[ℤ] ℚ := (MvPolynomial.lcoeff ℚ ppM1 - MvPolynomial.lcoeff ℚ ppM2).restrictScalars ℤ
  have hφ : ∀ g : B, φ g = (g).coeff (ppM1) - (g).coeff (ppM2) := fun g ↦ rfl
  have hle : Submodule.span ℤ
      {z : B | ∃ (n : ℕ) (a : A), a ∈ I ∧ z = (n.factorial : ℚ)⁻¹ • (red a)^n} ≤
      (Submodule.span ℤ {(1 : ℚ)}).comap φ := by
    rw [Submodule.span_le]
    rintro z ⟨n, a, ha, rfl⟩
    obtain ⟨k, hk⟩ := ppMain ha n
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_span_singleton]
    refine ⟨k, ?_⟩
    rw [hφ, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, ← map_pow,
      MvPolynomial.coeff_map, MvPolynomial.coeff_map, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← map_sub]
    have : (Int.castRingHom ℚ) (((a ^ n)).coeff (ppM1) - ((a ^ n)).coeff (ppM2))
        = (n.factorial : ℚ) * k := by
      rw [show ((a ^ n)).coeff (ppM1) - ((a ^ n)).coeff (ppM2) = ppPsi (a ^ n)
        from rfl, hk]
      simp
    rw [this, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul,
      zsmul_eq_mul, mul_one]
  have h := hle hmem
  rw [Submodule.mem_comap, Submodule.mem_span_singleton, hφ] at h
  obtain ⟨k, hk⟩ := h
  have hu : u ^ 2 * v = MvPolynomial.monomial ppM1 (1 : ℚ) := by
    simp only [u, v]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hu, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial] at hk
  simp [ppFin2_ext] at hk
  have : (2 * k : ℚ) = 1 := by rw [hk]; norm_num
  have : (2 * k : ℤ) = 1 := by exact_mod_cast this
  omega


section splitSelectorHelpers
variable (C : Type*) [CommRing C]

private lemma sel_decomp (a : C × C) :
    a = algebraMap C (C × C) a.1 + (a.2 - a.1) • ((0,1) : C × C) := by
  ext <;> simp

private lemma sel_key (e : (C × C) ⊗[C] (C × C))
    (he : e * (((0,1) : C × C) ⊗ₜ[C] (1 : C × C)) = e * ((1 : C × C) ⊗ₜ[C] ((0,1) : C × C)))
    (a : C × C) :
    e * (a ⊗ₜ[C] (1 : C × C)) = e * ((1 : C × C) ⊗ₜ[C] a) := by
  rw [sel_decomp C a]
  simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_add, mul_smul_comm, he]

private lemma sel_mu (e : (C × C) ⊗[C] (C × C))
    (he : ∀ a : C × C, e * (a ⊗ₜ[C] (1 : C × C)) = e * ((1 : C × C) ⊗ₜ[C] a))
    (x : (C × C) ⊗[C] (C × C)) :
    e * x = e * ((1 : C × C) ⊗ₜ[C] (Algebra.TensorProduct.lmul' C x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have : a ⊗ₜ[C] b = (a ⊗ₜ[C] (1 : C × C)) * ((1 : C × C) ⊗ₜ[C] b) := by simp
    rw [this, ← mul_assoc, he, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.lmul'_apply_tmul,
      mul_one]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, TensorProduct.tmul_add, mul_add]

end splitSelectorHelpers

/-- Paper: Complete Example A.3.3.18, p. 479. On the split étale double cover the selector
has the displayed polynomial representative and kills exactly the off-diagonal factors. -/
theorem split_selector (C : Type*) [CommRing C] [Nontrivial C] :
    let R := C × C
    let z : R := (0,1)
    let l := z ⊗ₜ[C] (1 : R)
    let r := (1 : R) ⊗ₜ[C] z
    let e := l*r + (1-l)*(1-r)
    let μ : (R ⊗[C] R) →ₐ[C] R := Algebra.TensorProduct.lmul' C
    IsIdempotentElem e ∧ μ e = 1 ∧ e ≠ 1 ∧ (∀ x, μ x = 0 ↔ e*x = 0) ∧
      ∃ f : Localization.Away e ≃+* R, ∀ x, f (algebraMap _ _ x) = μ x := by
  intro R z l r e μ
  have hz : z * z = z := by
    exact Prod.ext (mul_zero (0 : C)) (mul_one (1 : C))
  have hl : IsIdempotentElem l := by
    simp only [IsIdempotentElem, l, Algebra.TensorProduct.tmul_mul_tmul, hz, mul_one]
  have hr : IsIdempotentElem r := by
    simp only [IsIdempotentElem, r, Algebra.TensorProduct.tmul_mul_tmul, hz, mul_one]
  have hee : IsIdempotentElem e := by
    show e * e = e
    simp only [e]
    linear_combination (1 - 4*r + 4*r^2) * hl.eq + hr.eq
  have hμl : μ l = z := by simp [μ, l]
  have hμr : μ r = z := by simp [μ, r]
  have hμe : μ e = 1 := by
    simp only [e, map_add, map_mul, map_sub, map_one, hμl, hμr]; linear_combination 2 * hz
  have helr : e * l = e * r := by
    have h1 : e * l = l * r := by
      simp only [e]; linear_combination (2*r - 1) * hl.eq
    have h2 : e * r = l * r := by
      simp only [e]; linear_combination (2*l - 1) * hr.eq
    rw [h1, h2]
  have hkey := sel_mu C e (sel_key C e helr)
  have hμ1 : ∀ x, μ (e * x) = μ x := fun x ↦ by rw [map_mul, hμe, one_mul]
  have hiff : ∀ x y, μ x = μ y ↔ e * x = e * y := fun x y ↦
    ⟨fun h ↦ by rw [hkey x, hkey y, h], fun h ↦ by rw [← hμ1 x, h, hμ1]⟩
  refine ⟨hee, hμe, ?_, fun x ↦ by simpa [mul_zero, map_zero] using hiff x 0, ?_⟩
  · intro h1
    let g : R ⊗[C] R →ₐ[C] C :=
      Algebra.TensorProduct.productMap (AlgHom.snd C C C) (AlgHom.fst C C C)
    have : g e = 0 := by
      simp [g, e, l, r]
      exact (by simp : (1 : C) * 0 + (1 - 1) * (1 - 0) = 0)
    rw [h1, map_one] at this
    exact one_ne_zero this
  · let _ : Algebra (R ⊗[C] R) R := μ.toRingHom.toAlgebra
    have hloc : IsLocalization.Away e R :=
      IsLocalization.away_of_isIdempotentElem_of_mul hee (fun x y ↦ hiff x y)
        (fun y ↦ ⟨(1 : R) ⊗ₜ[C] y, by simp [RingHom.algebraMap_toAlgebra, μ]⟩)
    exact ⟨(IsLocalization.algEquiv (Submonoid.powers e) (Localization.Away e) R).toRingEquiv,
      fun x ↦ by simp [RingHom.algebraMap_toAlgebra]⟩


section nonregularEquation

open TauCeti
open TrivSqZeroExt
open scoped Classical Pointwise
local notation "DA" => DualNumber S
local notation "epsS" => (DualNumber.eps : DA)

section

private theorem sec3s_polynomial_split (x : Polynomial S) :
    x = x.divX.divX * Polynomial.X ^ 2 + Polynomial.C (x.coeff 1) * Polynomial.X +
      Polynomial.C (x.coeff 0) := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add x, ← Polynomial.divX_mul_X_add x.divX]
  rw [Polynomial.coeff_divX]
  ring

private theorem sec3s_aeval (x : Polynomial S) :
    Polynomial.aeval epsS x = inl (x.coeff 0) + inr (x.coeff 1) := by
  conv_lhs => rw [sec3s_polynomial_split x]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    DualNumber.eps_pow_two, mul_zero, zero_add, TrivSqZeroExt.algebraMap_eq_inl]
  ext <;> simp

-- Newton's recurrence detects λ-stability after evaluation in the torsion-free quotient.
private theorem sec3s_lambda_kernel (V : Presentation (Polynomial S) S)
    (hX : V.lambda.IsLine Polynomial.X) :
    V.lambda.IsLambdaIdeal (RingHom.ker (Polynomial.aeval epsS).toRingHom) := by
  let f : Polynomial S →ₐ[S] DA := Polynomial.aeval epsS
  apply V.lambda.isLambdaIdeal_iff.mpr
  intro n hn x hx
  have hz : f x = 0 := RingHom.mem_ker.mp hx
  rw [show f x = inl (x.coeff 0) + inr (x.coeff 1) from sec3s_aeval x] at hz
  have h0 := congrArg (fst (M := S)) hz
  have h1 := congrArg (snd (R := S)) hz
  simp only [fst_add, fst_inl, fst_inr, add_zero, fst_zero] at h0
  simp only [snd_add, snd_inl, snd_inr, zero_add, snd_zero] at h1
  obtain ⟨b, rfl⟩ : ∃ b, x = b * Polynomial.X ^ 2 := by
    refine ⟨x.divX.divX, ?_⟩
    conv_lhs => rw [sec3s_polynomial_split x]
    rw [h0, h1, map_zero, zero_mul, add_zero, add_zero]
  let x : Polynomial S := b * Polynomial.X ^ 2
  have had (k : ℕ) (hk : k ≠ 0) : f (V.lambda.adams k x) = 0 := by
    have hp : V.lambda.adams k (Polynomial.X ^ 2) =
        V.lambda.adams k Polynomial.X ^ 2 := by
      simpa only [PreLambdaStructure.IsSpecial.coe_adamsRingHom] using
        map_pow (V.special.adamsRingHom hk) Polynomial.X 2
    have hv : f Polynomial.X = epsS := Polynomial.aeval_X _
    dsimp only [x]
    rw [V.special.adams_mul, hp, hX.adams_eq_pow hk, map_mul, map_pow, map_pow, hv,
      ← pow_mul, pow_eq_zero_of_le (by omega : 2 ≤ k * 2)
        (DualNumber.eps_pow_two (R := S)), mul_zero]
  apply RingHom.mem_ker.mpr
  have hnew := congrArg f (V.lambda.adams_eq_sum n x)
  simp only [had n hn, map_add, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
    at hnew
  have hz : (∑ i ∈ Finset.Ico 1 n, (-1 : DA) ^ (i + 1) * f (V.lambda.lambda i x) *
      f (V.lambda.adams (n - i) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := (Finset.mem_Ico.mp hi).2
    rw [had (n - i) (by omega), mul_zero]
  rw [hz, zero_add, mul_assoc] at hnew
  have hc := ((isUnit_one (M := DA)).neg.pow (n + 1)).mul_right_inj.mp
    (hnew.symm.trans (mul_zero _).symm)
  have hn' : (n : S) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfst := congrArg (fst (M := S)) hc
  have hsnd := congrArg (snd (R := S)) hc
  simp only [fst_mul, fst_natCast, fst_zero] at hfst
  simp only [DualNumber.snd_mul, fst_natCast, snd_natCast, zero_mul, add_zero, snd_zero] at hsnd
  exact TrivSqZeroExt.ext ((mul_eq_zero.mp hfst).resolve_left hn')
    ((mul_eq_zero.mp hsnd).resolve_left hn')

private theorem sec3s_augmentation_kernel :
    Ideal.span {epsS} = RingHom.ker (fstHom S S S).toRingHom := by
  apply le_antisymm
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr rfl))
  · intro a ha
    have hfst : a.fst = 0 := RingHom.mem_ker.mp ha
    refine Ideal.mem_span_singleton'.mpr ⟨inl a.snd, ?_⟩
    ext
    · simp only [fst_mul, fst_inl, DualNumber.fst_eps, mul_zero, hfst]
    · simp only [DualNumber.snd_mul, fst_inl, snd_inl, DualNumber.fst_eps,
        DualNumber.snd_eps, mul_one, mul_zero, add_zero]

private theorem sec3s_dual_presentation :
    ∃ U : Presentation DA S, U.arity = 1 ∧
      (∀ i, U.equation i = epsS) ∧ U.ε = fstHom S S S ∧ U.lambda.IsLine epsS := by
  obtain ⟨V, _, hX, _, _, _⟩ := Presentation.nonLambdaKernel_witness
  let f : Polynomial S →ₐ[S] DA := Polynomial.aeval epsS
  have honto : Function.Surjective f := by
    intro a
    refine ⟨Polynomial.C a.fst + Polynomial.C a.snd * Polynomial.X, ?_⟩
    simp only [f, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      TrivSqZeroExt.algebraMap_eq_inl]
    apply TrivSqZeroExt.ext <;> simp
  let I := RingHom.ker f.toRingHom
  let e : (Polynomial S ⧸ I) ≃ₐ[S] DA := Ideal.quotientKerAlgEquivOfSurjective honto
  have hf (x : Polynomial S) : e (Ideal.Quotient.mk I x) = f x :=
    Ideal.quotientKerAlgEquivOfSurjective_mk honto x
  have hs : V.lambda.IsLambdaIdeal I := sec3s_lambda_kernel V hX
  let Λ := V.lambda.quotient I hs
  let L : PreLambdaStructure DA := {
    lambda := fun n a ↦ e (Λ.lambda n (e.symm a))
    lambda_zero := fun a ↦ by rw [Λ.lambda_zero, map_one]
    lambda_one := fun a ↦ by rw [Λ.lambda_one, e.apply_symm_apply]
    lambda_add := fun n a b ↦ by simp only [map_add, Λ.lambda_add, map_sum, map_mul] }
  let g : PreLambdaHom Λ L :=
    ⟨e.toRingEquiv.toRingHom, fun n a ↦ by
      show e (Λ.lambda n a) = e (Λ.lambda n (e.symm (e a)))
      rw [e.symm_apply_apply]⟩
  let p := g.comp (V.lambda.quotientMk I hs)
  have hp (x : Polynomial S) : p x = f x := by
    simp only [p, PreLambdaHom.comp_apply]
    have hmk := congrFun (V.lambda.coe_quotientMk I hs) x
    rw [hmk]
    exact hf x
  have hq : p (algebraMap S (Polynomial S) Polynomial.X) = algebraMap S DA Polynomial.X :=
    (hp _).trans (f.commutes _)
  have hv : p Polynomial.X = epsS := (hp _).trans (Polynomial.aeval_X _)
  let U : Presentation DA S :=
    { lambda := L
      special := (V.special.quotient hs).of_surjective g e.surjective
      adams_q := fun n hn ↦ by rw [← hq, ← p.map_adams, V.adams_q n hn, map_pow]
      flat := inferInstanceAs (Module.Flat S (S × S))
      finiteType := Algebra.FiniteType.of_surjective f honto
      smooth := inferInstance
      ε := fstHom S S S
      onto := fun a ↦ ⟨inl a, rfl⟩
      arity := 1
      equation := fun _ ↦ epsS
      generates := by rw [Set.range_const, sec3s_augmentation_kernel] }
  exact ⟨U, rfl, fun _ ↦ rfl, rfl, hv ▸ p.map_isLine hX⟩
end

section
open Crystalline DividedPowers

local notation "K" => ZMod 2
local notation "B" => DividedPowerAlgebra K (Unit →₀ K)
local notation "u" => dividedPowerPolynomialVariable K ()
local notation "PD" => (dividedPowerPolynomialDividedPowerRing (botDPRing K) Unit)
local notation "idx" => (Finsupp.single () : ℕ → Unit →₀ ℕ)

private theorem sec3s_char_two : (2 : B) = 0 := by
  exact (map_ofNat (algebraMap K B) 2).symm.trans
    ((congrArg (algebraMap K B) (ZMod.natCast_self 2)).trans (map_zero _))

private theorem sec3s_variable_sq : u * u = 0 := by
  rw [dividedPowerPolynomialVariable, DividedPowerAlgebra.dp_mul, nsmul_eq_mul]
  have hchoose : (Nat.choose (1 + 1) 1 : B) = 2 := by rfl
  rw [hchoose, sec3s_char_two, zero_mul]

private theorem sec3s_pd_coefficient (n : ℕ) :
    (dividedPowerPolynomialMonomialBasis K Unit).repr
      (dividedPowerPolynomialVariableMonomial K () n) (idx 2) =
      if idx n = idx 2 then 1 else 0 := by
  have hmono : dividedPowerPolynomialMonomialBasis K Unit (idx n) =
      dividedPowerPolynomialVariableMonomial K () n := by
    rw [dividedPowerPolynomialMonomialBasis_apply, dividedPowerPolynomialMonomial,
      Finsupp.prod_single_index (by exact DividedPowerAlgebra.dp_zero)]
    rfl
  rw [← hmono, Module.Basis.repr_self, Finsupp.single_apply]

private def sec3s_pd_eval : DA →ₐ[ℤ] B :=
  DualNumber.lift ⟨(Polynomial.aeval (1 : B), u), sec3s_variable_sq,
    fun _ ↦ Commute.all _ _⟩

private theorem sec3s_pd_eval_coeff (a : DA) :
    (dividedPowerPolynomialMonomialBasis K Unit).repr (sec3s_pd_eval a) (idx 2) = 0 := by
  let e : S →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) 1
  have hf (p : S) : Polynomial.aeval (1 : B) p = algebraMap K B (e p) := by
    exact DFunLike.congr_fun (f := Polynomial.aeval (1 : B))
      (g := ((algebraMap K B).comp e).toIntAlgHom)
      (Polynomial.algHom_ext (by
        rw [Polynomial.aeval_X]
        show (1 : B) = algebraMap K B (Polynomial.eval₂RingHom (Int.castRingHom K) 1 Polynomial.X)
        have he : Polynomial.eval₂RingHom (Int.castRingHom K) 1 Polynomial.X = 1 :=
          Polynomial.eval₂_X _ _
        rw [he, map_one])) p
  have heval : sec3s_pd_eval a =
      Polynomial.aeval (1 : B) a.fst + Polynomial.aeval (1 : B) a.snd * u :=
    DualNumber.lift_apply_apply _ a
  rw [heval, hf, hf, ← Algebra.smul_def,
    Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply]
  have h1 := sec3s_pd_coefficient 0
  rw [dividedPowerPolynomialVariableMonomial, DividedPowerAlgebra.dp_zero] at h1
  rw [h1, show u = dividedPowerPolynomialVariableMonomial K () 1 from rfl,
    sec3s_pd_coefficient 1]
  have hne (n : ℕ) (hn : n ≠ 2) : idx n ≠ idx 2 := fun he ↦
    hn (by simpa only [Finsupp.single_eq_same] using congrArg (fun a : Unit →₀ ℕ ↦ a ()) he)
  simp only [ite_eq_right (hne 0 (by decide)), ite_eq_right (hne 1 (by decide)), smul_zero, add_zero]

private theorem sec3s_classical_map (U : Presentation DA S)
    (hker : RingHom.ker U.ε.toRingHom = Ideal.span {epsS}) :
    ∃ w : DividedPowers.DPMorphism U.classicalEnvelope.object.dividedPowers (PD).dividedPowers,
      ∀ x : DA, w.toRingHom (U.classicalEnvelope.algebraMap.toRingHom
        (Ideal.Quotient.mk (hIdeal DA) x)) = sec3s_pd_eval x := by
  let E := U.classicalEnvelope
  let C := PD
  let J := (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal DA))
  have hev : sec3s_pd_eval epsS = u := DualNumber.lift_apply_eps _
  have hh : hIdeal DA ≤ RingHom.ker sec3s_pd_eval.toRingHom := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    show sec3s_pd_eval (inl h) = 0
    rw [sec3s_pd_eval, DualNumber.lift_apply_inl, h, map_sub, map_one, Polynomial.aeval_X,
      sub_self]
  let f := Ideal.Quotient.lift (hIdeal DA) sec3s_pd_eval.toRingHom
    (fun _ hx ↦ RingHom.mem_ker.mp (hh hx))
  have hfm (x : DA) : f (Ideal.Quotient.mk (hIdeal DA) x) = sec3s_pd_eval x :=
    Ideal.Quotient.lift_mk _ _ _
  have hf : J.map f ≤ C.ideal := by
    have hJ : J.map f = Ideal.span {u} := by
      dsimp only [J]
      rw [hker, Ideal.map_map, Ideal.map_span, Set.image_singleton, RingHom.comp_apply, hfm, hev]
    intro z hz
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (variable_mem_polynomialIdeal (botDPRing K) ()))) (hJ ▸ hz)
  let t : IdealPair.Hom J C.ideal := IdealPair.Hom.ofRingHom f hf
  let a : DividedPowers.DPMorphism (botDPRing (DA ⧸ hIdeal DA)).dividedPowers C.dividedPowers :=
    DividedPowers.DPMorphism.mk' (f := f) (by
      apply DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
      · exact fun x hx ↦ (Set.notMem_empty x hx).elim
      · intro n x hx
        exact (Set.notMem_empty x hx).elim)
  obtain ⟨w, ht⟩ := (E.homEquiv C a).surjective ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  have hw := E.homEquiv_apply C a w
  rw [ht] at hw
  have hwcomp : w.val.toRingHom.comp E.algebraMap.toRingHom = f :=
    congrArg IdealPair.Hom.toRingHom hw.symm
  exact ⟨w.val, fun x ↦
    (RingHom.congr_fun hwcomp (Ideal.Quotient.mk (hIdeal DA) x)).trans (hfm x)⟩

private theorem sec3s_classical (U : Presentation DA S) (hker : RingHom.ker U.ε.toRingHom =
    Ideal.span {epsS}) :
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal DA))
    F.of (E.object.dividedPowers.dpow 2 (red epsS)) ∉ Set.range (F.of.comp red) := by
  dsimp only
  let E := U.classicalEnvelope
  let F := pdSystem E.object.dividedPowers
  let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal DA))
  obtain ⟨w, hw⟩ := sec3s_classical_map U hker
  have hred (x : DA) : w.toRingHom (red x) = sec3s_pd_eval x := hw x
  have hev : sec3s_pd_eval epsS = u := DualNumber.lift_apply_eps _
  have hv0 : epsS ∈ RingHom.ker U.ε.toRingHom := by
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton epsS)
  have hv : red epsS ∈ E.object.ideal :=
    E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hv0))
  have hw2 : w.toRingHom (E.object.dividedPowers.dpow 2 (red epsS)) =
      dividedPowerPolynomialVariableMonomial K () 2 := by
    rw [w.isDPMorphism.map_dpow hv, hred, hev]
    exact dividedPowerPolynomialDividedPowers_dpow_variable (botDPRing K) Unit () 2
  -- The second factorial ideal maps to zero over the field of two elements.
  have hlevel : F.level 2 ≤ RingHom.ker w.toRingHom := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [RingHom.mem_ker, smul_eq_mul, map_mul, map_natCast]
    exact mul_eq_zero_of_left (show (2 : B) = 0 from sec3s_char_two) _
  let p := Ideal.Quotient.lift (F.level 2) w.toRingHom
    (fun _ hx ↦ RingHom.mem_ker.mp (hlevel hx))
  rintro ⟨x, hx⟩
  have hx2 := congrArg (fun z : F.limit ↦ p (z.val 2)) hx
  have hxy : sec3s_pd_eval x = dividedPowerPolynomialVariableMonomial K () 2 :=
    (hred x).symm.trans (hx2.trans hw2)
  have heq := congrArg (fun z : B ↦ (dividedPowerPolynomialMonomialBasis K Unit).repr z (idx 2)) hxy
  rw [sec3s_pd_eval_coeff, sec3s_pd_coefficient, ite_eq_left rfl] at heq
  exact zero_ne_one heq

end

/-- Paper: Complete Example A.3.3.26, p. 484. For the square-zero rank-one equation its higher
corrected powers vanish. The second ordinary divided power survives factorial completion
and is independent of the image of the ambient dual numbers. -/
theorem nonregular_equation :
    let A := DualNumber S
    let v : A := DualNumber.eps
    let loc := algebraMap A (Localization (scalarDenoms A))
    ∃ U : Presentation A S, List.ofFn U.equation = [v] ∧ (∀ a, U.ε a = a.fst) ∧
      U.lambda.IsLine v ∧ ¬ U.RegularEquations ∧ (∀ n, U.power (n+2) (loc v) = 0) ∧
      (∀ n, U.tail (n+2) = ⊥) ∧
      let E := U.classicalEnvelope
      let F := pdSystem E.object.dividedPowers
      let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
      F.of (E.object.dividedPowers.dpow 2 (red v)) ∉ Set.range (F.of.comp red) := by
  dsimp only
  obtain ⟨U, hU, heq, hε, hline⟩ := sec3s_dual_presentation
  have hker : RingHom.ker U.ε.toRingHom = Ideal.span {epsS} := by
    rw [hε, sec3s_augmentation_kernel]
  have hlist : List.ofFn U.equation = [epsS] := by
    rw [show U.equation = (fun _ ↦ epsS) from funext heq, List.ofFn_const, hU, List.replicate_one]
  have hpow (n : ℕ) : U.power (n+2) (algebraMap DA (Localization (scalarDenoms DA)) epsS) = 0 := by
    have h := U.power_sub_lines 0 epsS U.lambda.isLine_zero hline (n + 2)
    simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_range, ← map_pow,
      pow_eq_zero_of_le (by omega : 2 ≤ n+2) (DualNumber.eps_pow_two (R := S)), map_zero] at h
    exact ((factorial_unit DA _).mul_right_inj).mp (h.trans (mul_zero _).symm)
  refine ⟨U, hlist, fun a ↦ by rw [hε]; rfl, hline, ?_, hpow, ?_, sec3s_classical U hker⟩
  · rw [Presentation.RegularEquations, hlist, RingTheory.Sequence.isRegular_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    rintro ⟨hreg, _⟩
    have hzero : epsS = 0 := hreg (by simp only [smul_eq_mul, DualNumber.eps_mul_eps, mul_zero])
    exact one_ne_zero (by simpa only [DualNumber.snd_eps, snd_zero] using congrArg snd hzero)
  · intro n
    rw [Presentation.tail, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    apply (Submodule.mem_bot DA).mpr
    apply Subtype.ext
    show U.mixed ν = 0
    rw [Presentation.mixed]
    have hone (r : ℕ) (hr : r = 1) (μ : Fin r → ℕ) :
        n + 2 ≤ ∑ i, μ i → ∃ i, n + 2 ≤ μ i := by
      subst r
      rw [Fin.sum_univ_one]
      exact fun hμ ↦ ⟨0, hμ⟩
    obtain ⟨i, hi⟩ := hone _ hU ν hν
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [heq, ← Nat.sub_add_cancel (show 2 ≤ ν i by omega)]
    exact hpow (ν i - 2)

end nonregularEquation

/-- Paper: Complete Lemma A.3.4.8, p. 489. A graph admitting arbitrary polynomial lifts, with
exactly the target list followed by the fresh graph equations, computes the affine
pullback by the roof through its quasi-isomorphic target inclusion. -/
theorem FramedPresentation.graph_roof {X Y : AffineChart} (T : FramedPresentation X.chart)
    (U : FramedPresentation Y.chart) (φ : X.ring →ₐ[S] Y.ring) (a : Fin T.vars → P[U.vars])
    (_ha : ∀ j, U.data.ε (a j) = φ (T.data.ε (MvPolynomial.X j))) :
    let newVar := fun j : Fin T.vars ↦ Fin.natAdd U.vars j
    ∃ (V : FramedPresentation Y.chart)
      (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ)
      (u : ParameterLift U.toPolynomialPresentation V.toPolynomialPresentation (AlgHom.id S Y.ring))
      (w : U.complex ⟶ V.complex),
      (∀ j, (l.vars j).val = (newVar j).val) ∧ (∀ j, (u.vars j).val = j.val) ∧
      List.ofFn V.data.equation =
        (List.ofFn U.data.equation).map (MvPolynomial.rename u.vars) ++
        List.ofFn (fun j ↦ MvPolynomial.X (l.vars j) - MvPolynomial.rename u.vars (a j)) ∧
      U.toPolynomialPresentation.IsInclusion V.toPolynomialPresentation u.vars w ∧ QuasiIso w ∧
      AffineChart.map (X := X) (Y := Y) φ ≫ overHat.map (U.j ≫ w) = overHat.map (T.ell ≫ l.map ≫ V.k) :=
  by sorry

section faceFilteredHelper

/-- The poset of nonempty finite subsets of an inhabited type is filtered. -/
private theorem faceFiltered (ι : Type) [Nonempty ι] :
    IsFiltered {E : Finset ι // E.Nonempty} := by
  have : Nonempty {E : Finset ι // E.Nonempty} :=
    ⟨⟨{Classical.arbitrary ι}, Finset.singleton_nonempty _⟩⟩
  have : IsDirectedOrder {E : Finset ι // E.Nonempty} :=
    ⟨fun a b ↦ ⟨⟨a.1 ∪ b.1, a.2.mono Finset.subset_union_left⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  infer_instance

end faceFilteredHelper

/-- Paper: Complete Proposition A.3.4.3, p. 486. The structure arrows from singleton faces into
the filtered colimit of the actual finite face diagram are quasi-isomorphisms.
This applies to a family of any small cardinality. -/
theorem face_colimit {ι : Type} [Nonempty ι] (D : {E : Finset ι // E.Nonempty} ⥤
    CochainComplex (ModuleCat.{0} Sh) ℕ)
    (_h : ∀ (E G) (i : E ⟶ G), QuasiIso (D.map i)) (a : ι) :
    QuasiIso (colimit.ι D ⟨{a},Finset.singleton_nonempty a⟩) := by
  have := faceFiltered ι
  have : IsCardinalFiltered {E : Finset ι // E.Nonempty} Cardinal.aleph0 :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  rw [quasiIso_iff]
  intro n
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape {E : Finset ι // E.Nonempty} H :=
    Functor.IsCardinalAccessible.preservesColimitOfShape (F := H) Cardinal.aleph0 _
  have hc : IsColimit (H.mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves H (colimit.isColimit D)
  have hev : (D ⋙ H).IsEventuallyConstantFrom ⟨{a},Finset.singleton_nonempty a⟩ := by
    intro j φ
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 (_h _ _ φ) n)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact hev.isIso_ι_of_isColimit hc

/-- Paper: Complete Proposition A.3.4.3, p. 486. For any two faces and their union the maps from
the singletons into the colimit coincide with the two routes through the union. -/
theorem face_colimit_transport {ι : Type} (D : {E : Finset ι // E.Nonempty} ⥤
    CochainComplex (ModuleCat.{0} Sh) ℕ) (a b : {E : Finset ι // E.Nonempty}) (u : a ⟶ b) :
    D.map u ≫ colimit.ι D b = colimit.ι D a :=
  colimit.w D u

end Masullo.ADI
