module

public import Masullo.PartIII.Chapter2.OrbitDescent.NormSubgroups
public import Masullo.PartIII.Chapter2.OrbitDescent.GlobalTwists
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Masullo.PartIII.Chapter2.OrbitDescent.Uniformizer_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §9.3, pp. 33–34 (TeX lines 3222–3295). The polynomial of the unit orbit
(Definition 9.6, (9.3.1)) and a uniformizer of the local orbit field (Lemma 9.7,
(9.3.2)–(9.3.3)). The local orbit field M = T_m^{E_{𝔭^m}} itself (`localOrbitField`) is defined
in Sec9a, next to Lemma 9.3. This file imports Sec9a (§9.1) and Sec9b (§9.2), so it is the whole
of §9.

Encoding.
* "Uniformizer of a finite extension M ⊆ Ω of L = H_w" is read on the integral closure of 𝒪_L
  in Ω through `IsLocalIntegral` and `IsLocalNonunit` of Sec8a (`IsLocalUniformizerIn`).
* E_{𝔭^m} ⊆ (A/𝔭^m)^× is indexed by its elements, each represented by a chosen global unit
  (`unitResidueImage.lift`); the value [e](t_m) does not depend on the representative.
* An integral local parameter is f ∈ 𝒪_L⟦X⟧ with f(0) = 0 and f'(0) ∈ 𝒪_L^×; its value at a
  point P is P(f) (`parameterValue`), and [e](t_m) is P(f([e](X))) (`scalarParameterValue`).
* The primary division polynomials P_j of Appendix A, (A.1.1), used in the proof of Lemma 9.7,
  are `primaryDivisionPoly`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

/-! ### §9.3 A generator of the local orbit field -/

section Sec9IntegralHelpers

open Polynomial

variable {H : Type*} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))
variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω]

/-- An element of L is integral over 𝒪_L in Ω exactly when it lies in 𝒪_L. -/
private theorem sec9_isLocalIntegral_algebraMap_iff (x : w.adicCompletion H) :
    IsLocalIntegral w (algebraMap (w.adicCompletion H) Ω x) ↔ Valued.v x ≤ 1 := by
  constructor
  · rintro ⟨P, hP, hroot⟩
    rw [← Polynomial.hom_eval₂, map_eq_zero] at hroot
    have hint : IsIntegral (w.adicCompletionIntegers H) x := ⟨P, hP, hroot⟩
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact y.property
  · intro hx
    refine ⟨X - C (⟨x, hx⟩ : w.adicCompletionIntegers H), monic_X_sub_C _, ?_⟩
    rw [eval₂_sub, eval₂_X, eval₂_C]
    exact sub_self _

/-- The image of a non-unit of 𝒪_L has no integral inverse. -/
private theorem sec9_no_integral_inverse {z : w.adicCompletionIntegers H} (hz : ¬ IsUnit z)
    (t : Ω) (ht : t * algebraMap (w.adicCompletion H) Ω (z : w.adicCompletion H) = 1) :
    ¬ IsLocalIntegral w t := by
  intro hti
  have hz0 : (z : w.adicCompletion H) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at ht
    exact zero_ne_one ht
  have ht' : t = algebraMap (w.adicCompletion H) Ω (z : w.adicCompletion H)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left ht
  rw [ht', sec9_isLocalIntegral_algebraMap_iff] at hti
  exact hz (IsUnit.of_mul_eq_one (⟨(z : w.adicCompletion H)⁻¹, hti⟩ : w.adicCompletionIntegers H)
    (Subtype.ext (mul_inv_cancel₀ hz0)))

end Sec9IntegralHelpers

section Uniformizer

variable {H : Type uH} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))
variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω]

/-- Paper: Complete Lemma III.2.7.3.2, p. 279. b is a uniformizer of the finite extension K ⊆ Ω of L = H_w:
b is a nonzero element of K in the maximal ideal of the integral closure of 𝒪_L, and every
element of K in that maximal ideal is b times an element integral over 𝒪_L. -/
@[expose] def IsLocalUniformizerIn (K : IntermediateField (w.adicCompletion H) Ω) (b : Ω) : Prop :=
  b ∈ K ∧ b ≠ 0 ∧ IsLocalNonunit w b ∧ ∀ y ∈ K, IsLocalNonunit w y → IsLocalIntegral w (y * b⁻¹)

/-- Paper: Complete Lemma III.2.7.3.2, p. 279. Non-vacuity and non-triviality of `IsLocalUniformizerIn`: a
uniformizer of L is a uniformizer of K = L, and 1 is not. -/
theorem isLocalUniformizerIn_bot_witness [IsAlgClosure (w.adicCompletion H) Ω] :
    ∃ π : w.adicCompletion H, IsLocalUniformizerIn w ⊥ (algebraMap _ Ω π) ∧
      ¬ IsLocalUniformizerIn w (⊥ : IntermediateField (w.adicCompletion H) Ω) 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers H)
  have hne : (ϖ : w.adicCompletion H) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hint (z : w.adicCompletionIntegers H) :
      IsLocalIntegral w (algebraMap (w.adicCompletion H) Ω (z : w.adicCompletion H)) :=
    (sec9_isLocalIntegral_algebraMap_iff w _).mpr z.property
  refine ⟨(ϖ : w.adicCompletion H), ⟨IntermediateField.algebraMap_mem _ _,
    (map_ne_zero _).mpr hne, ⟨hint ϖ, sec9_no_integral_inverse w hϖ.not_isUnit⟩, ?_⟩,
    fun h ↦ ?_⟩
  · rintro y hy ⟨hyi, hyn⟩
    obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp hy
    rw [sec9_isLocalIntegral_algebraMap_iff] at hyi
    have hx' : ¬ IsUnit (⟨x, hyi⟩ : w.adicCompletionIntegers H) := by
      rintro ⟨u, hu⟩
      refine hyn (algebraMap (w.adicCompletion H) Ω
        (((u⁻¹ : (w.adicCompletionIntegers H)ˣ) : w.adicCompletionIntegers H) :
          w.adicCompletion H)) ?_ (hint _)
      have h1 : ((u⁻¹ : (w.adicCompletionIntegers H)ˣ) : w.adicCompletionIntegers H) *
          (⟨x, hyi⟩ : w.adicCompletionIntegers H) = 1 := by
        rw [← hu]
        exact u.inv_mul
      rw [← map_mul]
      exact (congrArg (algebraMap (w.adicCompletion H) Ω) (congrArg Subtype.val h1)).trans
        (map_one _)
    have hmem : (⟨x, hyi⟩ : w.adicCompletionIntegers H) ∈
        IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hx'
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hxz : x = (ϖ : w.adicCompletion H) * (z : w.adicCompletion H) :=
      congrArg Subtype.val hz
    rw [← map_inv₀, ← map_mul, hxz, mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    exact hint z
  · have h1 := hint 1
    rw [OneMemClass.coe_one, map_one] at h1
    exact h.2.2.1.2 1 (one_mul 1) h1

end Uniformizer

section PrimaryPolynomial

variable {R : Type*} [CommRing R]

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279, with Appendix A, Definition A.1, (ADIII A.1.1). The
primary division polynomials in the relative Lubin–Tate parameter f(T) = πT + T^q:
P_0 = T and P_{j+1} = τ^j(π) P_j + P_j^q. -/
@[expose] def primaryDivisionPoly (π : R) (τ : R ≃+* R) (q : ℕ) : ℕ → Polynomial R
  | 0 => Polynomial.X
  | j + 1 => Polynomial.C ((τ ^ j) π) * primaryDivisionPoly π τ q j +
      primaryDivisionPoly π τ q j ^ q

/-- Paper: ADIII (A.1.1). P_0 = T. -/
theorem primaryDivisionPoly_zero (π : R) (τ : R ≃+* R) (q : ℕ) :
    primaryDivisionPoly π τ q 0 = Polynomial.X :=
  rfl

/-- Paper: ADIII (A.1.1). P_{j+1} = τ^j(π) P_j + P_j^q. -/
theorem primaryDivisionPoly_succ (π : R) (τ : R ≃+* R) (q j : ℕ) :
    primaryDivisionPoly π τ q (j + 1) =
      Polynomial.C ((τ ^ j) π) * primaryDivisionPoly π τ q j + primaryDivisionPoly π τ q j ^ q :=
  rfl

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. The quotient P_m/P_{m-1} =
σ_v^{m-1}(π_v) + P_{m-1}(T)^{q_v-1}, here with index n = m - 1. -/
@[expose] def primitiveDivisionPoly (π : R) (τ : R ≃+* R) (q n : ℕ) : Polynomial R :=
  Polynomial.C ((τ ^ n) π) + primaryDivisionPoly π τ q n ^ (q - 1)

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. P_m = P_{m-1} · (σ_v^{m-1}(π_v) + P_{m-1}^{q-1})
for q ≥ 1, i.e. (9.3.2) as an identity of polynomials. -/
theorem primaryDivisionPoly_succ_eq_mul (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    primaryDivisionPoly π τ q (n + 1) =
      primaryDivisionPoly π τ q n * primitiveDivisionPoly π τ q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [primaryDivisionPoly_succ, primitiveDivisionPoly, Nat.add_sub_cancel_left, pow_add, pow_one,
    mul_add, mul_comm]

end PrimaryPolynomial

section Sec9ProdHelpers

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- A product of monic linear factors is monic of degree the number of factors. -/
private theorem sec9_prod_monic [Nontrivial K] (a : ι → K) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).Monic ∧
      (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree = Nat.card ι := by
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]

/-- The constant coefficient of a product of linear factors. -/
private theorem sec9_prod_coeff_zero (a : ι → K) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).coeff 0 = (-1) ^ Nat.card ι * ∏ i, a i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  rw [Finset.prod_neg, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The coefficients of a product of linear factors with roots in a subring lie in it. -/
private theorem sec9_prod_coeff_mem (S : Subring K) (a : ι → K) (ha : ∀ i, a i ∈ S) (n : ℕ) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).coeff n ∈ S := by
  have h : ∏ i, (Polynomial.X - Polynomial.C (a i)) =
      (∏ i, (Polynomial.X - Polynomial.C (⟨a i, ha i⟩ : S))).map S.subtype := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Subring.subtype_apply]
  rw [h, Polynomial.coeff_map]
  exact Subtype.property _

end Sec9ProdHelpers

section Sec9PrimaryHelpers

variable {R : Type*} [CommRing R]

/-- P_n is monic of degree q^n for q ≥ 2. -/
private theorem sec9_primary_monic [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) :
    (primaryDivisionPoly π τ q n).Monic ∧ (primaryDivisionPoly π τ q n).natDegree = q ^ n := by
  induction n with
  | zero =>
    exact ⟨Polynomial.monic_X, by rw [primaryDivisionPoly_zero, Polynomial.natDegree_X, pow_zero]⟩
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have hpow : (primaryDivisionPoly π τ q n ^ q).Monic := hm.pow q
    have hpd : (primaryDivisionPoly π τ q n ^ q).natDegree = q ^ (n + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ']
    have hlt : (Polynomial.C ((τ ^ n) π) * primaryDivisionPoly π τ q n).degree <
        (primaryDivisionPoly π τ q n ^ q).degree := by
      apply Polynomial.degree_lt_degree
      rw [hpd]
      calc (Polynomial.C ((τ ^ n) π) * primaryDivisionPoly π τ q n).natDegree
          ≤ (primaryDivisionPoly π τ q n).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = q ^ n := hd
        _ < q ^ (n + 1) := Nat.pow_lt_pow_right hq (Nat.lt_succ_self n)
    rw [primaryDivisionPoly_succ]
    exact ⟨hpow.add_of_right hlt,
      by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hpd]⟩

/-- The quotient (9.3.2) is monic of degree q^n (q − 1) for q ≥ 2. -/
private theorem sec9_primitive_monic [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) :
    (primitiveDivisionPoly π τ q n).Monic ∧
      (primitiveDivisionPoly π τ q n).natDegree = q ^ n * (q - 1) := by
  obtain ⟨hm, hd⟩ := sec9_primary_monic π τ hq n
  have hpow : (primaryDivisionPoly π τ q n ^ (q - 1)).Monic := hm.pow _
  have hpd : (primaryDivisionPoly π τ q n ^ (q - 1)).natDegree = q ^ n * (q - 1) := by
    rw [hm.natDegree_pow, hd, mul_comm]
  have hlt : (Polynomial.C ((τ ^ n) π)).degree <
      (primaryDivisionPoly π τ q n ^ (q - 1)).degree := by
    apply Polynomial.degree_lt_degree
    rw [hpd, Polynomial.natDegree_C]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  rw [primitiveDivisionPoly]
  exact ⟨hpow.add_of_right hlt,
    by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hpd]⟩

/-- P_n(0) = 0 for q ≥ 1. -/
private theorem sec9_primary_eval_zero (π : R) (τ : R ≃+* R) {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (primaryDivisionPoly π τ q n).eval 0 = 0 := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, Polynomial.eval_X]
  | succ n ih =>
    rw [primaryDivisionPoly_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      ih, mul_zero, zero_pow hq, add_zero]

/-- P_n ≡ T^{q^n} modulo an ideal containing all conjugates τ^j(π). -/
private theorem sec9_primary_map_mk (π : R) (τ : R ≃+* R) (q : ℕ) (I : Ideal R)
    (hπ : ∀ j, (τ ^ j) π ∈ I) (n : ℕ) :
    (primaryDivisionPoly π τ q n).map (Ideal.Quotient.mk I) = Polynomial.X ^ (q ^ n) := by
  induction n with
  | zero => rw [primaryDivisionPoly_zero, Polynomial.map_X, pow_zero, pow_one]
  | succ n ih =>
    rw [primaryDivisionPoly_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, ih, Ideal.Quotient.eq_zero_iff_mem.mpr (hπ n), map_zero, zero_mul,
      zero_add, ← pow_mul, ← pow_succ]

/-- The quotient (9.3.2) is Eisenstein at an ideal containing the conjugates of π whose square
does not contain τ^n(π). -/
private theorem sec9_primitive_isEisensteinAt [Nontrivial R] (π : R) (τ : R ≃+* R) {q : ℕ}
    (hq : 2 ≤ q) (I : Ideal R) (hI : I ≠ ⊤) (hπ : ∀ j, (τ ^ j) π ∈ I) (n : ℕ)
    (hn : (τ ^ n) π ∉ I ^ 2) : (primitiveDivisionPoly π τ q n).IsEisensteinAt I := by
  obtain ⟨hm, hd⟩ := sec9_primitive_monic π τ hq n
  refine hm.isEisensteinAt_of_mem_of_notMem hI (fun {k} hk ↦ ?_) ?_
  · rw [hd] at hk
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, primitiveDivisionPoly,
      Polynomial.map_add, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (hπ n), map_zero,
      zero_add, Polynomial.map_pow, sec9_primary_map_mk π τ q I hπ n, ← pow_mul,
      Polynomial.coeff_X_pow]
    simp only [hk.ne, ↓reduceIte]
  · rw [Polynomial.coeff_zero_eq_eval_zero, primitiveDivisionPoly, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_pow, sec9_primary_eval_zero π τ (by omega) n,
      zero_pow (by omega), add_zero]
    exact hn

/-- An irreducible element of a discrete valuation ring is not in the square of the maximal
ideal. -/
private theorem sec9_irreducible_notMem_sq [IsDomain R] [IsDiscreteValuationRing R] {x : R}
    (hx : Irreducible x) : x ∉ IsLocalRing.maximalIdeal R ^ 2 := by
  rw [hx.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨y, hy⟩
  apply hx.not_isUnit
  have h1 : x * 1 = x * (x * y) := by rw [mul_one, ← mul_assoc, ← sq]; exact hy
  exact IsUnit.of_mul_eq_one y (mul_left_cancel₀ hx.ne_zero h1).symm

end Sec9PrimaryHelpers

section Sec9NormHelpers

variable {F : Type*} [Field F] [NumberField F]

/-- The norm of a prime is at least two. -/
private theorem sec9_two_le_absNorm (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ v.asIdeal.absNorm :=
  lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
    (fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))

end Sec9NormHelpers

section Sec9AdjoinHelpers

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Adjoining b or ± b gives the same field. -/
private theorem sec9_adjoin_sign_mul (n : ℕ) (b : E) :
    IntermediateField.adjoin K {b} = IntermediateField.adjoin K {(-1) ^ n * b} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hb : (-1) ^ n * ((-1) ^ n * b) = b := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hmem : (-1) ^ n * ((-1) ^ n * b) ∈ IntermediateField.adjoin K {(-1) ^ n * b} :=
      mul_mem (pow_mem (neg_mem (one_mem _)) n) (IntermediateField.mem_adjoin_simple_self K _)
    rwa [hb] at hmem
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) n)
      (IntermediateField.mem_adjoin_simple_self K _)

end Sec9AdjoinHelpers

section Sec9PointHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

/-- Every value of a geometric point on the division algebra is integral over 𝒪_L: the
division algebra is finite over 𝒪_L (Lemma 3.2). -/
private theorem sec9_point_isLocalIntegral
    (P : (w.adicCompletion H ⊗[w.adicCompletionIntegers H]
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m)) →ₐ[w.adicCompletion H] Ω)
    (d : PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) :
    IsLocalIntegral w (P (1 ⊗ₜ d)) := by
  obtain ⟨b⟩ := M.divisionAlgebra_basis s m
  have hfin : Module.Finite (w.adicCompletionIntegers H)
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) := Module.Finite.of_basis b
  obtain ⟨p, hp, hroot⟩ := Algebra.IsIntegral.isIntegral (R := w.adicCompletionIntegers H) d
  refine ⟨p, hp, ?_⟩
  let φ : (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) →+* Ω :=
    P.toRingHom.comp (Algebra.TensorProduct.includeRight (R := w.adicCompletionIntegers H)
      (A := w.adicCompletion H)
      (B := PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m)).toRingHom
  have hφ : φ.comp (algebraMap (w.adicCompletionIntegers H)
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m)) =
      (algebraMap (w.adicCompletion H) Ω).comp (w.adicCompletionIntegers H).subtype := by
    ext r
    show P (Algebra.TensorProduct.includeRight (algebraMap (w.adicCompletionIntegers H)
      (PowerSeries (w.adicCompletionIntegers H) ⧸ M.divisionIdeal s m) r)) =
      algebraMap (w.adicCompletion H) Ω (r : w.adicCompletion H)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (w.adicCompletionIntegers H)
      (w.adicCompletion H), AlgHom.commutes]
    rfl
  have h := congrArg φ hroot
  rw [Polynomial.hom_eval₂, map_zero, hφ] at h
  exact h

end Sec9PointHelpers

section OrbitPolynomial

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Ipm" => primeIdeal v ^ (m : ℕ)

/-- Paper: Complete Definition III.2.7.3.1, p. 279. A primitive division point: a geometric point P of
G_w[𝔭^m] of exact level 𝔭^m, i.e. [a]P is the origin (its coordinate P([a](X)) vanishes) only
for a ∈ 𝔭^m. -/
@[expose] def IsPrimitiveDivisionPoint (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Prop :=
  ∀ a : 𝓞 F, P (1 ⊗ₜ Ideal.Quotient.mk _ (M.completedScalar w a)) = 0 → a ∈ v.asIdeal ^ (m : ℕ)

/-- Paper: Complete Definition III.2.7.3.1, p. 279. Non-vacuity of `IsPrimitiveDivisionPoint`: primitive points
exist (a generator of the free rank-one A/𝔭^m-module of points), and the coordinate of a
primitive point is nonzero (it is not the origin). -/
theorem exists_isPrimitiveDivisionPoint [IsAlgClosure Lw Ω] :
    (∃ P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, IsPrimitiveDivisionPoint M s m Ω P) ∧
      ∀ P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, IsPrimitiveDivisionPoint M s m Ω P →
        divisionPointCoord M s m Ω P ≠ 0 := by
  constructor
  · obtain ⟨P₀, -, hfree⟩ := divisionPoints_freeRankOne M s m Ω
    refine ⟨P₀, fun a ha ↦ ?_⟩
    obtain ⟨Q, hQ, -⟩ := existsUnique_isScalarDivisionPoint M s m Ω a P₀
    have hQ0 : divisionPointCoord M s m Ω Q = 0 :=
      ((isScalarDivisionPoint_iff M s m Ω a P₀ Q).mp hQ).trans ha
    have h := (hfree a 0 Q hQ).mp ((isScalarDivisionPoint_zero M s m Ω P₀ Q).mpr hQ0)
    rwa [sub_zero] at h
  · intro P hP h0
    have h1 : (1 : 𝓞 F) ∈ v.asIdeal ^ (m : ℕ) := by
      apply hP 1
      rw [IntegralModel.completedScalar, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
        PowerSeries.map_X]
      exact h0
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (Ideal.pow_le_self m.ne_zero h1))

/-- Paper: Complete Definition III.2.7.3.1, p. 279. The value t = P(f) at a point P of an integral local
parameter f ∈ 𝒪_L⟦X⟧ (f(0) = 0, f'(0) ∈ 𝒪_L^×). -/
@[expose] def parameterValue (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  P (1 ⊗ₜ Ideal.Quotient.mk _ f)

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The parameter [a](t) = f([a]P) given by the formal
scalar action: P evaluated at f([a](X)). -/
@[expose] def scalarParameterValue (f : PowerSeries Rw) (a : 𝓞 F)
    (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  P (1 ⊗ₜ Ideal.Quotient.mk _ (f.subst (M.completedScalar w a)))

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The polynomial of the unit orbit
W_{t_m}(Z) = ∏_{e ∈ E_{𝔭^m}} (Z − [e](t_m)), the product over E_{𝔭^m} ⊆ (A/𝔭^m)^× with each e
represented by a global unit. -/
@[expose] def orbitPolynomial (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    Polynomial Ω :=
  haveI : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  letI : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  ∏ ε : unitResidueImage (primeIdeal v ^ (m : ℕ)), (Polynomial.X - Polynomial.C
    (scalarParameterValue M s m Ω f ((unitResidueImage.lift _ ε : (𝓞 F)ˣ) : 𝓞 F) P))

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The orbit product b_m = ∏_{e ∈ E_{𝔭^m}} [e](t_m). -/
@[expose] def orbitProduct (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  haveI : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  letI : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  ∏ ε : unitResidueImage (primeIdeal v ^ (m : ℕ)),
    scalarParameterValue M s m Ω f ((unitResidueImage.lift _ ε : (𝓞 F)ˣ) : 𝓞 F) P

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. W_{t_m} is monic of degree |E_{𝔭^m}|. -/
theorem orbitPolynomial_monic (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    (orbitPolynomial M s m Ω f P).Monic ∧
      (orbitPolynomial M s m Ω f P).natDegree = Nat.card (unitResidueImage (primeIdeal v ^ (m : ℕ))) := by
  have : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  let : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  exact sec9_prod_monic _

/-- Paper: Complete Definition III.2.7.3.1 and Lemma III.2.7.3.2, p. 279. The constant coefficient is
W_{t_m}(0) = (−1)^{|E_{𝔭^m}|} b_m. -/
theorem orbitPolynomial_coeff_zero (f : PowerSeries Rw) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    (orbitPolynomial M s m Ω f P).coeff 0 =
      (-1) ^ Nat.card (unitResidueImage (primeIdeal v ^ (m : ℕ))) * orbitProduct M s m Ω f P := by
  have : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  let : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  exact sec9_prod_coeff_zero _

variable [IsAlgClosure (w.adicCompletion H) Ω]

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. On a primitive division point the scalar action is free,
and an integral local parameter separates the points: [a](t_m) = [b](t_m) exactly when
a ≡ b mod 𝔭^m. In particular the roots of W_{t_m} are distinct. -/
theorem scalarParameterValue_eq_iff (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) (a b : 𝓞 F) :
    scalarParameterValue M s m Ω f a P = scalarParameterValue M s m Ω f b P ↔
      a - b ∈ v.asIdeal ^ (m : ℕ) := by
  sorry

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. The coefficients of W_{t_m} are integral over 𝒪_{H_w}. -/
theorem orbitPolynomial_coeff_isLocalIntegral (f : PowerSeries Rw)
    (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (n : ℕ) :
    IsLocalIntegral w ((orbitPolynomial M s m Ω f P).coeff n) := by
  have : Finite (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero (primeIdeal v ^ (m : ℕ)).2)
  let : Fintype (unitResidueImage (primeIdeal v ^ (m : ℕ))) := Fintype.ofFinite _
  exact sec9_prod_coeff_mem (integralClosure Rw Ω).toSubring _
    (fun ε ↦ sec9_point_isLocalIntegral M s m Ω P _) n

/-- Paper: Complete Lemma III.2.7.3.2, p. 279, first sentence. For a primitive division point and an integral
local parameter, the coefficients of W_{t_m} generate M = T_m^{E_{𝔭^m}} over H_w. -/
theorem adjoin_orbitPolynomial_coeff (f : PowerSeries Rw) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω}
    (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw (Set.range (orbitPolynomial M s m Ω f P).coeff) =
      localOrbitField M s m Ω := by
  sorry

/-- Paper: Complete Lemma III.2.7.3.2, p. 279, second sentence. The single coefficient W_{t_m}(0) already
generates M over H_w. -/
theorem adjoin_orbitPolynomial_coeff_zero (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw {(orbitPolynomial M s m Ω f P).coeff 0} =
      localOrbitField M s m Ω := by
  sorry

/-- Paper: Complete Lemma III.2.7.3.2, p. 279, and (III.2.7.3.3), p. 34. The orbit product b_m is a uniformizer of M
(v_M(b_m) = 1). -/
theorem orbitProduct_isLocalUniformizerIn (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IsLocalUniformizerIn w (localOrbitField M s m Ω) (orbitProduct M s m Ω f P) := by
  sorry

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. M = H_w(b_m): the orbit product generates M over H_w. -/
theorem adjoin_orbitProduct (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw {orbitProduct M s m Ω f P} = localOrbitField M s m Ω := by
  rw [← adjoin_orbitPolynomial_coeff_zero M s m Ω f hf0 hf1 hP, orbitPolynomial_coeff_zero]
  exact sec9_adjoin_sign_mul _ _

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. The value t_m of an integral local parameter at a
primitive division point lies in T_m and is a uniformizer of T_m = H_w(t_m) (the same holds
after an integral change of parameter with unit derivative). -/
theorem parameterValue_isLocalUniformizerIn (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    IntermediateField.adjoin Lw {parameterValue M s m Ω f P} = localDivisionField M s m Ω ∧
      IsLocalUniformizerIn w (localDivisionField M s m Ω) (parameterValue M s m Ω f P) := by
  sorry

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. M/H_w is totally ramified: every element of M integral
over 𝒪_{H_w} is congruent modulo the maximal ideal to an element of 𝒪_{H_w}. -/
theorem localOrbitField_totallyRamified (y : Ω) (hy : y ∈ localOrbitField M s m Ω)
    (hint : IsLocalIntegral w y) :
    ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw)) := by
  obtain ⟨ι, hι⟩ := exists_isCompatibleCompletion s
  let : Algebra (v.adicCompletion F) Lw := ι.toAlgebra
  let : Algebra (v.adicCompletion F) Ω := ((algebraMap Lw Ω).comp ι).toAlgebra
  have : IsScalarTower (v.adicCompletion F) Lw Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact localDivisionField_totallyRamified M s m Ω hι y
    (localOrbitField_le_localDivisionField M s m Ω hy) hint

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.3), p. 279. t_m lies in T_m (viewed over M) and
b_m = ∏_{e ∈ E_{𝔭^m}} [e](t_m) = N_{T_m/M}(t_m). The membership is part of the conclusion (it
also follows from `parameterValue_isLocalUniformizerIn`), so no extra hypothesis is taken. -/
theorem orbitProduct_eq_norm (f : PowerSeries Rw)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    {P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω} (hP : IsPrimitiveDivisionPoint M s m Ω P) :
    ∃ ht : parameterValue M s m Ω f P ∈ IntermediateField.extendScalars
        (localOrbitField_le_localDivisionField M s m Ω),
      ((Algebra.norm (localOrbitField M s m Ω) (⟨_, ht⟩ : IntermediateField.extendScalars
        (localOrbitField_le_localDivisionField M s m Ω)) : localOrbitField M s m Ω) : Ω) =
        orbitProduct M s m Ω f P := by
  sorry

/-- Paper: Complete Lemma III.2.7.3.2, proof, (III.2.7.3.2), p. 279. In the relative Lubin–Tate parameter the
quotient σ_v^{m-1}(π_v) + P_{m-1}^{q_v-1} is monic and Eisenstein at w, for π_v the coherent
principalizer, τ the Frobenius of 𝒪_{H_w} and q_v = #(A/𝔭_v). -/
theorem primitiveDivisionPoly_isEisensteinAt :
    (primitiveDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt v.asIdeal.absNorm
        ((m : ℕ) - 1)).Monic ∧
      (primitiveDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt v.asIdeal.absNorm
        ((m : ℕ) - 1)).IsEisensteinAt (IsLocalRing.maximalIdeal Rw) := by
  have hq := sec9_two_le_absNorm v
  have hd : Irreducible (algebraMap (𝓞 H) Rw (c.pi v)) := primeGenerator_uniformizer c s.liesOver
  have hirr (j : ℕ) : Irreducible ((s.tauInt ^ j) (algebraMap (𝓞 H) Rw (c.pi v))) :=
    hd.map (s.tauInt ^ j).toMulEquiv
  exact ⟨(sec9_primitive_monic _ _ hq _).1,
    sec9_primitive_isEisensteinAt _ _ hq _ (Ideal.IsPrime.ne_top inferInstance)
      (fun j ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hirr j).not_isUnit) _
      (sec9_irreducible_notMem_sq (hirr _))⟩

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279. The roots of the quotient (III.2.7.3.2) have exact level m: at a
root of P_{m-1} the quotient takes the nonzero value σ_v^{m-1}(π_v). -/
theorem primitiveDivisionPoly_eval_of_root (y : Ω)
    (hy : Polynomial.aeval y (primaryDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt
      v.asIdeal.absNorm ((m : ℕ) - 1)) = 0) :
    Polynomial.aeval y (primitiveDivisionPoly (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt
      v.asIdeal.absNorm ((m : ℕ) - 1)) ≠ 0 := by
  have hq := sec9_two_le_absNorm v
  have hd : Irreducible (algebraMap (𝓞 H) Rw (c.pi v)) := primeGenerator_uniformizer c s.liesOver
  have hirr : Irreducible ((s.tauInt ^ ((m : ℕ) - 1)) (algebraMap (𝓞 H) Rw (c.pi v))) :=
    hd.map (s.tauInt ^ ((m : ℕ) - 1)).toMulEquiv
  rw [primitiveDivisionPoly, map_add, Polynomial.aeval_C, map_pow, hy, zero_pow (by omega),
    add_zero, IsScalarTower.algebraMap_apply Rw Lw Ω, Ne, map_eq_zero]
  exact fun h0 ↦ hirr.ne_zero (Subtype.ext h0)

/-- Paper: Complete Lemma III.2.7.3.2, proof, p. 279, with Appendix A, Lemma A.3, p. 45 (the integral parameter
comparison; the polynomials P_n are (A.1.1)). In an integral change of parameter u with unit
derivative to the relative Lubin–Tate parameter T = u(X) of f(T) = π_v T + T^{q_v}, the
division ideal of the integral model at every level 𝔭^n is generated by P_n(u(X)).
Forward proof: Appendix A, Lemma A.3 (not yet digested). -/
theorem exists_primaryParameter :
    ∃ u : PowerSeries Rw, PowerSeries.constantCoeff u = 0 ∧ IsUnit (PowerSeries.coeff 1 u) ∧
      ∀ n : ℕ+, M.divisionIdeal s n = Ideal.span {(primaryDivisionPoly
        (algebraMap (𝓞 H) Rw (c.pi v)) s.tauInt v.asIdeal.absNorm n : PowerSeries Rw).subst u} := by
  sorry

end OrbitPolynomial

/-! ### Joint witnesses for §9.1 and §9.3 over ℚ_5

The joint witness for Lemma 9.3 lives here rather than in Sec9a to keep that file within the
declaration budget; this file imports Sec9a. -/

section LocalWitness

local notation "K" v => HeightOneSpectrum.adicCompletion ℚ v
local notation "W" v => AlgebraicClosure (K v)

/-- Paper: ADIII Definitions 9.1–9.2 and Lemma 9.3, p. 32. Joint non-vacuity of the comparison of
the two local fields over ℚ_5 at m = r_v = 1, a_v = 5: there are a relative Lubin–Tate datum D
with norm η = 5 (e.g. from 5T + T^5) and D' with η = 10 (e.g. from 10T + T^5), both of
valuation r_v, together with compatible towers, an Artin map, a realization ρ at I = (5), S = ∅,
and an embedding j, such that 5 ∈ 5^ℤ V_1 and 10 ∉ 5^ℤ V_1 (10/5 = 2 ∉ V_1 = ±(1 + 5ℤ_5)),
the orbit field of D is the completed unsigned ray field ℚ_5(√−5) and that of D' (which is
ℚ_5(√−10)) is not, the orbit field of the integral model agrees with that of D, and the global
unit −1 acts on the points of D as a scalar moving some division coordinate. -/
theorem agreement_joint :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v)
      (D D' : RelativeLubinTateDatum v v) (a : (K v)ˣ)
      (rec : (K v)ˣ → ((W v) ≃ₐ[K v] (W v)))
      (_ : Algebra ℚ (W v)) (_ : IsScalarTower ℚ (K v) (W v))
      (j : AlgebraicClosure ℚ →ₐ[ℚ] W v)
      (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* SignedResidueClass (primeIdeal v ^ 1) ∅),
      v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)} ∧ c.pi v = 5 ∧
      IsCompatibleCompletion v v s ∧ IsLocalArtinMap v rec ∧
      IsSignedRealization (primeIdeal v ^ 1) ∅ g ρ ∧
      IsPrimePowerGenerator v 5 ∧ (a : K v) = algebraMap ℚ (K v) ((5 : 𝓞 ℚ) : ℚ) ∧
      algebraMap (𝓞 ℚ) (𝓞 ℚ) 5 = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
      D.xi = a ∧ (D'.xi : K v) = 10 ∧
      adicOrd v (D'.xi : K v) = localDegree v ∧ adicOrd v (a : K v) = localDegree v ∧
      D.xi ∈ parameterNormSubgroup v a 1 ∧ D'.xi ∉ parameterNormSubgroup v a 1 ∧
      D.orbitField 1 (W v) = completedRealizationField v j ρ ∧
      D'.orbitField 1 (W v) ≠ completedRealizationField v j ρ ∧
      localOrbitField M s 1 (W v) = D.orbitField 1 (W v) ∧
      ∃ σ : ((W v) ≃ₐ[K v] (W v)), ActsAsScalar (W v) (D.divisionIdeal 1) D.unitScalar σ (-1) ∧
        ∃ z ∈ divisionFieldOf (W v) (D.divisionIdeal 1), σ z ≠ z := by
  sorry

/-- Paper: Complete Definition III.2.7.3.1 and Lemma III.2.7.3.2, p. 279. Joint non-vacuity of the parameter value,
the scalar action, the orbit polynomial and the orbit product on one primitive orbit over ℚ_5
at m = 1 (c.pi v = 5): for the polynomial parameter t with t^4 = −5 (a root of
P_1/P_0 = 5 + T^4) and [−1](t) = −t, the orbit polynomial is W = Z² − t² of degree
|E_{(5)}| = 2 and b = −t² ≠ 0 (with b² = −5). This excludes the degenerate input f = 0, which
gives W = Z^{|E|} and b = 0 even at a primitive point. -/
theorem polynomial_joint :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v),
      v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)} ∧ c.pi v = 5 ∧
      ∃ f : PowerSeries (v.adicCompletionIntegers ℚ), ∃ P,
        f.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 f) ∧
        IsPrimitiveDivisionPoint M s 1 (W v) P ∧
        parameterValue M s 1 (W v) f P ∈ IntermediateField.extendScalars
          (localOrbitField_le_localDivisionField M s 1 (W v)) ∧
        parameterValue M s 1 (W v) f P ≠ 0 ∧
        Polynomial.aeval (parameterValue M s 1 (W v) f P)
          (primitiveDivisionPoly 5 s.tauInt 5 0) = 0 ∧
        scalarParameterValue M s 1 (W v) f (-1) P ≠ parameterValue M s 1 (W v) f P ∧
        (orbitPolynomial M s 1 (W v) f P).natDegree = 2 ∧
        orbitProduct M s 1 (W v) f P ≠ 0 := by
  sorry

end LocalWitness

end Masullo.ADIII
