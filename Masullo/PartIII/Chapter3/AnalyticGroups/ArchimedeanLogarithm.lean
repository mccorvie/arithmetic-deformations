module

public import Masullo.PartIII.Chapter1.FormalModules.RelativeFrobenius
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ClassNumber.Finite
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.PartIII.Chapter3.AnalyticGroups.ArchimedeanLogarithm_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §11.1, pp. 37–38 (TeX lines 3555–3650). The logarithm at a complex embedding,
the archimedean principalizer bound, its convergence, the archimedean blocks and the common
domain of the inverse logarithms (Definitions 11.1, 11.4, Lemmas 11.2, 11.5, Proposition 11.3).

Standing hypotheses: an ordinary Hilbert class field `g : Ground F H` and a coherent family
`c : CoherentGenerators g`, i.e. the principalizers satisfy (1.1.2) (TeX `eq:star`). The
archimedean bound (11.1.2) is the explicit predicate `PrincipalizerBound c C`, passed as an
argument wherever the paper assumes it. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors TensorProduct

section CountHelpers

open Filter

variable {F : Type*} [Field F] [NumberField F]

private theorem sec11a_card_le (n : ℕ) {s : ℕ} (hn : n ≤ s) :
    Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} ≤
      Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val ≤ s} :=
  Nat.card_mono (s := {I : (Ideal (𝓞 F))⁰ | Ideal.absNorm I.val = n})
    (Ring.HasFiniteQuotients.finite_absNorm_le₀ s)
    (fun I (hI : Ideal.absNorm I.val = n) ↦ (show Ideal.absNorm I.val ≤ s by omega))

private theorem sec11a_count_bound :
    ∃ K : ℝ, ∀ n : ℕ,
      (Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} : ℝ) ≤ K * n := by
  obtain ⟨L, hL⟩ := (Ideal.tendsto_norm_le_div_atTop₀ F).isBoundedUnder_le
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (eventually_map.mp hL)
  set N₀ := ⌈max s₀ 1⌉₊
  set B : ℝ := (Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val ≤ N₀} : ℝ)
  refine ⟨max L 0 + B, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = 0} :=
      ⟨fun I ↦ Ideal.absNorm_ne_zero_of_nonZeroDivisors I.1 I.2⟩
    rw [Nat.card_of_isEmpty]; simp
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  rcases le_or_gt n N₀ with h | h
  · have h1 : (Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} : ℝ) ≤ B :=
      Nat.cast_le.mpr (sec11a_card_le n h)
    nlinarith [le_max_right L 0]
  · have hs : s₀ ≤ (n : ℝ) := by
      have := Nat.le_ceil (max s₀ 1)
      have h' : (N₀ : ℝ) ≤ n := by exact_mod_cast h.le
      linarith [le_max_left s₀ 1]
    have hspec : _ ≤ L := hs₀ n hs
    have hnpos : (0 : ℝ) < n := by linarith
    have hcount : (Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val ≤ (n : ℝ)} : ℝ) ≤ L * n := by
      rwa [div_le_iff₀ hnpos] at hspec
    have heq : Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val ≤ (n : ℝ)} =
        Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val ≤ n} := by
      exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by simp only [Nat.cast_le])
    rw [heq] at hcount
    have h1 : (Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} : ℝ) ≤ L * n :=
      (Nat.cast_le.mpr (sec11a_card_le n le_rfl)).trans hcount
    nlinarith [le_max_left L 0]


private theorem sec11a_summable_norm (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun 𝔞 : (Ideal (𝓞 F))⁰ ↦
      r ^ Ideal.absNorm 𝔞.val * (Ideal.absNorm 𝔞.val : ℝ) ^ k) := by
  set φ : ℕ → ℝ := fun n ↦ r ^ n * (n : ℝ) ^ k
  have hφ0 : ∀ n, 0 ≤ φ n := fun n ↦ mul_nonneg (pow_nonneg hr0 _) (pow_nonneg n.cast_nonneg _)
  let S : ℕ → Set (Ideal (𝓞 F))⁰ := fun n ↦ {I | Ideal.absNorm I.val = n}
  have hfin : ∀ n, (S n).Finite := fun n ↦
    (Ring.HasFiniteQuotients.finite_absNorm_le₀ n).subset fun I (hI : _ = n) ↦ hI.le
  change Summable (fun 𝔞 : (Ideal (𝓞 F))⁰ ↦ φ (Ideal.absNorm 𝔞.val))
  rw [summable_partition (fun 𝔞 ↦ hφ0 _) (s := S) (fun I ↦ ⟨_, rfl, fun j hj ↦ hj.symm⟩)]
  refine ⟨fun n ↦ (hfin n).summable (fun I ↦ φ (Ideal.absNorm I.val)), ?_⟩
  have htsum : ∀ n, ∑' I : S n, φ (Ideal.absNorm I.1.val) =
      (Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} : ℝ) * φ n := by
    intro n
    have : Fintype (S n) := (hfin n).fintype
    rw [tsum_fintype, Finset.sum_congr rfl fun I _ ↦ congrArg φ I.2, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    rfl
  simp_rw [htsum]
  obtain ⟨K, hK⟩ := sec11a_count_bound (F := F)
  have hgeom := (summable_pow_mul_geometric_of_norm_lt_one (k + 1)
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])).mul_left K
  refine hgeom.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hφ0 n)) fun n ↦ ?_
  calc (Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} : ℝ) * φ n
      ≤ (K * n) * φ n := mul_le_mul_of_nonneg_right (hK n) (hφ0 n)
    _ = K * ((n : ℝ) ^ (k + 1) * r ^ n) := by simp only [φ]; ring

end CountHelpers

section UnitBalance

open NumberField.mixedEmbedding NumberField.InfinitePlace in
private theorem sec11a_unit_balance (F : Type*) [Field F] [NumberField F] :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : F, x ≠ 0 → ∃ u : (𝓞 F)ˣ, ∀ σ : F →+* ℂ,
      K⁻¹ * |(Algebra.norm ℚ x : ℝ)| ^ ((1 : ℝ) / Module.finrank ℚ F) ≤
          ‖σ (((u : 𝓞 F) : F) * x)‖ ∧
        ‖σ (((u : 𝓞 F) : F) * x)‖ ≤
          K * |(Algebra.norm ℚ x : ℝ)| ^ ((1 : ℝ) / Module.finrank ℚ F) := by
  classical
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (fundamentalCone.isBounded_normLeOne F)
  set R := max R₀ 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  set d := Module.finrank ℚ F with hddef
  have hd0 : 0 < d := Module.finrank_pos
  refine ⟨R ^ d, one_le_pow₀ hR1, fun x hx ↦ ?_⟩
  set N := |(Algebra.norm ℚ x : ℝ)| with hNdef
  have hNpos : 0 < N := abs_pos.mpr (by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hx))
  have hnX : mixedEmbedding.norm (mixedEmbedding F x) = N := by
    rw [norm_eq_norm, hNdef, Rat.cast_abs]
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (x := mixedEmbedding F x)
    (by rw [hnX]; exact hNpos.ne')
  set s := N ^ ((1 : ℝ) / d) with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hNpos _
  have hsd : s ^ d = N := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hd0.ne'), Real.rpow_one]
  set Y := s⁻¹ • (u • mixedEmbedding F x) with hYdef
  have hY : Y ∈ fundamentalCone F := fundamentalCone.smul_mem_of_mem hu (inv_ne_zero hs.ne')
  have hnY : mixedEmbedding.norm Y = 1 := by
    rw [hYdef, mixedEmbedding.norm_smul, norm_unit_smul, hnX, abs_inv,
      abs_of_pos hs, inv_pow, ← hddef, hsd, inv_mul_cancel₀ hNpos.ne']
  have hYR : ‖Y‖ ≤ R :=
    (hR₀ Y (fundamentalCone.mem_normLeOne.mpr ⟨hY, hnY.le⟩)).trans (le_max_left _ _)
  have hplace : ∀ w : InfinitePlace F, normAtPlace w Y = s⁻¹ * w (((u : 𝓞 F) : F) * x) := by
    intro w
    rw [hYdef, normAtPlace_smul, abs_inv, abs_of_pos hs, unitSMul_smul, ← map_mul,
      normAtPlace_apply]
  have hle : ∀ w : InfinitePlace F, normAtPlace w Y ≤ R := by
    intro w
    have h : normAtPlace w Y ≤ ‖Y‖ := by
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun w ↦ normAtPlace w Y) (Finset.mem_univ w)
    exact h.trans hYR
  have hlow : ∀ w : InfinitePlace F, (R ^ d)⁻¹ ≤ normAtPlace w Y := by
    intro w
    have h1 : (1 : ℝ) ≤ normAtPlace w Y ^ mult w * R ^ d := by
      rw [← hnY, mixedEmbedding.norm_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (normAtPlace_nonneg _ _) _)
      calc ∏ v ∈ Finset.univ.erase w, normAtPlace v Y ^ mult v
          ≤ ∏ v ∈ Finset.univ.erase w, R ^ mult v :=
            Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (normAtPlace_nonneg _ _) _)
              fun v _ ↦ pow_le_pow_left₀ (normAtPlace_nonneg _ _) (hle v) _
        _ ≤ R ^ d := by
            rw [Finset.prod_pow_eq_pow_sum, hddef, ← sum_mult_eq (K := F)]
            exact pow_le_pow_right₀ hR1 (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
    have hRd : 0 < R ^ d := pow_pos (by linarith) _
    have h2 : (R ^ d)⁻¹ ≤ normAtPlace w Y ^ mult w := by
      rw [inv_le_iff_one_le_mul₀ hRd]
      linarith [h1, mul_comm (normAtPlace w Y ^ mult w) (R ^ d)]
    rcases le_or_gt 1 (normAtPlace w Y) with h | h
    · exact (inv_le_one_of_one_le₀ (one_le_pow₀ hR1)).trans h
    · exact h2.trans (pow_le_of_le_one (normAtPlace_nonneg _ _) h.le mult_ne_zero)
  refine ⟨u, fun σ ↦ ?_⟩
  have hw := hplace (InfinitePlace.mk σ)
  rw [InfinitePlace.apply] at hw
  constructor
  · have := hlow (InfinitePlace.mk σ)
    rw [hw, le_inv_mul_iff₀ hs] at this
    rwa [mul_comm] at this
  · have := (hle (InfinitePlace.mk σ)).trans (le_self_pow₀ hR1 hd0.ne')
    rw [hw, inv_mul_le_iff₀ hs] at this
    rwa [mul_comm s] at this

end UnitBalance

section ExistenceHelpers

private theorem sec11a_finite_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i ∈ s, M⁻¹ ≤ f i ∧ f i ≤ M := by
  have hnn : ∀ j ∈ s, 0 ≤ f j + (f j)⁻¹ := fun j hj ↦ by have := hf j hj; positivity
  refine ⟨1 + ∑ i ∈ s, (f i + (f i)⁻¹), ?_, fun i hi ↦ ?_⟩
  · linarith [Finset.sum_nonneg hnn]
  · have hfi := hf i hi
    have hle : f i + (f i)⁻¹ ≤ ∑ j ∈ s, (f j + (f j)⁻¹) :=
      Finset.single_le_sum (f := fun j ↦ f j + (f j)⁻¹) hnn hi
    have hinv : 0 < (f i)⁻¹ := inv_pos.mpr hfi
    constructor
    · rw [inv_le_comm₀ (by linarith) hfi]; linarith
    · linarith

private theorem sec11a_exists_principal {F : Type*} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (h : ClassGroup.mk F I = 1) :
    ∃ β : Fˣ, toPrincipalIdeal (𝓞 F) F β = I := by
  obtain ⟨x, hx⟩ := (ClassGroup.mk_eq_one_iff.mp h).principal
  have hx' : (I : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ x := by
    refine FractionalIdeal.coeToSubmodule_injective ?_
    dsimp only
    rw [FractionalIdeal.coeToSubmodule_spanSingleton]; exact hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply Units.ne_zero I
    rw [hx']; simp
  exact ⟨Units.mk0 x hx0, by rw [toPrincipalIdeal_eq_iff]; exact hx'.symm⟩

private theorem sec11a_reduce_exponents {F : Type*} [Field F] [NumberField F] {r : ℕ}
    (a : Fin r → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : HeightOneSpectrum (𝓞 F) → Fˣ)
    (k : HeightOneSpectrum (𝓞 F) → Fin r → ℤ)
    (ht : ∀ v, FractionalIdeal.mk0 F (primeIdeal v) =
      toPrincipalIdeal (𝓞 F) F (t v) * ∏ i, a i ^ k v i) :
    ∃ n : Fin r → ℕ, (∀ i, 0 < n i) ∧ ∃ t' : HeightOneSpectrum (𝓞 F) → Fˣ, ∀ v,
      FractionalIdeal.mk0 F (primeIdeal v) =
        toPrincipalIdeal (𝓞 F) F (t' v) * ∏ i, a i ^ (k v i % (n i : ℤ)) := by
  set n : Fin r → ℕ := fun i ↦ orderOf (ClassGroup.mk F (a i))
  have hβ : ∀ i, ∃ β : Fˣ, toPrincipalIdeal (𝓞 F) F β = a i ^ (n i : ℤ) := fun i ↦
    sec11a_exists_principal _ (by rw [map_zpow, zpow_natCast, pow_orderOf_eq_one])
  choose β hβ using hβ
  refine ⟨n, fun i ↦ orderOf_pos _, fun v ↦ t v * ∏ i, β i ^ (k v i / (n i : ℤ)), fun v ↦ ?_⟩
  rw [ht v, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow, hβ i, ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]

end ExistenceHelpers

section Logarithm

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Definition III.3.2.1.1, p. 288, (III.3.2.1.1). The logarithm at an embedding `τ : H → ℂ`,
`ℓ_τ(T) = ∑_{0 ≠ 𝔞 ⊆ A} T^{N𝔞} / τ(π_𝔞)`, as a sum over the nonzero integral ideals of
`A = 𝓞 F`, with `π_𝔞 = idealPrincipalizer c 𝔞` and `N𝔞 = |A/𝔞|`.
The sum is Mathlib's unconditional `tsum`; it is meaningful where the family is summable,
which Lemma 11.2 establishes on the open unit disk under the bound (11.1.2). -/
@[expose] def archLog (τ : H →+* ℂ) (T : ℂ) : ℂ :=
  ∑' 𝔞 : (Ideal (𝓞 F))⁰, T ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)

/-- Paper: Complete Definition III.3.2.1.1, p. 288. The formal power series of `ℓ_τ`: the coefficients of the
ideal logarithm `idealLog c ∈ H⟦T⟧` (Definition 1.6) mapped through `τ`. -/
@[expose] def archLogSeries (τ : H →+* ℂ) : PowerSeries ℂ := (idealLog c).map τ

/-- Paper: Complete Lemma III.3.2.1.2, p. 288, (III.3.2.1.2). The archimedean bound on the principalizers: `C ≥ 1`
and `C⁻¹ (N𝔭)^{1/d} ≤ |τ(π_𝔭)| ≤ C (N𝔭)^{1/d}` at every finite prime `𝔭` of `F` and every
embedding `τ : H → ℂ`, where `d = [F : ℚ]`. -/
def PrincipalizerBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (τ : H →+* ℂ),
    C⁻¹ * (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) ≤
        ‖τ ((c.pi v : 𝓞 H) : H)‖ ∧
      ‖τ ((c.pi v : 𝓞 H) : H)‖ ≤
        C * (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F)

/-- Paper: Complete Lemma III.3.2.1.2, p. 288, (III.3.2.1.2). Characterizing lemma for `PrincipalizerBound`. -/
theorem principalizerBound_iff {C : ℝ} :
    PrincipalizerBound c C ↔ 1 ≤ C ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (τ : H →+* ℂ),
      C⁻¹ * (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) ≤
          ‖τ ((c.pi v : 𝓞 H) : H)‖ ∧
        ‖τ ((c.pi v : 𝓞 H) : H)‖ ≤
          C * (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) :=
  Iff.rfl

section PrincipalizerBoundHelpers


private theorem sec11a_principalizer_one (c : CoherentGenerators g) :
    idealPrincipalizer c 1 = 1 := by
  have h := congrArg Prod.fst (primePairProduct_eq c 1 [] (by simp))
  exact h.symm.trans rfl

private theorem sec11a_principalizer_prime (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 F)) : idealPrincipalizer c (primeIdeal v) = c.pi v := by
  have h := congrArg Prod.fst (primePairProduct_eq c (primeIdeal v) [v] (by simp))
  refine h.symm.trans ?_
  show c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) 1 = c.pi v
  rw [map_one, mul_one]

private theorem sec11a_norm_le (c : CoherentGenerators g) {C : ℝ} (hC : PrincipalizerBound c C)
    (J : Ideal (𝓞 F)) : ∀ (hJ : J ∈ (Ideal (𝓞 F))⁰) (τ : H →+* ℂ),
      (Ideal.absNorm J : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) ≤
        C ^ Multiset.card (normalizedFactors J) *
          ‖τ ((idealPrincipalizer c ⟨J, hJ⟩ : 𝓞 H) : H)‖ := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro hJ; exact absurd hJ (zero_notMem_nonZeroDivisors)
  | h₂ x hx =>
    intro hJ τ
    have hx1 : x = 1 := by rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp hx
    subst hx1
    have : (⟨1, hJ⟩ : (Ideal (𝓞 F))⁰) = 1 := rfl
    rw [this, sec11a_principalizer_one]
    simp [-Ideal.one_eq_top]
  | h₃ a p ha hp ih =>
    intro hJ τ
    have ha' : a ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero ha
    set v := HeightOneSpectrum.ofPrime hp
    have hpa : (⟨p * a, hJ⟩ : (Ideal (𝓞 F))⁰) =
        primeIdeal v * ⟨a, ha'⟩ := rfl
    set σ := g.sigma (primeIdeal v)
    have hval : ((idealPrincipalizer c (primeIdeal v * ⟨a, ha'⟩) : 𝓞 H) : H) =
        (c.pi v : H) * σ ((idealPrincipalizer c ⟨a, ha'⟩ : 𝓞 H) : H) := by
      rw [idealPrincipalizer_mul, sec11a_principalizer_prime]; rfl
    rw [hpa, hval, map_mul τ, norm_mul, normalizedFactors_mul hp.ne_zero ha,
      normalizedFactors_irreducible hp.irreducible, map_mul Ideal.absNorm, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have h1 := ((principalizerBound_iff c).mp hC).2 v τ
    have h2 := ih (ha') (τ.comp (σ : H →+* H))
    have hC1 := ((principalizerBound_iff c).mp hC).1
    simp only [RingHom.comp_apply] at h2
    have hpv : (Ideal.absNorm v.asIdeal : ℝ) = Ideal.absNorm p := rfl
    rw [hpv] at h1
    rw [Multiset.card_add, Multiset.card_singleton, pow_add, pow_one]
    have hC0 : 0 < C := by linarith
    have h1' : (Ideal.absNorm p : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) ≤
        C * ‖τ ((c.pi v : 𝓞 H) : H)‖ := by
      exact (inv_mul_le_iff₀ hC0).mp h1.1
    calc _ ≤ (C * ‖τ ((c.pi v : 𝓞 H) : H)‖) * (C ^ Multiset.card (normalizedFactors a) *
          ‖τ (σ ((idealPrincipalizer c ⟨a, ha'⟩ : 𝓞 H) : H))‖) :=
          mul_le_mul h1' h2 (by positivity) (by positivity)
      _ = _ := by ring


private theorem sec11a_two_pow_card_le (J : Ideal (𝓞 F)) (hJ : J ≠ 0) :
    2 ^ Multiset.card (normalizedFactors J) ≤ Ideal.absNorm J := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJ
  | h₂ x hx =>
    have hx1 : x = 1 := by rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp hx
    subst hx1
    simp [-Ideal.one_eq_top]
  | h₃ a p ha hp ih =>
    rw [normalizedFactors_mul hp.ne_zero ha, normalizedFactors_irreducible hp.irreducible,
      Multiset.card_add, Multiset.card_singleton, pow_add, pow_one, map_mul]
    have h2 : 2 ≤ Ideal.absNorm p := by
      have h0 : Ideal.absNorm p ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hp.ne_zero
      have h1 : Ideal.absNorm p ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff, ← Ideal.isUnit_iff]; exact hp.not_isUnit
      omega
    exact Nat.mul_le_mul h2 (ih ha)

end PrincipalizerBoundHelpers

/-- Paper: Complete Proof of Lemma III.3.2.1.2, p. 288, (III.3.2.1.3), first inequality. Under (III.3.2.1.2),
`|τ(π_𝔞)|⁻¹ ≤ C^{Ω(𝔞)} (N𝔞)^{-1/d}` for every embedding, where `Ω(𝔞)` is the number of prime
factors of `𝔞` counted with multiplicity. -/
theorem principalizer_inv_le_pow_card_factors {C : ℝ} (hC : PrincipalizerBound c C)
    (τ : H →+* ℂ) (𝔞 : (Ideal (𝓞 F))⁰) :
    ‖τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)‖⁻¹ ≤
      C ^ Multiset.card (normalizedFactors 𝔞.val) *
        (Ideal.absNorm 𝔞.val : ℝ) ^ (-(1 : ℝ) / Module.finrank ℚ F) := by
  have h := sec11a_norm_le c hC 𝔞.val 𝔞.property τ
  have hx : 0 < ‖τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)‖ :=
    norm_pos_iff.mpr ((map_ne_zero τ).mpr (by exact_mod_cast idealPrincipalizer_ne_zero c 𝔞))
  have hN : 0 < (Ideal.absNorm 𝔞.val : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔞))
  have hNe : 0 < (Ideal.absNorm 𝔞.val : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) :=
    Real.rpow_pos_of_pos hN _
  rw [neg_div, Real.rpow_neg hN.le, ← div_eq_mul_inv, le_div_iff₀ hNe, inv_mul_le_iff₀ hx,
    mul_comm]
  exact h

/-- Paper: Complete Proof of Lemma III.3.2.1.2, p. 288, (III.3.2.1.3), second inequality. Under (III.3.2.1.2),
`|τ(π_𝔞)|⁻¹ ≤ (N𝔞)^b` with `b = log C / log 2`, for every embedding. -/
theorem principalizer_inv_le_rpow {C : ℝ} (hC : PrincipalizerBound c C)
    (τ : H →+* ℂ) (𝔞 : (Ideal (𝓞 F))⁰) :
    ‖τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)‖⁻¹ ≤
      (Ideal.absNorm 𝔞.val : ℝ) ^ (Real.log C / Real.log 2) := by
  have hC1 := ((principalizerBound_iff c).mp hC).1
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞.val :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔞))
  refine (principalizer_inv_le_pow_card_factors c hC τ 𝔞).trans ?_
  have hpow : (Ideal.absNorm 𝔞.val : ℝ) ^ (-(1 : ℝ) / Module.finrank ℚ F) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Nat.cast_nonneg _))
  refine (mul_le_of_le_one_right (pow_nonneg (by linarith) _) hpow).trans ?_
  have h2 : ((2 : ℝ) ^ Multiset.card (normalizedFactors 𝔞.val)) ≤ Ideal.absNorm 𝔞.val := by
    exact_mod_cast sec11a_two_pow_card_le 𝔞.val (nonZeroDivisors.coe_ne_zero 𝔞)
  have hb : 0 ≤ Real.log C / Real.log 2 :=
    div_nonneg (Real.log_nonneg hC1) (Real.log_nonneg (by norm_num))
  have hC2 : C = (2 : ℝ) ^ (Real.log C / Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by linarith)]
  calc C ^ Multiset.card (normalizedFactors 𝔞.val)
      = ((2 : ℝ) ^ Multiset.card (normalizedFactors 𝔞.val)) ^ (Real.log C / Real.log 2) := by
        conv_lhs => rw [hC2]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 hb

/-- Paper: Complete Lemma III.3.2.1.2, p. 288. Under the bound (III.3.2.1.2), the series (III.3.2.1.1) converges absolutely
and uniformly on every closed disk of radius `r < 1`, at all embeddings simultaneously: one
summable majorant `M` (Weierstrass M-test) dominates every term `T^{N𝔞}/τ(π_𝔞)` for all
`|T| ≤ r` and all embeddings `τ`. -/
theorem archLog_summable_uniform {C : ℝ} (hC : PrincipalizerBound c C) {r : ℝ} (hr : r < 1) :
    ∃ M : (Ideal (𝓞 F))⁰ → ℝ, Summable M ∧
      ∀ (τ : H →+* ℂ) (𝔞 : (Ideal (𝓞 F))⁰) (T : ℂ), ‖T‖ ≤ r →
        ‖T ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)‖ ≤ M 𝔞 := by
  set k := ⌈Real.log C / Real.log 2⌉₊
  refine ⟨fun 𝔞 ↦ max r 0 ^ Ideal.absNorm 𝔞.val * (Ideal.absNorm 𝔞.val : ℝ) ^ k,
    sec11a_summable_norm k (le_max_right _ _) (max_lt hr one_pos), fun τ 𝔞 T hT ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞.val :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔞))
  rw [norm_div, norm_pow, div_eq_mul_inv]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_max_left _ _)) _)
    ((principalizer_inv_le_rpow c hC τ 𝔞).trans ?_) (inv_nonneg.mpr (norm_nonneg _))
    (pow_nonneg (le_max_right _ _) _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil _)

section ArchLogHelpers

private theorem sec11a_archLog_def (τ : H →+* ℂ) (T : ℂ) :
    archLog c τ T = ∑' 𝔞 : (Ideal (𝓞 F))⁰,
      T ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) := rfl

private theorem sec11a_summable_term {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ)
    {T : ℂ} (hT : ‖T‖ < 1) :
    Summable (fun 𝔞 : (Ideal (𝓞 F))⁰ ↦
      T ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)) := by
  obtain ⟨M, hM, hb⟩ := archLog_summable_uniform c hC hT
  exact Summable.of_norm_bounded hM (fun 𝔞 ↦ hb τ 𝔞 T le_rfl)

private theorem sec11a_coeff_archLogSeries (τ : H →+* ℂ) (n : ℕ)
    [Fintype {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n}] :
    PowerSeries.coeff n (archLogSeries c τ) =
      ∑ I : {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n},
        (τ ((idealPrincipalizer c I.1 : 𝓞 H) : H))⁻¹ := by
  classical
  rw [archLogSeries, PowerSeries.coeff_map, idealLog, idealSum, PowerSeries.coeff_mk, map_sum]
  simp only [map_inv₀]
  refine Finset.sum_subtype _ (fun I ↦ ?_) _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

end ArchLogHelpers

/-- Paper: Complete Definition III.3.2.1.1 and Lemma III.3.2.1.2, p. 288. Under (III.3.2.1.2), on the open unit disk the
ideal-indexed sum (11.1.1) is the sum of the power series `archLogSeries c τ`, grouping
ideals of equal norm. -/
theorem archLog_eq_tsum_coeff {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ) {T : ℂ}
    (hT : ‖T‖ < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (archLogSeries c τ) * T ^ n) (archLog c τ T) := by
  have h := (sec11a_summable_term c hC τ hT).hasSum.tsum_fiberwise
    (fun 𝔞 : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm 𝔞.val)
  rw [← sec11a_archLog_def] at h
  convert h using 1
  funext n
  have hfin : Finite {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} :=
    ((Ring.HasFiniteQuotients.finite_absNorm_le₀ n).subset
      (t := {I : (Ideal (𝓞 F))⁰ | Ideal.absNorm I.val = n}) fun I (hI : _ = n) ↦ hI.le).to_subtype
  have : Fintype {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} := Fintype.ofFinite _
  let e : {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.val = n} ≃
      ((fun 𝔞 : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm 𝔞.val) ⁻¹' {n}) :=
    Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
  rw [← Equiv.tsum_eq e, tsum_fintype, sec11a_coeff_archLogSeries, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  change _ = T ^ Ideal.absNorm I.1.val / _
  rw [I.2, div_eq_inv_mul]
  rfl

/-- Paper: Complete Proposition III.3.2.1.3, p. 288, first assertion. The principalizers may be chosen
(coherently, i.e. satisfying (1.1.2)) so that the bound (11.1.2) holds with a single `C ≥ 1`
for every finite prime and every embedding of `H`. -/
theorem exists_principalizerBound (g : Ground F H) :
    ∃ (c : CoherentGenerators g) (C : ℝ), PrincipalizerBound c C := by
  classical
  obtain ⟨r, q, A, hA⟩ := exists_cyclicIdealRepresentatives g
  let a (i : Fin r) := FractionalIdeal.mk0 F (A i)
  have ha (i : Fin r) : g.artin (ClassGroup.mk F (a i)) = q.generator i := by
    simpa only [a, ClassGroup.mk_mk0, Ground.sigma] using hA i
  obtain ⟨b, c₀, p, hp, hcomm, hI⟩ := simultaneousGeneratorPairs g q a ha
  have hp' (i : Fin r) : (p i).right = q.generator i ∧
      toPrincipalIdeal (𝓞 H) H (p i).left =
        Units.map (FractionalIdeal.extendedHom H (𝓞 H)).toMonoidHom (a i) := by
    refine ⟨?_, hI i⟩
    have h := congrArg SemidirectProduct.rightHom (hp i)
    simpa only [map_mul, map_inv, SemidirectProduct.rightHom_inl, inv_one, one_mul,
      mul_one, SemidirectProduct.rightHom_eq_right] using h
  obtain ⟨t, k, ht⟩ := exists_primeFactorizations g q a ha
  obtain ⟨n, hn, t', ht'⟩ := sec11a_reduce_exponents a t k ht
  obtain ⟨c, hc⟩ := primePairs_of_factorizations g q a p ha hp' hcomm t'
    (fun v i ↦ k v i % (n i : ℤ)) ht'
  set k' : HeightOneSpectrum (𝓞 F) → Fin r → ℤ := fun v i ↦ k v i % (n i : ℤ) with hk'
  set B : (Fin r → ℤ) → H := fun κ ↦ (((List.ofFn fun i ↦ p i ^ κ i).prod).left : H) with hB
  have hB0 : ∀ κ, B κ ≠ 0 := fun κ ↦ Units.ne_zero _
  have hpi : ∀ v, ((c.pi v : 𝓞 H) : H) = algebraMap F H (t' v) * B (k' v) := by
    intro v
    obtain ⟨h1, -⟩ := hc v
    rw [← h1, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, Units.val_mul]
    rfl
  set S : Finset (Fin r → ℤ) := Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i) with hS
  have hkS : ∀ v, k' v ∈ S := fun v ↦ Fintype.mem_piFinset.mpr fun i ↦
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by exact_mod_cast (hn i).ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast hn i)⟩
  set J : (Fin r → ℤ) → ℚ := fun κ ↦ FractionalIdeal.absNorm
    ((∏ i, a i ^ κ i : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) with hJ
  have hJpos : ∀ κ, 0 < J κ := fun κ ↦ lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (by rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact Units.ne_zero _))
  have hnorm : ∀ v, (Ideal.absNorm v.asIdeal : ℝ) =
      |(Algebra.norm ℚ (t' v : F) : ℝ)| * (J (k' v) : ℝ) := by
    intro v
    have h := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F)) (ht' v)
    simp only [Units.val_mul, map_mul, coe_toPrincipalIdeal,
      FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_absNorm] at h
    have h' : ((Ideal.absNorm v.asIdeal : ℚ) : ℝ) =
        ((|Algebra.norm ℚ (t' v : F)| * J (k' v) : ℚ) : ℝ) := congrArg _ h
    rwa [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast] at h'
  obtain ⟨K, hK1, hK⟩ := sec11a_unit_balance F
  choose u hu using fun v ↦ hK (t' v : F) (Units.ne_zero _)
  obtain ⟨M₁, hM₁, hM₁b⟩ := sec11a_finite_bounds (S ×ˢ (Finset.univ : Finset (H →+* ℂ)))
    (fun x ↦ ‖x.2 (B x.1)‖) (fun x _ ↦ norm_pos_iff.mpr ((map_ne_zero _).mpr (hB0 _)))
  obtain ⟨M₂, hM₂, hM₂b⟩ := sec11a_finite_bounds S
    (fun κ ↦ (J κ : ℝ) ^ (-(1 : ℝ) / Module.finrank ℚ F))
    (fun κ _ ↦ Real.rpow_pos_of_pos (by exact_mod_cast hJpos κ) _)
  let c' : CoherentGenerators g :=
    { pi := fun v ↦ algebraMap (𝓞 F) (𝓞 H) (u v : 𝓞 F) * c.pi v
      generates := fun v ↦ by
        rw [Ideal.span_singleton_mul_left_unit ((u v).isUnit.map _), c.generates v]
      commute := fun v w ↦ by
        simp only [map_mul, AlgEquiv.commutes]
        linear_combination (algebraMap (𝓞 F) (𝓞 H) (u v : 𝓞 F) *
          algebraMap (𝓞 F) (𝓞 H) (u w : 𝓞 F)) * c.commute v w }
  refine ⟨c', K * M₁ * M₂, (principalizerBound_iff c').mpr
    ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hM₁) hM₂,
      fun v τ ↦ ?_⟩⟩
  set σ : F →+* ℂ := τ.comp (algebraMap F H) with hσ
  have hval : ‖τ ((c'.pi v : 𝓞 H) : H)‖ =
      ‖σ (((u v : 𝓞 F) : F) * t' v)‖ * ‖τ (B (k' v))‖ := by
    have hU : ((algebraMap (𝓞 F) (𝓞 H) (u v : 𝓞 F) : 𝓞 H) : H) =
        algebraMap F H ((u v : 𝓞 F) : F) := rfl
    have hcpi : ((c'.pi v : 𝓞 H) : H) =
        ((algebraMap (𝓞 F) (𝓞 H) (u v : 𝓞 F) : 𝓞 H) : H) * ((c.pi v : 𝓞 H) : H) := rfl
    rw [hcpi, hU, hpi v, ← mul_assoc, ← map_mul, map_mul τ, norm_mul]
    rfl
  set d := Module.finrank ℚ F with hd
  set q : ℝ := (J (k' v) : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; exact Rat.cast_pos.mpr (hJpos _)
  set P : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hP
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hE : |(Algebra.norm ℚ (t' v : F) : ℝ)| ^ ((1 : ℝ) / d) =
      P ^ ((1 : ℝ) / d) * q ^ (-(1 : ℝ) / d) := by
    have hN : |(Algebra.norm ℚ (t' v : F) : ℝ)| = P * q⁻¹ := by
      rw [hP, hnorm v, ← hq, mul_inv_cancel_right₀ hq0.ne']
    rw [hN, Real.mul_rpow hP0 (inv_nonneg.mpr hq0.le), Real.inv_rpow hq0.le, neg_div,
      Real.rpow_neg hq0.le]
  have hB1 := hM₁b (k' v, τ) (Finset.mem_product.mpr ⟨hkS v, Finset.mem_univ _⟩)
  have hB2 := hM₂b (k' v) (hkS v)
  simp only at hB1 hB2
  obtain ⟨hlo, hhi⟩ := hu v σ
  rw [hE] at hlo hhi
  rw [hval]
  have hK0 : 0 < K := by linarith
  have hM₁0 : 0 < M₁ := by linarith
  have hM₂0 : 0 < M₂ := by linarith
  have hs0 : 0 ≤ P ^ ((1 : ℝ) / d) := Real.rpow_nonneg hP0 _
  have hg0 : 0 < q ^ (-(1 : ℝ) / d) := Real.rpow_pos_of_pos hq0 _
  constructor
  · calc (K * M₁ * M₂)⁻¹ * P ^ ((1 : ℝ) / d)
        = (K⁻¹ * (P ^ ((1 : ℝ) / d) * M₂⁻¹)) * M₁⁻¹ := by
          rw [mul_inv, mul_inv]; ring
      _ ≤ (K⁻¹ * (P ^ ((1 : ℝ) / d) * q ^ (-(1 : ℝ) / d))) * ‖τ (B (k' v))‖ := by
          gcongr
          · exact hB2.1
          · exact hB1.1
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (norm_nonneg _)
  · calc ‖σ (((u v : 𝓞 F) : F) * t' v)‖ * ‖τ (B (k' v))‖
        ≤ (K * (P ^ ((1 : ℝ) / d) * q ^ (-(1 : ℝ) / d))) * M₁ :=
          mul_le_mul hhi hB1.2 (norm_nonneg _) (by positivity)
      _ ≤ (K * (P ^ ((1 : ℝ) / d) * M₂)) * M₁ := by gcongr; exact hB2.2
      _ = _ := by ring

/-- Paper: Complete Proposition III.3.2.1.3, p. 288, second assertion. For principalizers satisfying (III.3.2.1.2)
every `ℓ_τ` is holomorphic on `|T| < 1`. -/
theorem archLog_differentiableOn {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ) :
    DifferentiableOn ℂ (archLog c τ) (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hr : (‖z‖ + 1) / 2 < 1 := by linarith
  have hzr : ‖z‖ < (‖z‖ + 1) / 2 := by linarith
  obtain ⟨M, hM, hb⟩ := archLog_summable_uniform c hC hr
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' 𝔞 : (Ideal (𝓞 F))⁰,
      w ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H))
      (Metric.ball 0 ((‖z‖ + 1) / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm hM
      (fun 𝔞 ↦ ((differentiable_pow _).div_const _).differentiableOn) Metric.isOpen_ball
      (fun 𝔞 w hw ↦ hb τ 𝔞 w (mem_ball_zero_iff.mp hw).le)
  have he : archLog c τ = fun w : ℂ ↦ ∑' 𝔞 : (Ideal (𝓞 F))⁰,
      w ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) :=
    funext (sec11a_archLog_def c τ)
  rw [he]
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr))
    ).differentiableWithinAt

end Logarithm

section RationalWitness

/-- Paper: Complete Definition III.3.2.1.1 and (III.3.2.1.2), p. 288; non-vacuity witness. Over `F = H = ℚ`
with the positive prime generators `π_p = p` of Example 1.2.1, the bound (11.1.2) holds with
`C = 1`, since `d = 1` and `|τ(p)| = p = Np`. -/
theorem rational_principalizerBound :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g),
      (∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) ∧ PrincipalizerBound c 1 := by
  obtain ⟨g, c, hc, -⟩ := rationalExample
  refine ⟨g, c, hc, (principalizerBound_iff c).mpr ⟨le_refl _, fun v τ ↦ ?_⟩⟩
  have hd : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hτ : τ ((c.pi v : 𝓞 ℚ) : ℚ) = (Ideal.absNorm v.asIdeal : ℂ) := by
    rw [hc v]; simp
  rw [hτ, hd, Complex.norm_natCast]
  simp

end RationalWitness

section TensorHelpers

private theorem sec11a_tensorPiEquiv (k K : Type*) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K] [Algebra k ℂ]
    {ι : Type*} [Fintype ι] (e₀ : ι ≃ (K →ₐ[k] ℂ)) :
    ∃ e : (ℂ ⊗[k] K) ≃ₐ[ℂ] (ι → ℂ), ∀ x : K, e (1 ⊗ₜ[k] x) = fun i ↦ e₀ i x := by
  classical
  let g : K →ₐ[k] (ι → ℂ) := AlgHom.pi fun i ↦ e₀ i
  let ψ : ℂ ⊗[k] K →ₐ[ℂ] (ι → ℂ) := AlgHom.liftEquiv k ℂ K (ι → ℂ) g
  have hψ : ∀ x : K, ψ (1 ⊗ₜ[k] x) = fun i ↦ e₀ i x := fun x ↦ by
    simp only [ψ, AlgHom.liftEquiv_tmul, one_smul]; rfl
  have hsurj : Function.Surjective ψ.toLinearMap := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    set a : ι → ℂ := fun i ↦ f fun j ↦ if i = j then 1 else 0
    have hc : ∀ x : K, ∑ i, a i * e₀ i x = 0 := fun x ↦ by
      have h1 : f (ψ (1 ⊗ₜ x)) = 0 := hle ⟨1 ⊗ₜ x, rfl⟩
      rw [hψ, LinearMap.pi_apply_eq_sum_univ f] at h1
      simpa only [smul_eq_mul, mul_comm] using h1
    have hli := (linearIndependent_monoidHom K ℂ).comp
      (fun i ↦ ((e₀ i : K →+* ℂ) : K →* ℂ))
      (fun i j h ↦ e₀.injective (AlgHom.ext fun x ↦ DFunLike.congr_fun h x))
    rw [Fintype.linearIndependent_iff] at hli
    have hzero := hli a (funext fun x ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply, MonoidHom.coe_ofClass, RingHom.coe_coe] using hc x)
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    simp only [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [show f _ = a i from rfl, hzero i, smul_zero]
  have hdim : Module.finrank ℂ (ℂ ⊗[k] K) = Module.finrank ℂ (ι → ℂ) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, Fintype.card_congr e₀,
      AlgHom.card]
  have hinj : Function.Injective ψ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun x ↦ hψ x⟩

end TensorHelpers

section InverseHelpers

private theorem sec11a_norm_pow_sub_pow_le {x y : ℂ} {ρ : ℝ} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ)
    (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ n * ρ ^ (n - 1) * ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans hx
  calc ∑ i ∈ Finset.range n, ‖x ^ i * y ^ (n - 1 - i)‖
      ≤ ∑ _i ∈ Finset.range n, ρ ^ (n - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_mul, norm_pow, norm_pow]
        have hi' : i + (n - 1 - i) = n - 1 := by have := Finset.mem_range.mp hi; omega
        calc ‖x‖ ^ i * ‖y‖ ^ (n - 1 - i) ≤ ρ ^ i * ρ ^ (n - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
                (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity)
          _ = ρ ^ (n - 1) := by rw [← pow_add, hi']
    _ = n * ρ ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem sec11a_term_bound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) {N k : ℕ}
    (hN : 2 ≤ N) {t s : ℂ} (ht : ‖t‖ ≤ ρ) (hs : ‖s‖ ≤ ρ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ (N : ℝ) ^ k) :
    ‖t ^ N - s ^ N‖ * q ≤ ρ * ‖t - s‖ * (4 * ((1 / 2 : ℝ) ^ N * (N : ℝ) ^ (k + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have h1 := sec11a_norm_pow_sub_pow_le ht hs (m + 2)
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [hm] at h1
  have h2 : ρ ^ (m + 1) ≤ ρ * (1 / 2 : ℝ) ^ m := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ _) hρ0
  calc ‖t ^ (m + 2) - s ^ (m + 2)‖ * q
      ≤ (((m + 2 : ℕ) : ℝ) * ρ ^ (m + 1) * ‖t - s‖) * ((m + 2 : ℕ) : ℝ) ^ k :=
        mul_le_mul h1 hq hq0 (by positivity)
    _ ≤ (((m + 2 : ℕ) : ℝ) * (ρ * (1 / 2 : ℝ) ^ m) * ‖t - s‖) * ((m + 2 : ℕ) : ℝ) ^ k := by
        gcongr
    _ = _ := by push_cast; ring

/-- A map `f` of the closed disk of radius `ρ` with `f 0 = 0` and `f - id` `1/2`-Lipschitz is
injective there, hits every `w` with `‖w‖ < ρ/2`, and its `Classical.epsilon` inverse is
holomorphic on `‖w‖ < ρ/2` when `f` is holomorphic on the open disk. -/
private theorem sec11a_inverse_of_lipschitz (f : ℂ → ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hf0 : f 0 = 0)
    (hlip : ∀ t s : ℂ, ‖t‖ ≤ ρ → ‖s‖ ≤ ρ → ‖(f t - t) - (f s - s)‖ ≤ 1 / 2 * ‖t - s‖)
    (hdiff : ∀ t : ℂ, ‖t‖ < ρ → DifferentiableAt ℂ f t) :
    (∀ t s : ℂ, ‖t‖ ≤ ρ → ‖s‖ ≤ ρ → f t = f s → t = s) ∧
      (∀ w : ℂ, ‖w‖ < ρ / 2 → ∃ t, ‖t‖ ≤ ρ ∧ f t = w) ∧
      DifferentiableOn ℂ (fun w ↦ Classical.epsilon fun t : ℂ ↦ ‖t‖ ≤ ρ ∧ f t = w)
        (Metric.ball 0 (ρ / 2)) := by
  have hinv : ∀ t s : ℂ, ‖t‖ ≤ ρ → ‖s‖ ≤ ρ → ‖t - s‖ ≤ 2 * ‖f t - f s‖ := by
    intro t s ht hs
    have h := hlip t s ht hs
    have he : (f t - t) - (f s - s) = -((t - s) - (f t - f s)) := by ring
    rw [he, norm_neg] at h
    have := norm_sub_norm_le (t - s) (f t - f s)
    linarith
  have huniq : ∀ t s : ℂ, ‖t‖ ≤ ρ → ‖s‖ ≤ ρ → f t = f s → t = s := by
    intro t s ht hs hts
    have h := hinv t s ht hs
    rw [hts, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hexist : ∀ w : ℂ, ‖w‖ < ρ / 2 → ∃ t, ‖t‖ ≤ ρ ∧ f t = w := by
    intro w hw
    set Φ : ℂ → ℂ := fun t ↦ w - (f t - t) with hΦ
    have hmaps : Set.MapsTo Φ (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ) := by
      intro t ht
      rw [mem_closedBall_zero_iff] at ht ⊢
      have h := hlip t 0 ht (by simp [hρ0.le])
      rw [hf0, sub_zero, sub_zero, sub_zero] at h
      calc ‖Φ t‖ ≤ ‖w‖ + ‖f t - t‖ := norm_sub_le _ _
        _ ≤ ρ := by linarith
    have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ _ _) := by
      refine ⟨by norm_num,
        LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have h := hlip y.1 x.1 (mem_closedBall_zero_iff.mp y.2) (mem_closedBall_zero_iff.mp x.2)
      have he : Φ x.1 - Φ y.1 = (f y.1 - y.1) - (f x.1 - x.1) := by simp only [hΦ]; ring
      simp only [Set.MapsTo.val_restrict_apply, he, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      rwa [norm_sub_rev y.1 x.1] at h
    obtain ⟨t, ht, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (Metric.mem_closedBall_self hρ0.le) (edist_ne_top _ _)
    refine ⟨t, mem_closedBall_zero_iff.mp ht, ?_⟩
    have h : w - (f t - t) = t := hfix
    linear_combination -h
  refine ⟨huniq, hexist, ?_⟩
  set e : ℂ → ℂ := fun w ↦ Classical.epsilon fun t : ℂ ↦ ‖t‖ ≤ ρ ∧ f t = w with he
  have hspec : ∀ w : ℂ, ‖w‖ < ρ / 2 → ‖e w‖ ≤ ρ ∧ f (e w) = w := fun w hw ↦
    Classical.epsilon_spec (p := fun t : ℂ ↦ ‖t‖ ≤ ρ ∧ f t = w) (hexist w hw)
  have hlipe : LipschitzOnWith 2 e (Metric.ball 0 (ρ / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ ?_
    rw [mem_ball_zero_iff] at hw hw'
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    have h := hinv (e w) (e w') (hspec w hw).1 (hspec w' hw').1
    rwa [(hspec w hw).2, (hspec w' hw').2] at h
  intro w₀ hw₀
  have hw₀' : ‖w₀‖ < ρ / 2 := mem_ball_zero_iff.mp hw₀
  have hnhds : Metric.ball (0 : ℂ) (ρ / 2) ∈ nhds w₀ := Metric.isOpen_ball.mem_nhds hw₀
  have ht₀ : ‖e w₀‖ < ρ := by
    have h := hinv (e w₀) 0 (hspec w₀ hw₀').1 (by simp [hρ0.le])
    rw [(hspec w₀ hw₀').2, hf0, sub_zero, sub_zero] at h
    linarith
  have hd := (hdiff (e w₀) ht₀).hasDerivAt
  have hd' : HasDerivAt (fun t ↦ f t - t) (deriv f (e w₀) - 1) (e w₀) :=
    hd.sub (hasDerivAt_id _)
  have hle : ‖deriv f (e w₀) - 1‖ ≤ 1 / 2 := by
    refine hd'.le_of_lip' (by norm_num) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht₀)] with x hx
    exact hlip x (e w₀) (mem_ball_zero_iff.mp hx).le ht₀.le
  have hne : deriv f (e w₀) ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hle
    norm_num at hle
  have hfg : ∀ᶠ w in nhds w₀, f (e w) = w := by
    filter_upwards [hnhds] with w hw
    exact (hspec w (mem_ball_zero_iff.mp hw)).2
  exact (HasDerivAt.of_local_left_inverse (hlipe.continuousOn.continuousAt hnhds) hd hne
    hfg).differentiableAt.differentiableWithinAt

end InverseHelpers

section Blocks

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Definition III.3.2.1.4, p. 289. The embeddings `τ : H → ℂ` with `τ|_F = σ` index the
coordinates of the block `V_σ`; they are finite in number. -/
noncomputable instance instFintypeExtensionSec11a (σ : F →+* ℂ) :
    Fintype (ComplexEmbedding.Extension H σ) :=
  Fintype.ofFinite _

section BlockHelpers

private def sec11a_extensionAlgHomEquiv (σ : F →+* ℂ) :
    letI : Algebra F ℂ := σ.toAlgebra
    ComplexEmbedding.Extension H σ ≃ (H →ₐ[F] ℂ) :=
  letI : Algebra F ℂ := σ.toAlgebra
  { toFun := fun τ ↦
      { τ.1 with
        commutes' := fun x ↦ (RingHom.congr_fun (ComplexEmbedding.Extension.comp_eq τ) x) }
    invFun := fun f ↦ ⟨f.toRingHom, ⟨RingHom.ext fun x ↦ f.commutes x⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }

private def sec11a_sigmaEquiv :
    (Σ σ : F →+* ℂ, ComplexEmbedding.Extension H σ) ≃ (H →+* ℂ) :=
  (Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight fun _ ↦
    ComplexEmbedding.liesOver_iff).trans
    (Equiv.sigmaFiberEquiv fun τ : H →+* ℂ ↦ τ.comp (algebraMap F H))

end BlockHelpers

/-- Paper: Complete Definition III.3.2.1.4, p. 289, (III.3.2.1.4), first equality. For `σ : F → ℂ`, the block
`V_σ = ℂ ⊗_{F,σ} H` is identified with `∏_{τ|_F = σ} ℂ` by `1 ⊗ x ↦ (τ(x))_τ`. The project
uses the right-hand side `ComplexEmbedding.Extension H σ → ℂ` (with its sup norm) as `V_σ`. -/
theorem blockTensorEquiv (σ : F →+* ℂ) :
    letI : Algebra F ℂ := σ.toAlgebra
    ∃ e : (ℂ ⊗[F] H) ≃ₐ[ℂ] (ComplexEmbedding.Extension H σ → ℂ),
      ∀ x : H, e (1 ⊗ₜ[F] x) = fun τ ↦ τ.1 x := by
  let _ : Algebra F ℂ := σ.toAlgebra
  exact sec11a_tensorPiEquiv F H (sec11a_extensionAlgHomEquiv σ)

/-- Paper: Complete Definition III.3.2.1.4, p. 289, (III.3.2.1.4), second display. The full space
`V_H = ℂ ⊗_ℚ H` is identified with `∏_τ ℂ` over all embeddings `τ : H → ℂ`. -/
theorem fullTensorEquiv :
    ∃ e : (ℂ ⊗[ℚ] H) ≃ₐ[ℂ] ((H →+* ℂ) → ℂ), ∀ x : H, e (1 ⊗ₜ[ℚ] x) = fun τ ↦ τ x := by
  exact sec11a_tensorPiEquiv ℚ H (RingHom.equivRatAlgHom H ℂ)

/-- Paper: Complete Definition III.3.2.1.4, p. 289, (III.3.2.1.4). `V_H = ∏_σ V_σ`: regrouping the coordinates
by the restriction `σ = τ|_F`. -/
theorem fullSpace_equiv_blocks :
    ∃ e : ((H →+* ℂ) → ℂ) ≃ₗ[ℂ] ((σ : F →+* ℂ) → ComplexEmbedding.Extension H σ → ℂ),
      ∀ T σ τ, e T σ τ = T τ.1 := by
  exact ⟨(LinearEquiv.funCongrLeft ℂ ℂ sec11a_sigmaEquiv).trans
    (LinearEquiv.piCurry ℂ fun _ _ ↦ ℂ), fun _ _ _ ↦ rfl⟩

/-- Paper: Complete Remark after Definition III.3.2.1.4, p. 289. The block over `σ` has `h = [H : F]`
coordinates. -/
theorem card_extension (σ : F →+* ℂ) :
    Fintype.card (ComplexEmbedding.Extension H σ) = Module.finrank F H := by
  let _ : Algebra F ℂ := σ.toAlgebra
  rw [Fintype.card_congr (sec11a_extensionAlgHomEquiv σ), AlgHom.card]

/-- Paper: Complete Remark after Definition III.3.2.1.4, p. 289. For the ordinary Hilbert class field the
number of coordinates of a block is the class number `h` of `F`. -/
theorem card_extension_eq_classNumber (g : Ground F H) (σ : F →+* ℂ) :
    Fintype.card (ComplexEmbedding.Extension H σ) = NumberField.classNumber F := by
  rw [card_extension σ]
  have : IsGalois F H := g.abelian.toIsGalois
  rw [← IsGalois.card_aut_eq_finrank, NumberField.classNumber, ← Nat.card_eq_fintype_card,
    Nat.card_congr g.artin.toEquiv]

/-- Paper: Complete Remark after Definition III.3.2.1.4, p. 289. Taking all embeddings gives `d h`
coordinates, `d = [F : ℚ]`, `h = [H : F]`. -/
theorem card_embeddings_eq_mul :
    Fintype.card (H →+* ℂ) = Module.finrank ℚ F * Module.finrank F H := by
  rw [NumberField.Embeddings.card, Module.finrank_mul_finrank]

variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Definition III.3.2.1.4, p. 289, (III.3.2.1.5). The logarithm on `V_H`, coordinatewise:
`L(T) = (ℓ_τ(T_τ))_τ`. -/
@[expose] def archLogVec (T : (H →+* ℂ) → ℂ) : (H →+* ℂ) → ℂ := fun τ ↦ archLog c τ (T τ)

/-- Paper: Complete Definition III.3.2.1.4, p. 289, (III.3.2.1.5). The logarithm on the block `V_σ`:
`L_σ = (ℓ_τ)_{τ|_F = σ}`. -/
@[expose] def archBlockLog (σ : F →+* ℂ) (T : ComplexEmbedding.Extension H σ → ℂ) :
    ComplexEmbedding.Extension H σ → ℂ :=
  fun τ ↦ archLog c τ.1 (T τ)

/-- Paper: Complete Definition III.3.2.1.4, p. 289, (III.3.2.1.5), second expression. On the open unit polydisk
`L(T) = ∑_𝔞 (1 ⊗ π_𝔞⁻¹) T^{N𝔞}` with the product of `V_H = ∏_τ ℂ`, where `1 ⊗ π_𝔞⁻¹` is the
vector `(τ(π_𝔞)⁻¹)_τ`. -/
theorem archLogVec_hasSum {C : ℝ} (hC : PrincipalizerBound c C) {T : (H →+* ℂ) → ℂ}
    (hT : ‖T‖ < 1) :
    HasSum (fun 𝔞 : (Ideal (𝓞 F))⁰ ↦
        (fun τ : H →+* ℂ ↦ (τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H))⁻¹) *
          T ^ Ideal.absNorm 𝔞.val)
      (archLogVec c T) := by
  rw [Pi.hasSum]
  intro τ
  have hTτ : ‖T τ‖ < 1 := (norm_le_pi_norm T τ).trans_lt hT
  have h := (sec11a_summable_term c hC τ hTτ).hasSum
  rw [← sec11a_archLog_def] at h
  simp only [Pi.mul_apply, Pi.pow_apply]
  convert h using 1
  · funext 𝔞
    rw [div_eq_inv_mul]
  · rfl

/-- Paper: Complete Definition III.3.2.1.6, p. 289. The inverse `e_τ = ℓ_τ⁻¹` on the closed disk of radius `ρ`:
some `t` with `|t| ≤ ρ` and `ℓ_τ(t) = z`, chosen by `Classical.epsilon`. Lemma 11.5 shows the
choice is unique for `|z| < ρ/2` and a suitable `ρ`; elsewhere the value is unspecified. -/
@[expose] def archExp (ρ : ℝ) (τ : H →+* ℂ) (z : ℂ) : ℂ :=
  Classical.epsilon fun t : ℂ ↦ ‖t‖ ≤ ρ ∧ archLog c τ t = z

/-- Paper: Complete Definition III.3.2.1.6, p. 289. The inverse `e` of `L` on `V_H`, with factors `e_τ`. -/
@[expose] def archExpVec (ρ : ℝ) (z : (H →+* ℂ) → ℂ) : (H →+* ℂ) → ℂ :=
  fun τ ↦ archExp c ρ τ (z τ)

/-- Paper: Complete Definition III.3.2.1.6, p. 289. The restriction `e_σ = (e_τ)_{τ|_F = σ}` of `e` to the
block over `σ`. -/
@[expose] def archBlockExp (ρ : ℝ) (σ : F →+* ℂ) (z : ComplexEmbedding.Extension H σ → ℂ) :
    ComplexEmbedding.Extension H σ → ℂ :=
  fun τ ↦ archExp c ρ τ.1 (z τ)

/-- Paper: Complete Lemma III.3.2.1.5, p. 289, as a predicate on the radius. `0 < ρ < 1`, for every `z ∈ V_H`
with `‖z‖ < ρ/2` the equation `L(T) = z` has a unique solution with `‖T‖ ≤ ρ` (sup norm), and
the solution `e(z)` depends holomorphically on `z` on the open ball of radius `ρ/2`. -/
def IsInverseRadius (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧
    (∀ z : (H →+* ℂ) → ℂ, ‖z‖ < ρ / 2 → ∃! T : (H →+* ℂ) → ℂ, ‖T‖ ≤ ρ ∧ archLogVec c T = z) ∧
    DifferentiableOn ℂ (archExpVec c ρ) (Metric.ball 0 (ρ / 2))

/-- Paper: Complete Lemma III.3.2.1.5, p. 289. Characterizing lemma for `IsInverseRadius`. -/
theorem isInverseRadius_iff {ρ : ℝ} :
    IsInverseRadius c ρ ↔ 0 < ρ ∧ ρ < 1 ∧
      (∀ z : (H →+* ℂ) → ℂ, ‖z‖ < ρ / 2 →
        ∃! T : (H →+* ℂ) → ℂ, ‖T‖ ≤ ρ ∧ archLogVec c T = z) ∧
      DifferentiableOn ℂ (archExpVec c ρ) (Metric.ball 0 (ρ / 2)) :=
  Iff.rfl

section InverseRadiusHelpers

private theorem sec11a_archLog_zero (τ : H →+* ℂ) : archLog c τ 0 = 0 := by
  rw [sec11a_archLog_def]
  exact (tsum_congr fun 𝔞 ↦ by
    rw [zero_pow (Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔞), zero_div]).trans tsum_zero

private theorem sec11a_lipschitz {C : ℝ} (hC : PrincipalizerBound c C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (τ : H →+* ℂ) {ρ : ℝ}, ρ ≤ 1 / 2 → ∀ t s : ℂ, ‖t‖ ≤ ρ → ‖s‖ ≤ ρ →
      ‖(archLog c τ t - t) - (archLog c τ s - s)‖ ≤ ρ * A * ‖t - s‖ := by
  classical
  set k := ⌈Real.log C / Real.log 2⌉₊
  have hu : Summable (fun 𝔞 : (Ideal (𝓞 F))⁰ ↦
      4 * ((1 / 2 : ℝ) ^ Ideal.absNorm 𝔞.val * (Ideal.absNorm 𝔞.val : ℝ) ^ (k + 1))) :=
    (sec11a_summable_norm (k + 1) (by norm_num) (by norm_num)).mul_left 4
  refine ⟨∑' 𝔞 : (Ideal (𝓞 F))⁰,
      4 * ((1 / 2 : ℝ) ^ Ideal.absNorm 𝔞.val * (Ideal.absNorm 𝔞.val : ℝ) ^ (k + 1)),
    tsum_nonneg fun _ ↦ by positivity, fun τ ρ hρ t s ht hs ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg t).trans ht
  have h1 := sec11a_summable_term c hC τ (show ‖t‖ < 1 by linarith)
  have h2 := sec11a_summable_term c hC τ (show ‖s‖ < 1 by linarith)
  rw [sec11a_archLog_def, sec11a_archLog_def, sub_sub_sub_comm, ← h1.tsum_sub h2,
    (h1.sub h2).tsum_eq_add_tsum_ite 1]
  have hD1 : t ^ Ideal.absNorm ((1 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) /
      τ ((idealPrincipalizer c 1 : 𝓞 H) : H) -
      s ^ Ideal.absNorm ((1 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) /
      τ ((idealPrincipalizer c 1 : 𝓞 H) : H) = t - s := by
    rw [sec11a_principalizer_one]; simp
  rw [hD1, add_sub_cancel_left]
  refine (tsum_of_norm_bounded (hu.hasSum.mul_left (ρ * ‖t - s‖)) fun 𝔞 ↦ ?_).trans
    (le_of_eq (by ring))
  split_ifs with h𝔞
  · rw [norm_zero]; positivity
  · have hN2 : 2 ≤ Ideal.absNorm 𝔞.val := by
      have h0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔞
      have h1 : Ideal.absNorm 𝔞.val ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        intro htop; exact h𝔞 (Subtype.ext (htop.trans Ideal.one_eq_top.symm))
      omega
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞.val := by
      exact_mod_cast (by omega : 1 ≤ Ideal.absNorm 𝔞.val)
    have hq : ‖τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H)‖⁻¹ ≤ (Ideal.absNorm 𝔞.val : ℝ) ^ k := by
      refine (principalizer_inv_le_rpow c hC τ 𝔞).trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil _)
    rw [← sub_div, norm_div, div_eq_mul_inv]
    exact sec11a_term_bound hρ0 hρ hN2 ht hs (inv_nonneg.mpr (norm_nonneg _)) hq

end InverseRadiusHelpers

/-- Paper: Complete Lemma III.3.2.1.5, p. 289. Under the bound (III.3.2.1.2) (which makes `L` holomorphic on the
unit polydisk by Lemma 11.2) there is a radius `0 < ρ < 1` with the properties of
`IsInverseRadius`. -/
theorem exists_isInverseRadius {C : ℝ} (hC : PrincipalizerBound c C) :
    ∃ ρ : ℝ, IsInverseRadius c ρ := by
  obtain ⟨A, hA0, hA⟩ := sec11a_lipschitz c hC
  set ρ : ℝ := 1 / (2 * (A + 1)) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρhalf : ρ ≤ 1 / 2 := by
    rw [hρdef]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρA : ρ * A ≤ 1 / 2 := by
    rw [hρdef, one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have hcoord : ∀ τ : H →+* ℂ,
      (∀ t s : ℂ, ‖t‖ ≤ ρ → ‖s‖ ≤ ρ → archLog c τ t = archLog c τ s → t = s) ∧
      (∀ w : ℂ, ‖w‖ < ρ / 2 → ∃ t, ‖t‖ ≤ ρ ∧ archLog c τ t = w) ∧
      DifferentiableOn ℂ (archExp c ρ τ) (Metric.ball 0 (ρ / 2)) := fun τ ↦
    sec11a_inverse_of_lipschitz (archLog c τ) hρ0 (sec11a_archLog_zero c τ)
      (fun t s ht hs ↦ (hA τ hρhalf t s ht hs).trans
        (mul_le_mul_of_nonneg_right hρA (norm_nonneg _)))
      (fun t ht ↦ (archLog_differentiableOn c hC τ).differentiableAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))))
  refine ⟨ρ, (isInverseRadius_iff c).mpr ⟨hρ0, by linarith, fun z hz ↦ ?_, ?_⟩⟩
  · have hzτ : ∀ τ, ‖z τ‖ < ρ / 2 := fun τ ↦ (norm_le_pi_norm z τ).trans_lt hz
    choose t ht hℓt using fun τ ↦ (hcoord τ).2.1 (z τ) (hzτ τ)
    refine ⟨t, ⟨(pi_norm_le_iff_of_nonneg hρ0.le).mpr ht, funext hℓt⟩, fun T hT ↦ funext fun τ ↦
      (hcoord τ).1 _ _ ((norm_le_pi_norm T τ).trans hT.1) (ht τ)
        ((congrFun hT.2 τ).trans (hℓt τ).symm)⟩
  · intro z hz
    have hz' : ‖z‖ < ρ / 2 := mem_ball_zero_iff.mp hz
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun τ ↦ ?_)
    have hzτ : z τ ∈ Metric.ball (0 : ℂ) (ρ / 2) :=
      mem_ball_zero_iff.mpr ((norm_le_pi_norm z τ).trans_lt hz')
    exact (((hcoord τ).2.2 _ hzτ).differentiableAt (Metric.isOpen_ball.mem_nhds hzτ)).comp z
      (differentiableAt_apply τ z)

/-- Paper: Complete Definition III.3.2.1.6, p. 289. For a radius as in Lemma 11.5, `e(z)` is the solution of
Lemma 11.5: it lies in the closed polydisk of radius `ρ` and `L(e(z)) = z`. -/
theorem archExpVec_spec {ρ : ℝ} (hρ : IsInverseRadius c ρ) {z : (H →+* ℂ) → ℂ}
    (hz : ‖z‖ < ρ / 2) :
    ‖archExpVec c ρ z‖ ≤ ρ ∧ archLogVec c (archExpVec c ρ z) = z := by
  obtain ⟨hρ0, -, hex, -⟩ := (isInverseRadius_iff c).mp hρ
  obtain ⟨T, ⟨hT, hLT⟩, -⟩ := hex z hz
  have hcoord : ∀ τ, ‖archExpVec c ρ z τ‖ ≤ ρ ∧ archLog c τ (archExpVec c ρ z τ) = z τ :=
    fun τ ↦ Classical.epsilon_spec (p := fun t : ℂ ↦ ‖t‖ ≤ ρ ∧ archLog c τ t = z τ)
      ⟨T τ, (norm_le_pi_norm T τ).trans hT, congrFun hLT τ⟩
  exact ⟨(pi_norm_le_iff_of_nonneg hρ0.le).mpr fun τ ↦ (hcoord τ).1,
    funext fun τ ↦ (hcoord τ).2⟩

/-- Paper: Complete Definition III.3.2.1.6, p. 289. The block restriction `e_σ` inverts `L_σ` on the block:
for `‖z‖ < ρ/2` in `V_σ`, `‖e_σ(z)‖ ≤ ρ` and `L_σ(e_σ(z)) = z`. -/
theorem archBlockExp_spec {ρ : ℝ} (hρ : IsInverseRadius c ρ) (σ : F →+* ℂ)
    {z : ComplexEmbedding.Extension H σ → ℂ} (hz : ‖z‖ < ρ / 2) :
    ‖archBlockExp c ρ σ z‖ ≤ ρ ∧ archBlockLog c σ (archBlockExp c ρ σ z) = z := by
  classical
  obtain ⟨hρ0, -, hex, -⟩ := (isInverseRadius_iff c).mp hρ
  set z' : (H →+* ℂ) → ℂ := fun τ ↦
    if h : ComplexEmbedding.LiesOver τ σ then z ⟨τ, h⟩ else 0 with hz'
  have hz'le : ‖z'‖ ≤ ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun τ ↦ ?_
    simp only [hz']
    split_ifs with h
    · exact norm_le_pi_norm z ⟨τ, h⟩
    · simp
  obtain ⟨T, ⟨hT, hLT⟩, -⟩ := hex z' (hz'le.trans_lt hz)
  have hcoord : ∀ τ : ComplexEmbedding.Extension H σ,
      ‖archBlockExp c ρ σ z τ‖ ≤ ρ ∧ archLog c τ.1 (archBlockExp c ρ σ z τ) = z τ := by
    intro τ
    have hzτ : z' τ.1 = z τ := dite_eq_left τ.2
    exact Classical.epsilon_spec (p := fun t : ℂ ↦ ‖t‖ ≤ ρ ∧ archLog c τ.1 t = z τ)
      ⟨T τ.1, (norm_le_pi_norm T τ.1).trans hT, (congrFun hLT τ.1).trans hzτ⟩
  exact ⟨(pi_norm_le_iff_of_nonneg hρ0.le).mpr fun τ ↦ (hcoord τ).1,
    funext fun τ ↦ (hcoord τ).2⟩

end Blocks

section RationalInverseWitness

/-- Paper: Complete Lemma III.3.2.1.5, p. 289; joint non-vacuity witness. Over `F = H = ℚ` with `π_p = p`,
the bound (11.1.2) and a radius as in Lemma 11.5 exist together. -/
theorem rational_isInverseRadius :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (ρ : ℝ),
      PrincipalizerBound c 1 ∧ IsInverseRadius c ρ := by
  obtain ⟨g, c, -, hC⟩ := rational_principalizerBound
  obtain ⟨ρ, hρ⟩ := exists_isInverseRadius c hC
  exact ⟨g, c, ρ, hC, hρ⟩

end RationalInverseWitness

end Masullo.ADIII
