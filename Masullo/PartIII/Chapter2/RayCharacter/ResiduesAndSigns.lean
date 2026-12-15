module

public import Masullo.PartIII.Chapter2.PointField.Interfaces
import Masullo.PartIII.Chapter2.RayCharacter.ResiduesAndSigns_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §5.1, pp. 18–19. Residues and signs, the signed ray principal
subgroup and ray class group of a modulus (I, S) of F, the map δ_{I,S}, the exact
sequence (5.1.4), the isomorphism (5.1.5), and Example 5.1.1 (TeX lines 1697–1806). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section PrimeToLevelHelpers

variable {F : Type*} [Field F] [NumberField F] (I : (Ideal (𝓞 F))⁰)

/-- The principal ideal of a nonzero integer is a nonzero ideal. -/
private theorem sec5a_span_mem {x : 𝓞 F} (hx0 : x ≠ 0) :
    Ideal.span {x} ∈ (Ideal (𝓞 F))⁰ :=
  mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

/-- An integer which is a unit modulo `I` generates an ideal coprime to `I`. -/
private theorem sec5a_isCoprime_span_of_isUnit {x : 𝓞 F}
    (hxu : IsUnit (Ideal.Quotient.mk I.val x)) : IsCoprime (Ideal.span {x}) I.val := by
  obtain ⟨y', hy'⟩ := hxu.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq] at hy'
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have h1 : (1 : 𝓞 F) = x * y - (x * y - 1) := by ring
  rw [h1]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right y _
    (Ideal.mem_span_singleton_self x))) (Ideal.mem_sup_right hy')

/-- A nonzero integer unit modulo `I` gives an integral ideal coprime to `I`. -/
private theorem sec5a_mk0_mem_idealsPrimeToLevel {x : 𝓞 F} (hx0 : x ≠ 0)
    (hxu : IsUnit (Ideal.Quotient.mk I.val x)) :
    FractionalIdeal.mk0 F ⟨Ideal.span {x}, sec5a_span_mem hx0⟩ ∈ idealsPrimeToLevel I :=
  Subgroup.subset_closure ⟨⟨Ideal.span {x}, sec5a_span_mem hx0⟩,
    sec5a_isCoprime_span_of_isUnit I hxu, rfl⟩

/-- If `x = a d` with `x, d` nonzero integers which are units modulo `I`, then the principal
ideal `(a)` is prime to `I`. -/
private theorem sec5a_toPrincipalIdeal_mem (a : Fˣ) {x d : 𝓞 F} (hd0 : d ≠ 0)
    (hx : (x : F) = (a : F) * d) (hxu : IsUnit (Ideal.Quotient.mk I.val x))
    (hdu : IsUnit (Ideal.Quotient.mk I.val d)) :
    toPrincipalIdeal (𝓞 F) F a ∈ idealsPrimeToLevel I := by
  have hx0 : x ≠ 0 := by
    intro h0
    have h0' : ((x : 𝓞 F) : F) = 0 := by rw [h0]; rfl
    rw [h0'] at hx
    exact mul_ne_zero a.ne_zero (by exact_mod_cast hd0) hx.symm
  have hX := sec5a_mk0_mem_idealsPrimeToLevel I hx0 hxu
  have hD := sec5a_mk0_mem_idealsPrimeToLevel I hd0 hdu
  have key : toPrincipalIdeal (𝓞 F) F a * FractionalIdeal.mk0 F ⟨Ideal.span {d},
      sec5a_span_mem hd0⟩ = FractionalIdeal.mk0 F ⟨Ideal.span {x}, sec5a_span_mem hx0⟩ := by
    apply Units.ext
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, hx]
  rw [eq_mul_inv_of_mul_eq key]
  exact mul_mem hX (inv_mem hD)

end PrimeToLevelHelpers

section SignHelpers

variable {F : Type*} [Field F] [NumberField F] (S : Set {τ : InfinitePlace F // τ.IsReal})

private theorem sec5a_exists_approx (t : InfinitePlace F → F) :
    ∃ y : F, ∀ w : InfinitePlace F, w (y - t w) < 1 := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (InfinitePlace.denseRange_algebraMap_pi F)
    (fun w ↦ WithAbs.toAbs _ (t w)) 1 one_pos
  refine ⟨y, fun w ↦ ?_⟩
  rw [dist_pi_lt_iff one_pos] at hy
  have := hy w
  rw [dist_comm, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, Pi.algebraMap_apply,
    WithAbs.algebraMap_right_apply, WithAbs.ofAbs_sub, WithAbs.ofAbs_toAbs, WithAbs.ofAbs_toAbs,
    Algebra.algebraMap_self_apply] at this
  exact this

private theorem sec5a_signType_unit (u : SignTypeˣ) : (u : SignType) = 1 ∨ (u : SignType) = -1 := by
  rcases h : (u : SignType) with _ | _ | _
  · exact absurd h u.ne_zero
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem sec5a_sign_of_abs_sub_lt {r : ℝ} {u : SignTypeˣ} (h : |r - ((u : SignType) : ℝ)| < 1) :
    SignType.sign r = u := by
  rcases sec5a_signType_unit u with hu | hu <;> rw [hu] at h ⊢
  · rw [SignType.coe_one] at h
    exact sign_pos (by linarith [(abs_lt.mp h).1])
  · rw [SignType.coe_neg_one] at h
    exact sign_neg (by linarith [(abs_lt.mp h).2])

private theorem sec5a_exists_integral_signs (s : S → SignTypeˣ) :
    ∃ p : 𝓞 F, (p : F) ≠ 0 ∧
      ∀ τ : S, SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property (p : F)) = s τ := by
  classical
  let t : InfinitePlace F → F := fun w ↦
    if h : ∃ hr : w.IsReal, (⟨w, hr⟩ : {τ : InfinitePlace F // τ.IsReal}) ∈ S then
      (((s ⟨⟨w, h.1⟩, h.2⟩ : SignTypeˣ) : SignType) : F) else 1
  obtain ⟨y, hy⟩ := sec5a_exists_approx t
  have hyS : ∀ τ : S, SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property y) = s τ := by
    intro τ
    have h := hy τ.val.val
    have ht : t τ.val.val = (((s τ : SignTypeˣ) : SignType) : F) := by
      simp only [t]
      split_ifs with hτ
      · rfl
      · exact absurd ⟨τ.val.property, τ.property⟩ hτ
    rw [ht, ← InfinitePlace.norm_embedding_of_isReal τ.val.property, map_sub, SignType.map_cast,
      Real.norm_eq_abs] at h
    exact sec5a_sign_of_abs_sub_lt h
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := hy w
    have ht : t w = 1 ∨ t w = -1 := by
      simp only [t]
      split_ifs
      · rcases sec5a_signType_unit (s ⟨⟨w, _⟩, _⟩) with hu | hu <;> rw [hu]
        · exact Or.inl SignType.coe_one
        · exact Or.inr SignType.coe_neg_one
      · exact Or.inl rfl
    rcases ht with ht | ht <;> rw [ht, ← InfinitePlace.norm_embedding_eq] at h <;> simp at h
  obtain ⟨n, hn0, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic y)).exists_integral_multiple
  let q : 𝓞 F := ⟨n • y, hn⟩
  have hq : (q : F) = (n : F) * y := by rw [← zsmul_eq_mul]; rfl
  have hnq : (((n : 𝓞 F) * q : 𝓞 F) : F) = (n : F) * ((n : F) * y) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap,
      hq]
  refine ⟨(n : 𝓞 F) * q, ?_, fun τ ↦ ?_⟩
  · rw [hnq]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn0) (mul_ne_zero (Int.cast_ne_zero.mpr hn0) hy0)
  · have hpos : (0 : ℝ) < ((n * n : ℤ) : ℝ) := by exact_mod_cast mul_self_pos.mpr hn0
    rw [hnq, ← mul_assoc, ← Int.cast_mul, map_mul (InfinitePlace.embedding_of_isReal τ.val.property),
      map_intCast, sign_mul, sign_pos hpos, one_mul, hyS τ]

private theorem sec5a_modulusSigns_coe (z : Fˣ) (τ : S) :
    ((modulusSigns S z τ : SignTypeˣ) : SignType) =
      SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property (z : F)) := rfl

private theorem sec5a_sign_add_of_abs_lt {r q : ℝ} (h : |r| < |q|) :
    SignType.sign (r + q) = SignType.sign q := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · rw [sign_neg hq, sign_neg]
    rw [abs_of_neg hq] at h
    linarith [le_abs_self r]
  · rw [hq, abs_zero] at h
    exact absurd h (not_lt.mpr (abs_nonneg r))
  · rw [sign_pos hq, sign_pos]
    rw [abs_of_pos hq] at h
    linarith [neg_abs_le r]

end SignHelpers

section ResiduesSigns

variable {F : Type*} [Field F] [NumberField F]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ
local notation "Support" => {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val}

/-- Paper: Complete Definition III.2.3.1.1, p. 259. The local ideal 𝔭_v^{m_v} 𝒪_{F_v} of the
completed integers, where m_v is the exponent of 𝔭_v in I. -/
@[expose] def localLevelIdeal (v : HeightOneSpectrum (𝓞 F)) :
    Ideal (v.adicCompletionIntegers F) :=
  (v.asIdeal ^ multiplicity v.asIdeal I.val).map
    (algebraMap (𝓞 F) (v.adicCompletionIntegers F))

section LocalHelpers

/-- The exponent `m_v` of `v` in `I`. -/
private theorem sec5a_le_pow (v : HeightOneSpectrum (𝓞 F)) :
    I.val ≤ v.asIdeal ^ multiplicity v.asIdeal I.val :=
  Ideal.le_of_dvd (pow_multiplicity_dvd _ _)

/-- The primes dividing `I` form a finite set. -/
private theorem sec5a_finite_support : Finite Support :=
  (Ideal.finite_factors (nonZeroDivisors.ne_zero I.property)).to_subtype

/-- The prime powers `v ^ m_v` for distinct `v ∣ I` are pairwise coprime. -/
private theorem sec5a_pairwise_coprime :
    Pairwise (Function.onFun IsCoprime
      fun v : Support ↦ v.val.asIdeal ^ multiplicity v.val.asIdeal I.val) := by
  intro v w hvw
  refine IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne v.val.isMaximal w.val.isMaximal fun h ↦ hvw ?_))
  exact Subtype.ext (HeightOneSpectrum.ext h)

/-- `I` is the intersection of the prime powers `v ^ m_v` exactly dividing it. -/
private theorem sec5a_iInf_eq :
    ⨅ v : Support, v.val.asIdeal ^ multiplicity v.val.asIdeal I.val = I.val := by
  classical
  have : Fintype Support := @Fintype.ofFinite _ (sec5a_finite_support I)
  have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  refine le_antisymm ?_ (le_iInf fun v ↦ sec5a_le_pow I v.val)
  have hpair := sec5a_pairwise_coprime I
  have hprod : ∏ v ∈ (Finset.univ : Finset Support),
      v.val.asIdeal ^ multiplicity v.val.asIdeal I.val =
      ⨅ v ∈ (Finset.univ : Finset Support), v.val.asIdeal ^ multiplicity v.val.asIdeal I.val :=
    Ideal.prod_eq_iInf_of_pairwise_isCoprime fun v _ w _ h ↦ hpair h
  simp only [Finset.mem_univ, iInf_true] at hprod
  rw [← hprod]
  obtain ⟨K, hK⟩ := Finset.prod_dvd_of_coprime (fun v _ w _ h ↦ hpair h)
    (fun v _ ↦ pow_multiplicity_dvd v.val.asIdeal I.val) (t := Finset.univ) (z := I.val)
  by_cases hKt : K = ⊤
  · rw [hKt, Ideal.mul_top] at hK
    exact hK.ge
  · exfalso
    obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal K hKt
    have hIM : I.val ≤ M := hK.le.trans (Ideal.mul_le_right.trans hKM)
    have hM0 : M ≠ ⊥ := fun h ↦ hI0 (by rw [Ideal.zero_eq_bot, eq_bot_iff, ← h]; exact hIM)
    let w : Support := ⟨⟨M, hM.isPrime, hM0⟩, Ideal.dvd_iff_le.mpr hIM⟩
    have hdvd : w.val.asIdeal ^ (multiplicity w.val.asIdeal I.val + 1) ∣ I.val := by
      rw [pow_succ]
      exact (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ w))
        (Ideal.dvd_iff_le.mpr hKM)).trans (dvd_of_eq hK.symm)
    exact (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.val.ne_bot w.val.isPrime)
      hI0).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) hdvd

/-- The local level ideal is the `m_v`-th power of the maximal ideal. -/
private theorem sec5a_localLevelIdeal_eq (v : HeightOneSpectrum (𝓞 F)) :
    localLevelIdeal I v =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ multiplicity v.asIdeal I.val :=
  (Ideal.map_pow _ _ _).trans (by rw [HeightOneSpectrum.map_asIdeal_adicCompletionIntegers])

/-- The local level ideal contracts to `v ^ m_v`. -/
private theorem sec5a_comap_localLevelIdeal (v : HeightOneSpectrum (𝓞 F)) :
    (localLevelIdeal I v).comap (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) =
      v.asIdeal ^ multiplicity v.asIdeal I.val := by
  rw [sec5a_localLevelIdeal_eq, ← Ideal.under_def,
    HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers]

/-- Reduction `𝓞_F / v ^ m_v → 𝒪_v / 𝔭_v ^ m_v 𝒪_v` is bijective. -/
private theorem sec5a_localQuot_bijective (v : HeightOneSpectrum (𝓞 F)) :
    Function.Bijective (Ideal.quotientMap (localLevelIdeal I v)
      (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' (sec5a_comap_localLevelIdeal I v).le, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_algebraMap_sub_mem_maximalIdeal_pow v x
    (multiplicity v.asIdeal I.val)
  rw [← sec5a_localLevelIdeal_eq] at ha
  exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.mpr ha⟩

/-- Integers map compatibly into the completion and its ring of integers. -/
private theorem sec5a_coe_algebraMap (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) r : v.adicCompletionIntegers F) :
      v.adicCompletion F) = algebraMap F (v.adicCompletion F) (r : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
    ValuationSubring.algebraMap_apply]

/-- An integer which is a unit modulo `I` lies outside every prime dividing `I`. -/
private theorem sec5a_notMem_of_isUnit {d : 𝓞 F} (hdu : IsUnit (Ideal.Quotient.mk I.val d))
    (v : Support) : d ∉ v.val.asIdeal := by
  intro hd
  have h := Ideal.isCoprime_iff_sup_eq.mp (sec5a_isCoprime_span_of_isUnit I hdu)
  refine v.val.isPrime.ne_top (top_le_iff.mp (h ▸ sup_le ?_ (Ideal.le_of_dvd v.property)))
  exact (Ideal.span_singleton_le_iff_mem _).mpr hd

end LocalHelpers

/-- Paper: Complete Definition III.2.3.1.1, (III.2.3.1.1), p. 259. The residue units U_I = (A/I)^× are
the product over v ∣ I of the local residue units (𝒪_{F_v}/𝔭_v^{m_v}𝒪_{F_v})^×,
compatibly with reduction of integers. At I = (1) the product is empty. -/
theorem residueUnits_localProduct :
    ∃ e : Resˣ ≃* ((v : Support) → (v.val.adicCompletionIntegers F ⧸ localLevelIdeal I v.val)ˣ),
      ∀ (u : Resˣ) (x : 𝓞 F), Ideal.Quotient.mk I.val x = u → ∀ v : Support,
        ((e u v : (v.val.adicCompletionIntegers F ⧸ localLevelIdeal I v.val)) =
          Ideal.Quotient.mk _ (algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) x)) := by
  have := sec5a_finite_support I
  let Ψ₀ : Res ≃+* ((v : Support) → 𝓞 F ⧸ v.val.asIdeal ^ multiplicity v.val.asIdeal I.val) :=
    (Ideal.quotEquivOfEq (sec5a_iInf_eq I).symm).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (sec5a_pairwise_coprime I))
  let Ψ₁ : (v : Support) → (𝓞 F ⧸ v.val.asIdeal ^ multiplicity v.val.asIdeal I.val) ≃+*
      (v.val.adicCompletionIntegers F ⧸ localLevelIdeal I v.val) := fun v ↦
    RingEquiv.ofBijective _ (sec5a_localQuot_bijective I v.val)
  let Ψ := Ψ₀.trans (RingEquiv.piCongrRight Ψ₁)
  refine ⟨(Units.mapEquiv Ψ.toMulEquiv).trans MulEquiv.piUnits, fun u x hx v ↦ ?_⟩
  have h : ((((Units.mapEquiv Ψ.toMulEquiv).trans MulEquiv.piUnits) u v :
      (v.val.adicCompletionIntegers F ⧸ localLevelIdeal I v.val)ˣ) :
      v.val.adicCompletionIntegers F ⧸ localLevelIdeal I v.val) = Ψ (u : Res) v := rfl
  rw [h, ← hx]
  rfl

/-- Paper: Complete Definition III.2.3.1.1, p. 259. An element a ∈ F^× is a unit at every v ∣ I with
residue ā = b, and sgn_S(a) = s. The residue is read from a fraction a = x/d whose
denominator d is invertible modulo I, as ā = x̄ d̄⁻¹. At I = (1) every a has the
unique residue, and at S = ∅ the sign tuple is empty. -/
@[expose] def HasSignedResidue (a : Fˣ) (b : Resˣ) (s : Signs) : Prop :=
  (∃ x d : 𝓞 F, d ≠ 0 ∧ IsUnit (Ideal.Quotient.mk I.val d) ∧ (x : F) = (a : F) * d ∧
      Ideal.Quotient.mk I.val x = (b : Res) * Ideal.Quotient.mk I.val d) ∧
    modulusSigns S a = s

/-- Paper: Complete Definition III.2.3.1.1, p. 259. The residue and signs of an element, when
defined, are unique. -/
theorem hasSignedResidue_unique {a : Fˣ} {b b' : Resˣ} {s s' : Signs}
    (h : HasSignedResidue I S a b s) (h' : HasSignedResidue I S a b' s') : b = b' ∧ s = s' := by
  obtain ⟨⟨x, d, -, hdu, hx, hxb⟩, hs⟩ := h
  obtain ⟨⟨x', d', -, hdu', hx', hxb'⟩, hs'⟩ := h'
  refine ⟨?_, hs.symm.trans hs'⟩
  have h𝓞 : x * d' = x' * d := RingOfIntegers.coe_injective (by
    simp only [map_mul, hx, hx']
    ring)
  have hq := congrArg (Ideal.Quotient.mk I.val) h𝓞
  rw [map_mul, map_mul, hxb, hxb'] at hq
  refine Units.ext ((hdu.mul hdu').mul_right_cancel ?_)
  linear_combination hq

/-- Paper: Complete Definition III.2.3.1.1, p. 259. Non-vacuity: the element 1 has residue 1 and
all signs positive. -/
theorem hasSignedResidue_one : HasSignedResidue I S 1 1 1 := by
  refine ⟨⟨1, 1, one_ne_zero, by simp, by simp, by simp⟩, map_one _⟩

/-- Paper: Complete Definition III.2.3.1.2, (III.2.3.1.2), p. 259. The global congruence used by
`IsRayPrincipal` is the printed local condition a ∈ 1 + 𝔭_v^{m_v} 𝒪_{F_v} at
every v ∣ I. -/
theorem rayCongruence_iff_local (z : Fˣ) :
    (∃ b d : 𝓞 F, d ≠ 0 ∧ IsUnit (Ideal.Quotient.mk I.val d) ∧
        (b : F) = (z : F) * (d : F) ∧ b - d ∈ I.val) ↔
      ∀ v : Support, ∃ y : v.val.adicCompletionIntegers F,
        (y : v.val.adicCompletion F) = algebraMap F (v.val.adicCompletion F) z ∧
          y - 1 ∈ localLevelIdeal I v.val := by
  constructor
  · rintro ⟨b, d, hd0, hdu, hb, hbd⟩ v
    have hu := (HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) v.val d).mpr
      (sec5a_notMem_of_isUnit I hdu v)
    have hD0 : ((algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) d :
        v.val.adicCompletionIntegers F) : v.val.adicCompletion F) ≠ 0 := by
      rw [sec5a_coe_algebraMap, Ne, map_eq_zero_iff _ (algebraMap F _).injective]
      exact_mod_cast hd0
    have hcoeB : ((algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) b :
        v.val.adicCompletionIntegers F) : v.val.adicCompletion F) =
        algebraMap F _ (z : F) * ((algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) d :
          v.val.adicCompletionIntegers F) : v.val.adicCompletion F) := by
      rw [sec5a_coe_algebraMap, sec5a_coe_algebraMap, hb, map_mul]
    refine ⟨algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) b * ↑hu.unit⁻¹, ?_, ?_⟩
    · have hBD : algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) b * ↑hu.unit⁻¹ *
          algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) d =
          algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) b := by
        rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
      have hK := congrArg (fun t : v.val.adicCompletionIntegers F ↦ (t : v.val.adicCompletion F))
        hBD
      rw [MulMemClass.coe_mul, hcoeB] at hK
      exact mul_right_cancel₀ hD0 hK
    · have : algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) b * ↑hu.unit⁻¹ - 1 =
          algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) (b - d) * ↑hu.unit⁻¹ := by
        rw [map_sub, sub_mul, IsUnit.mul_val_inv]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (sec5a_le_pow I v.val hbd))
  · intro h
    choose y hy hy1 using h
    have hval : ∀ v : Support, v.val.valuation F (z : F) ≤ 1 := fun v ↦
      (HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff v.val (z : F)).mp
        (hy v ▸ (y v).property)
    choose n s hs using fun v : Support ↦
      v.val.exists_primeCompl_mul_eq_of_integer (z : F) (hval v)
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (𝓞 F)⁰ (z : F)
    let D : Ideal (𝓞 F) := Submodule.comap
      ((LinearMap.mulLeft (𝓞 F) (z : F)).comp (Algebra.linearMap (𝓞 F) F)) 1
    have hmemD : ∀ d : 𝓞 F, d ∈ D ↔
        ∃ x : 𝓞 F, algebraMap (𝓞 F) F x = (z : F) * algebraMap (𝓞 F) F d :=
      fun d ↦ Submodule.mem_one
    have hDI : D ⊔ I.val = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      have hIM : I.val ≤ M := le_sup_right.trans hle
      have hM0 : M ≠ ⊥ := fun h0 ↦ nonZeroDivisors.ne_zero I.property
        (by rw [Ideal.zero_eq_bot, eq_bot_iff, ← h0]; exact hIM)
      let w : Support := ⟨⟨M, hM.isPrime, hM0⟩, Ideal.dvd_iff_le.mpr hIM⟩
      exact Ideal.mem_primeCompl_iff.mp (s w).property
        (le_sup_left.trans hle ((hmemD _).mpr ⟨n w, (hs w).symm⟩))
    by_cases hItop : I.val = ⊤
    · refine ⟨p, q, nonZeroDivisors.ne_zero q.property, ?_, ?_, ?_⟩
      · have := Ideal.Quotient.subsingleton_iff.mpr hItop
        exact isUnit_of_subsingleton _
      · rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← hpq]
      · rw [hItop]
        exact Submodule.mem_top
    · obtain ⟨d, hdD, i, hi, hdi⟩ :=
        Submodule.mem_sup.mp (hDI ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ D ⊔ I.val)
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [zero_add] at hdi
        exact hItop ((Ideal.eq_top_iff_one _).mpr (hdi ▸ hi))
      have hdu : Ideal.Quotient.mk I.val d = 1 := by
        rw [← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, ← hdi]
        have : d - (d + i) = -i := by ring
        rw [this]
        exact I.val.neg_mem hi
      obtain ⟨x, hx⟩ := (hmemD d).mp hdD
      refine ⟨x, d, hd0, hdu ▸ isUnit_one, ?_, ?_⟩
      · rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, hx]
      · rw [← sec5a_iInf_eq I, Submodule.mem_iInf]
        intro v
        rw [← sec5a_comap_localLevelIdeal I v.val, Ideal.mem_comap, map_sub]
        have hxy : algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) x =
            y v * algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) d := by
          apply Subtype.ext
          rw [MulMemClass.coe_mul, sec5a_coe_algebraMap, sec5a_coe_algebraMap, hy v,
            RingOfIntegers.coe_eq_algebraMap, hx, map_mul, ← RingOfIntegers.coe_eq_algebraMap]
        rw [hxy, ← sub_one_mul]
        exact Ideal.mul_mem_right _ _ (hy1 v)

/-- Paper: Complete Definition III.2.3.1.2, p. 259. The unit ideal is ray principal. -/
theorem isRayPrincipal_one : IsRayPrincipal I S 1 := by
  refine ⟨1, map_one _, fun τ _ ↦ by simp, 1, 1, one_ne_zero, by simp, by simp, by simp⟩

/-- Paper: Complete Definition III.2.3.1.2, p. 259. Ray-principal ideals are closed under products. -/
theorem isRayPrincipal_mul {a b : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ha : IsRayPrincipal I S a)
    (hb : IsRayPrincipal I S b) : IsRayPrincipal I S (a * b) := by
  obtain ⟨z, rfl, hzS, x, d, hd0, hdu, hx, hxd⟩ := ha
  obtain ⟨z', rfl, hzS', x', d', hd0', hdu', hx', hxd'⟩ := hb
  refine ⟨z * z', map_mul _ _ _, fun τ hτ ↦ ?_, x * x', d * d', mul_ne_zero hd0 hd0', ?_, ?_, ?_⟩
  · rw [Units.val_mul, map_mul]
    exact mul_pos (hzS τ hτ) (hzS' τ hτ)
  · rw [map_mul]
    exact hdu.mul hdu'
  · simp only [map_mul, hx, hx', Units.val_mul]
    ring
  · have : x * x' - d * d' = x * (x' - d') + d' * (x - d) := by ring
    rw [this]
    exact I.val.add_mem (I.val.mul_mem_left _ hxd') (I.val.mul_mem_left _ hxd)

/-- Paper: Complete Definition III.2.3.1.2, p. 259. Ray-principal ideals are closed under inverses. -/
theorem isRayPrincipal_inv {a : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ha : IsRayPrincipal I S a) :
    IsRayPrincipal I S a⁻¹ := by
  obtain ⟨z, rfl, hzS, b, d, hd0, hdu, hb, hbd⟩ := ha
  have hb0 : b ≠ 0 := by
    intro h0
    have h0' : ((b : 𝓞 F) : F) = 0 := by rw [h0]; rfl
    rw [h0'] at hb
    exact mul_ne_zero z.ne_zero (by exact_mod_cast hd0) hb.symm
  refine ⟨z⁻¹, map_inv _ _, fun τ hτ ↦ ?_, d, b, hb0, ?_, ?_, ?_⟩
  · rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (hzS τ hτ)
  · rwa [Ideal.Quotient.eq.mpr hbd]
  · rw [hb, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ z.ne_zero, one_mul]
  · rw [← neg_sub]
    exact I.val.neg_mem hbd

/-- Paper: Complete Definition III.2.3.1.2, p. 259. Every ray-principal ideal is prime to I, so
𝒫^1_{I,S} is a subgroup of 𝓘(I). -/
theorem IsRayPrincipal.mem_idealsPrimeToLevel {a : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (ha : IsRayPrincipal I S a) : a ∈ idealsPrimeToLevel I := by
  obtain ⟨z, rfl, -, x, d, hd0, hdu, hx, hxd⟩ := ha
  refine sec5a_toPrincipalIdeal_mem I z hd0 hx ?_ hdu
  rwa [Ideal.Quotient.eq.mpr hxd]

/-- Paper: Complete Definition III.2.3.1.2, (III.2.3.1.2), p. 259. The signed ray principal subgroup
𝒫^1_{I,S} of the group 𝓘(I) of fractional ideals prime to I. -/
@[expose] def rayPrincipalSubgroup : Subgroup (idealsPrimeToLevel I) where
  carrier := {a | IsRayPrincipal I S a.val}
  one_mem' := isRayPrincipal_one I S
  mul_mem' ha hb := isRayPrincipal_mul I S ha hb
  inv_mem' ha := isRayPrincipal_inv I S ha

/-- Paper: Complete Definition III.2.3.1.2, p. 259. Membership in 𝒫^1_{I,S} is ray principality. -/
theorem mem_rayPrincipalSubgroup_iff (a : idealsPrimeToLevel I) :
    a ∈ rayPrincipalSubgroup I S ↔ IsRayPrincipal I S a.val :=
  Iff.rfl

/-- Paper: Complete Definition III.2.3.1.2, p. 259. The ray ideal class group
Cl_{I,S}(F) = 𝓘(I)/𝒫^1_{I,S}. -/
@[expose] def RayClassGroup : Type _ := idealsPrimeToLevel I ⧸ rayPrincipalSubgroup I S

/-- Paper: Complete Definition III.2.3.1.2, p. 259. The group structure on Cl_{I,S}(F). -/
instance instCommGroupRayClassGroupSec5 : CommGroup (RayClassGroup I S) :=
  inferInstanceAs (CommGroup (idealsPrimeToLevel I ⧸ rayPrincipalSubgroup I S))

/-- Paper: Complete Definition III.2.3.1.2, p. 259. The class [𝔞]_{I,S} of an ideal prime to I. -/
@[expose] def RayClassGroup.mk : idealsPrimeToLevel I →* RayClassGroup I S :=
  QuotientGroup.mk' (rayPrincipalSubgroup I S)

/-- Paper: Complete Definition III.2.3.1.2, p. 259. Every ray class is the class of an ideal prime to I. -/
theorem RayClassGroup.mk_surjective : Function.Surjective (RayClassGroup.mk I S) :=
  QuotientGroup.mk'_surjective _

/-- Paper: Complete Definition III.2.3.1.2, p. 259. An ideal has trivial ray class exactly when it lies in 𝒫^1_{I,S}. -/
theorem RayClassGroup.mk_eq_one_iff (a : idealsPrimeToLevel I) :
    RayClassGroup.mk I S a = 1 ↔ IsRayPrincipal I S a.val :=
  QuotientGroup.eq_one_iff a

variable {I S} in
/-- Paper: Complete Lemma III.2.3.1.3, p. 259. An element with a residue at I generates an ideal
prime to I. -/
theorem HasSignedResidue.mem_idealsPrimeToLevel {a : Fˣ} {b : Resˣ} {s : Signs}
    (h : HasSignedResidue I S a b s) : toPrincipalIdeal (𝓞 F) F a ∈ idealsPrimeToLevel I := by
  obtain ⟨⟨x, d, hd0, hdu, hx, hxb⟩, -⟩ := h
  exact sec5a_toPrincipalIdeal_mem I a hd0 hx (hxb ▸ b.isUnit.mul hdu) hdu

/-- Paper: Complete Lemma III.2.3.1.3, proof, p. 259. Weak approximation realizes every residue
and sign tuple by an element of F^×. -/
theorem exists_hasSignedResidue (b : Resˣ) (s : Signs) : ∃ a : Fˣ, HasSignedResidue I S a b s := by
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective (b : 𝓞 F ⧸ I.val)
  obtain ⟨p, hp0, hpS⟩ := sec5a_exists_integral_signs S s
  have hNI : (Ideal.absNorm I.val : 𝓞 F) ∈ I.val := Ideal.absNorm_mem _
  have hN0 : Ideal.absNorm I.val ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, ← Ideal.zero_eq_bot]
    exact nonZeroDivisors.ne_zero I.property
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ w : InfinitePlace F, w (x0 : F) / w (p : F))
  set k : ℕ := M * Ideal.absNorm I.val with hk
  have hkM : (M : ℝ) ≤ k := by
    rw [hk, Nat.cast_mul]
    exact le_mul_of_one_le_right (Nat.cast_nonneg M) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0)
  set q : F := (k : F) * (p : F) with hq
  have hbig : ∀ w : InfinitePlace F, w (x0 : F) < w q := by
    intro w
    have hwp : 0 < w (p : F) := InfinitePlace.pos_iff.mpr hp0
    have h1 : w (x0 : F) / w (p : F) ≤ ∑ w : InfinitePlace F, w (x0 : F) / w (p : F) :=
      Finset.single_le_sum (f := fun w : InfinitePlace F ↦ w (x0 : F) / w (p : F))
        (fun w _ ↦ div_nonneg (by positivity) (by positivity)) (Finset.mem_univ w)
    have h2 : w q = k * w (p : F) := by
      rw [hq, ← InfinitePlace.norm_embedding_eq, map_mul, map_natCast, norm_mul,
        Complex.norm_natCast, InfinitePlace.norm_embedding_eq]
    rw [h2, ← div_lt_iff₀ hwp]
    linarith
  have hkpos : (0 : ℝ) < k := by
    have h0 : (0 : ℝ) ≤ ∑ w : InfinitePlace F, w (x0 : F) / w (p : F) :=
      Finset.sum_nonneg fun w _ ↦ div_nonneg (by positivity) (by positivity)
    linarith
  have hkI : (k : 𝓞 F) ∈ I.val := by
    rw [hk, Nat.cast_mul]
    exact I.val.mul_mem_left _ hNI
  set a : 𝓞 F := x0 + (k : 𝓞 F) * p with ha
  have haF : (a : F) = (x0 : F) + q := by
    rw [ha, hq, RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast,
      ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap]
  have ha0 : (a : F) ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    intro h0
    have hxq : (x0 : F) = -q := by
      rw [haF] at h0
      linear_combination h0
    have hw := hbig w
    rw [hxq, ← InfinitePlace.norm_embedding_eq w (-q), map_neg, norm_neg,
      InfinitePlace.norm_embedding_eq] at hw
    exact lt_irrefl _ hw
  refine ⟨Units.mk0 (a : F) ha0, ⟨a, 1, one_ne_zero, by rw [map_one]; exact isUnit_one,
    by simp, ?_⟩, ?_⟩
  · rw [map_one, mul_one, ha, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hkI, zero_mul,
      add_zero, hx0]
  · funext τ
    apply Units.ext
    have hσ := InfinitePlace.norm_embedding_of_isReal τ.val.property
    have habs : |InfinitePlace.embedding_of_isReal τ.val.property (x0 : F)| <
        |InfinitePlace.embedding_of_isReal τ.val.property q| := by
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, hσ, hσ]
      exact hbig τ.val.val
    rw [sec5a_modulusSigns_coe, Units.val_mk0, haF, map_add, sec5a_sign_add_of_abs_lt habs, hq,
      map_mul (InfinitePlace.embedding_of_isReal τ.val.property), map_natCast, sign_mul,
      sign_pos hkpos, one_mul, hpS τ]

section DeltaHelpers

/-- Signed residues are multiplicative. -/
private theorem sec5a_hsr_mul {a a' : Fˣ} {b b' : Resˣ} {s s' : Signs}
    (h : HasSignedResidue I S a b s) (h' : HasSignedResidue I S a' b' s') :
    HasSignedResidue I S (a * a') (b * b') (s * s') := by
  obtain ⟨⟨x, d, hd0, hdu, hx, hxb⟩, hs⟩ := h
  obtain ⟨⟨x', d', hd0', hdu', hx', hxb'⟩, hs'⟩ := h'
  refine ⟨⟨x * x', d * d', mul_ne_zero hd0 hd0', by rw [map_mul]; exact hdu.mul hdu', ?_, ?_⟩,
    by rw [map_mul, hs, hs']⟩
  · simp only [map_mul, hx, hx', Units.val_mul]
    ring
  · rw [map_mul, map_mul, hxb, hxb', Units.val_mul]
    ring

/-- Signed residues invert. -/
private theorem sec5a_hsr_inv {a : Fˣ} {b : Resˣ} {s : Signs} (h : HasSignedResidue I S a b s) :
    HasSignedResidue I S a⁻¹ b⁻¹ s⁻¹ := by
  obtain ⟨⟨x, d, hd0, hdu, hx, hxb⟩, hs⟩ := h
  have hx0 : x ≠ 0 := by
    intro h0
    have h0' : ((x : 𝓞 F) : F) = 0 := by rw [h0]; rfl
    rw [h0'] at hx
    exact mul_ne_zero a.ne_zero (by exact_mod_cast hd0) hx.symm
  refine ⟨⟨d, x, hx0, hxb ▸ b.isUnit.mul hdu, ?_, ?_⟩, by rw [map_inv, hs]⟩
  · rw [hx, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ a.ne_zero, one_mul]
  · rw [hxb, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- An element with residue `1` and all signs positive generates a ray-principal ideal. -/
private theorem sec5a_isRayPrincipal_of_hsr {z : Fˣ} (h : HasSignedResidue I S z 1 1) :
    IsRayPrincipal I S (toPrincipalIdeal (𝓞 F) F z) := by
  obtain ⟨⟨x, d, hd0, hdu, hx, hxb⟩, hs⟩ := h
  refine ⟨z, rfl, fun τ hτ ↦ ?_, x, d, hd0, hdu, hx, ?_⟩
  · have h1 := congrArg (fun u : SignTypeˣ ↦ (u : SignType)) (congrFun hs ⟨τ, hτ⟩)
    simp only [sec5a_modulusSigns_coe, Pi.one_apply, Units.val_one] at h1
    exact sign_eq_one_iff.mp h1
  · rw [← Ideal.Quotient.eq, hxb, Units.val_one, one_mul]

/-- A ray-principal generator has residue `1` and all signs positive. -/
private theorem sec5a_hsr_of_isRayPrincipal {z : Fˣ} (hzS : ∀ τ ∈ S,
    0 < InfinitePlace.embedding_of_isReal τ.property z) {x d : 𝓞 F} (hd0 : d ≠ 0)
    (hdu : IsUnit (Ideal.Quotient.mk I.val d)) (hx : (x : F) = (z : F) * (d : F))
    (hxd : x - d ∈ I.val) : HasSignedResidue I S z 1 1 := by
  refine ⟨⟨x, d, hd0, hdu, hx, ?_⟩, ?_⟩
  · rw [Units.val_one, one_mul, Ideal.Quotient.eq]
    exact hxd
  · funext τ
    apply Units.ext
    rw [sec5a_modulusSigns_coe, Pi.one_apply, Units.val_one]
    exact sign_pos (hzS τ.val τ.property)

/-- Two elements with the same residue and signs have the same ray class. -/
private theorem sec5a_mk_eq_of_hsr {a a' : Fˣ} {b : Resˣ} {s : Signs}
    (h : HasSignedResidue I S a b s) (h' : HasSignedResidue I S a' b s) :
    RayClassGroup.mk I S ⟨_, h.mem_idealsPrimeToLevel⟩ =
      RayClassGroup.mk I S ⟨_, h'.mem_idealsPrimeToLevel⟩ := by
  have hq := sec5a_hsr_mul I S (sec5a_hsr_inv I S h) h'
  rw [inv_mul_cancel, inv_mul_cancel] at hq
  have hr := sec5a_isRayPrincipal_of_hsr I S hq
  have hc : (((⟨_, h.mem_idealsPrimeToLevel⟩ : idealsPrimeToLevel I)⁻¹ *
      ⟨_, h'.mem_idealsPrimeToLevel⟩ : idealsPrimeToLevel I) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
      toPrincipalIdeal (𝓞 F) F (a⁻¹ * a') := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  rw [← hc] at hr
  have h1 := (RayClassGroup.mk_eq_one_iff I S _).mpr hr
  rwa [map_mul, map_inv, inv_mul_eq_one] at h1

/-- A global unit has its own residue and signs. -/
private theorem sec5a_hsr_unit (e : (𝓞 F)ˣ) :
    HasSignedResidue I S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e)
      (signedUnitHom I S e).1 (signedUnitHom I S e).2 :=
  ⟨⟨e, 1, one_ne_zero, by rw [map_one]; exact isUnit_one, by simp, by simp [signedUnitHom]⟩, rfl⟩

/-- A global unit generates the unit ideal. -/
private theorem sec5a_toPrincipalIdeal_unit (e : (𝓞 F)ˣ) :
    toPrincipalIdeal (𝓞 F) F (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) = 1 := by
  rw [← map_one (toPrincipalIdeal (𝓞 F) F), toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
    FractionalIdeal.spanSingleton_eq_spanSingleton]
  refine ⟨e⁻¹, ?_⟩
  rw [Units.smul_def, Algebra.smul_def, Units.coe_map, Units.val_one]
  exact (map_mul (algebraMap (𝓞 F) F) _ _).symm.trans (by rw [Units.inv_mul, map_one])

/-- An integer generating an ideal coprime to `I` is a unit modulo `I`. -/
private theorem sec5a_isUnit_of_isCoprime {x : 𝓞 F} (h : IsCoprime (Ideal.span {x}) I.val) :
    IsUnit (Ideal.Quotient.mk I.val x) := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at h
  obtain ⟨u, hu, i, hi, hui⟩ := h
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I.val r, ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, ← hui]
  have : x * r - (r * x + i) = -i := by ring
  rw [this]
  exact I.val.neg_mem hi

/-- Every fractional ideal prime to `I` is a quotient of two integral ideals coprime to `I`. -/
private theorem sec5a_exists_quotient_form {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJ : J ∈ idealsPrimeToLevel I) :
    ∃ A B : (Ideal (𝓞 F))⁰, IsCoprime A.val I.val ∧ IsCoprime B.val I.val ∧
      J = FractionalIdeal.mk0 F A * (FractionalIdeal.mk0 F B)⁻¹ := by
  induction hJ using Subgroup.closure_induction with
  | mem J hJ =>
    obtain ⟨A, hA, rfl⟩ := hJ
    exact ⟨A, 1, hA, isCoprime_one_left, by rw [map_one, inv_one, mul_one]⟩
  | one => exact ⟨1, 1, isCoprime_one_left, isCoprime_one_left, by rw [map_one, inv_one, mul_one]⟩
  | mul J J' _ _ h h' =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    obtain ⟨A', B', hA', hB', rfl⟩ := h'
    refine ⟨A * A', B * B', hA.mul_left hA', hB.mul_left hB', ?_⟩
    rw [map_mul, map_mul, mul_inv]
    ac_rfl
  | inv J _ h =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    exact ⟨B, A, hB, hA, by rw [mul_inv, inv_inv, mul_comm]⟩

/-- A nonzero integral ideal coprime to `I` contains a nonzero element which is a unit
modulo `I`. -/
private theorem sec5a_exists_unit_mem (B : (Ideal (𝓞 F))⁰) (hB : IsCoprime B.val I.val) :
    ∃ d ∈ B.val, d ≠ 0 ∧ IsUnit (Ideal.Quotient.mk I.val d) := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hB
  obtain ⟨d, hd, i, hi, hdi⟩ := hB
  by_cases hd0 : d = 0
  · have hI : I.val = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← hdi, hd0, zero_add]
      exact hi
    obtain ⟨d', hd', hd'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (nonZeroDivisors.ne_zero B.property : B.val ≠ ⊥)
    have : Subsingleton (𝓞 F ⧸ I.val) := Ideal.Quotient.subsingleton_iff.mpr hI
    exact ⟨d', hd', hd'0, isUnit_of_subsingleton _⟩
  · refine ⟨d, hd, hd0, isUnit_iff_exists_inv.mpr ⟨1, ?_⟩⟩
    rw [mul_one, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, ← hdi]
    have : d - (d + i) = -i := by ring
    rw [this]
    exact I.val.neg_mem hi

/-- An element generating an ideal prime to `I` is a quotient of two integers which are
units modulo `I`. -/
private theorem sec5a_exists_fraction (a : Fˣ)
    (ha : toPrincipalIdeal (𝓞 F) F a ∈ idealsPrimeToLevel I) :
    ∃ x d : 𝓞 F, d ≠ 0 ∧ IsUnit (Ideal.Quotient.mk I.val d) ∧
      IsUnit (Ideal.Quotient.mk I.val x) ∧ (x : F) = (a : F) * d := by
  obtain ⟨A, B, hA, hB, hAB⟩ := sec5a_exists_quotient_form I ha
  have hAB' : FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (B.val : FractionalIdeal (𝓞 F)⁰ F) =
      (A.val : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← coe_toPrincipalIdeal, ← FractionalIdeal.coe_mk0 F B, ← FractionalIdeal.coe_mk0 F A,
      ← Units.val_mul, hAB, inv_mul_cancel_right]
  obtain ⟨d, hdB, hd0, hdu⟩ := sec5a_exists_unit_mem I B hB
  have hmem : (a : F) * algebraMap (𝓞 F) F d ∈ (A.val : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← hAB']
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨d, hdB, rfl⟩)
  obtain ⟨x, hxA, hx⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hdB)
  have hxAK : Ideal.span {x} = A.val * K := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    simp only
    rw [FractionalIdeal.coeIdeal_mul, ← hAB', FractionalIdeal.coeIdeal_span_singleton, hx,
      map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), mul_assoc,
      ← FractionalIdeal.coeIdeal_mul, ← hK, FractionalIdeal.coeIdeal_span_singleton]
  have hKI : IsCoprime K I.val := by
    have h1 := sec5a_isCoprime_span_of_isUnit I hdu
    rw [Ideal.isCoprime_iff_sup_eq] at h1 ⊢
    exact top_le_iff.mp (h1 ▸ sup_le_sup_right (hK ▸ Ideal.mul_le_right) _)
  refine ⟨x, d, hd0, hdu, sec5a_isUnit_of_isCoprime I (hxAK ▸ hA.mul_left hKI), ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, hx, RingOfIntegers.coe_eq_algebraMap]

/-- Principal ideals have trivial ideal class. -/
private theorem sec5a_classGroup_mk_toPrincipalIdeal (z : Fˣ) :
    ClassGroup.mk F (toPrincipalIdeal (𝓞 F) F z) = 1 :=
  ClassGroup.mk_eq_one_iff.mpr ⟨⟨(z : F), by
    rw [coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]⟩⟩

/-- The unit `-1` has residue `-1` and all signs negative. -/
private theorem sec5a_signedUnitHom_neg_one :
    (signedUnitHom I S (-1)).1 = -1 ∧ ∀ τ, (signedUnitHom I S (-1)).2 τ = -1 := by
  refine ⟨Units.ext ?_, fun τ ↦ Units.ext ?_⟩
  · simp [signedUnitHom]
  · have h : ((signedUnitHom I S (-1)).2 τ : SignType) = SignType.sign
        (InfinitePlace.embedding_of_isReal τ.val.property
          ((Units.map (algebraMap (𝓞 F) F).toMonoidHom (-1) : Fˣ) : F)) := rfl
    rw [h, Units.coe_map, Units.val_neg, Units.val_one]
    simp

end DeltaHelpers

/-- Paper: Complete Definition III.2.3.1.2 and Lemma III.2.3.1.3, (III.2.3.1.3), p. 259. The prescription
δ_{I,S}(b, s) = [(a)]_{I,S}, for any a with ā = b and sgn_S(a) = s, is well
defined and is a homomorphism. -/
theorem rayDelta_existsUnique :
    ∃! δ : Resˣ × Signs →* RayClassGroup I S, ∀ (a : Fˣ) (b : Resˣ) (s : Signs)
      (h : HasSignedResidue I S a b s),
        δ (b, s) = RayClassGroup.mk I S ⟨_, h.mem_idealsPrimeToLevel⟩ := by
  classical
  choose A hA using exists_hasSignedResidue I S
  let f : Resˣ × Signs → RayClassGroup I S := fun x ↦
    RayClassGroup.mk I S ⟨_, (hA x.1 x.2).mem_idealsPrimeToLevel⟩
  have hf : ∀ (a : Fˣ) (x : Resˣ × Signs) (h : HasSignedResidue I S a x.1 x.2),
      f x = RayClassGroup.mk I S ⟨_, h.mem_idealsPrimeToLevel⟩ :=
    fun a x h ↦ sec5a_mk_eq_of_hsr I S (hA x.1 x.2) h
  let δ : Resˣ × Signs →* RayClassGroup I S :=
    { toFun := f
      map_one' := by
        rw [hf 1 1 (hasSignedResidue_one I S), ← map_one (RayClassGroup.mk I S)]
        exact congrArg _ (Subtype.ext (map_one _))
      map_mul' := fun x y ↦ by
        rw [hf _ (x * y) (sec5a_hsr_mul I S (hA x.1 x.2) (hA y.1 y.2)), ← map_mul]
        exact congrArg _ (Subtype.ext (map_mul _ _ _)) }
  refine ⟨δ, fun a b s h ↦ hf a (b, s) h, fun δ' hδ' ↦ MonoidHom.ext fun x ↦ ?_⟩
  exact (hδ' _ x.1 x.2 (hA x.1 x.2)).trans (hf _ x (hA x.1 x.2)).symm

/-- Paper: Complete Definition III.2.3.1.2, (III.2.3.1.3), p. 259. The map δ_{I,S} from residues and
signs to the ray ideal class group. -/
@[expose] def rayDelta : Resˣ × Signs →* RayClassGroup I S :=
  Classical.choose (rayDelta_existsUnique I S).exists

/-- Paper: Complete Definition III.2.3.1.2, (III.2.3.1.3), p. 259. δ_{I,S}(b, s) = [(a)]_{I,S}. -/
theorem rayDelta_apply (a : Fˣ) (b : Resˣ) (s : Signs) (h : HasSignedResidue I S a b s) :
    rayDelta I S (b, s) = RayClassGroup.mk I S ⟨_, h.mem_idealsPrimeToLevel⟩ :=
  Classical.choose_spec (rayDelta_existsUnique I S).exists a b s h

/-- Paper: Complete Lemma III.2.3.1.3, p. 259. Ray-principal ideals have trivial ordinary class. -/
theorem rayPrincipal_le_ker_classGroup :
    rayPrincipalSubgroup I S ≤
      ((ClassGroup.mk (R := 𝓞 F) F).comp (idealsPrimeToLevel I).subtype).ker := by
  rintro a ⟨z, hz, -⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← hz]
  exact ClassGroup.mk_eq_one_iff.mpr ⟨⟨(z : F), by
    rw [coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]⟩⟩

/-- Paper: Complete Lemma III.2.3.1.3, (III.2.3.1.4), pp. 259, 260. The map Cl_{I,S}(F) → Cl(F) forgetting the
congruence and the signs. -/
@[expose] def rayForget : RayClassGroup I S →* ClassGroup (𝓞 F) :=
  QuotientGroup.lift (rayPrincipalSubgroup I S)
    ((ClassGroup.mk (R := 𝓞 F) F).comp (idealsPrimeToLevel I).subtype)
    (rayPrincipal_le_ker_classGroup I S)

/-- Paper: Complete Lemma III.2.3.1.3, p. 259. The forgetful map sends [𝔞]_{I,S} to the ordinary class of 𝔞. -/
theorem rayForget_mk (a : idealsPrimeToLevel I) :
    rayForget I S (RayClassGroup.mk I S a) = ClassGroup.mk F a.val :=
  rfl

/-- Paper: Complete Lemma III.2.3.1.3, (III.2.3.1.4), pp. 259, 260. Exactness at U_I × Σ_S: the kernel of
δ_{I,S} is the diagonal image E_{I,S} of the global units. -/
theorem rayDelta_ker : (rayDelta I S).ker = (signedUnitHom I S).range := by
  ext ⟨b, s⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := exists_hasSignedResidue I S b s
    rw [rayDelta_apply I S a b s ha, RayClassGroup.mk_eq_one_iff] at hx
    obtain ⟨z, hz, hzS, c, d, hd0, hdu, hc, hcd⟩ := hx
    have h1 := sec5a_hsr_of_isRayPrincipal I S hzS hd0 hdu hc hcd
    rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_eq_spanSingleton] at hz
    obtain ⟨e, he⟩ := hz
    have h2 := sec5a_hsr_mul I S (sec5a_hsr_unit I S e) h1
    have ha' : Units.map (algebraMap (𝓞 F) F).toMonoidHom e * z = a := by
      apply Units.ext
      rw [← he, Units.val_mul, Units.smul_def, Algebra.smul_def, Units.coe_map]
      rfl
    rw [ha', mul_one, mul_one] at h2
    obtain ⟨hb, hs⟩ := hasSignedResidue_unique I S h2 ha
    exact ⟨e, Prod.ext hb hs⟩
  · rintro ⟨e, he⟩
    rw [← he, rayDelta_apply I S _ _ _ (sec5a_hsr_unit I S e), RayClassGroup.mk_eq_one_iff]
    change IsRayPrincipal I S (toPrincipalIdeal (𝓞 F) F _)
    rw [sec5a_toPrincipalIdeal_unit]
    exact isRayPrincipal_one I S

/-- Paper: Complete Lemma III.2.3.1.3, (III.2.3.1.4), pp. 259, 260. Exactness at Cl_{I,S}(F): the image of
δ_{I,S} is the set of ray classes which become principal in Cl(F). -/
theorem rayDelta_range : (rayDelta I S).range = (rayForget I S).ker := by
  ext c
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨⟨b, s⟩, rfl⟩
    obtain ⟨a, ha⟩ := exists_hasSignedResidue I S b s
    rw [rayDelta_apply I S a b s ha, rayForget_mk]
    exact sec5a_classGroup_mk_toPrincipalIdeal a
  · intro hc
    obtain ⟨J, rfl⟩ := RayClassGroup.mk_surjective I S c
    rw [rayForget_mk, ClassGroup.mk_eq_one_iff] at hc
    obtain ⟨g, hg⟩ := hc.principal
    obtain ⟨a, ha⟩ : J.val ∈ (toPrincipalIdeal (𝓞 F) F).range :=
      mem_principal_ideals_iff.mpr ⟨g, FractionalIdeal.coeToSubmodule_injective (by
        beta_reduce
        rw [FractionalIdeal.coeToSubmodule_spanSingleton, hg])⟩
    obtain ⟨x, d, hd0, hdu, hxu, hx⟩ := sec5a_exists_fraction I a (ha ▸ J.property)
    let b : Resˣ := hxu.unit * hdu.unit⁻¹
    have h : HasSignedResidue I S a b (modulusSigns S a) := by
      refine ⟨⟨x, d, hd0, hdu, hx, ?_⟩, rfl⟩
      rw [Units.val_mul, mul_assoc, IsUnit.val_inv_mul, mul_one, IsUnit.unit_spec]
    refine ⟨(b, modulusSigns S a), ?_⟩
    rw [rayDelta_apply I S a _ _ h]
    exact congrArg _ (Subtype.ext ha)

/-- Paper: Complete Lemma III.2.3.1.3, (III.2.3.1.4), pp. 259, 260. Exactness at Cl(F): every ideal class has
a representative prime to I. -/
theorem rayForget_surjective : Function.Surjective (rayForget I S) := by
  intro c
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  have hJ0 : J.val ≠ 0 := nonZeroDivisors.ne_zero J.property
  have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq
    (Ideal.mul_le_left : J.val * I.val ≤ J.val) (mul_ne_zero hJ0 hI0)
  by_cases hy0 : y = 0
  · rw [hy0, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at hy
    have hI : I.val = ⊤ := mul_left_cancel₀ hJ0 (hy.trans (Ideal.mul_top J.val).symm)
    refine ⟨RayClassGroup.mk I S ⟨FractionalIdeal.mk0 F J, Subgroup.subset_closure
      ⟨J, Ideal.isCoprime_iff_sup_eq.mpr (by rw [hI]; exact sup_top_eq _), rfl⟩⟩, ?_⟩
    rw [rayForget_mk]
    exact ClassGroup.mk_mk0 F J
  · have hle : Ideal.span {y} ≤ J.val := hy ▸ le_sup_right
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
    have hK0 : K ≠ 0 := by
      rintro rfl
      rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hK
      exact hy0 hK
    have hKI : IsCoprime K I.val := by
      rw [Ideal.isCoprime_iff_sup_eq]
      apply mul_left_cancel₀ hJ0
      rw [Ideal.mul_top, Ideal.mul_sup, ← hK, sup_comm, hy]
    let K' : (Ideal (𝓞 F))⁰ := ⟨K, mem_nonZeroDivisors_of_ne_zero hK0⟩
    refine ⟨RayClassGroup.mk I S ⟨(FractionalIdeal.mk0 F K')⁻¹,
      inv_mem (Subgroup.subset_closure ⟨K', hKI, rfl⟩)⟩, ?_⟩
    rw [rayForget_mk]
    change ClassGroup.mk F (FractionalIdeal.mk0 F K')⁻¹ = _
    rw [map_inv, ClassGroup.mk_mk0, eq_comm]
    apply eq_inv_of_mul_eq_one_left
    have hJK : J * K' = ⟨Ideal.span {y}, sec5a_span_mem hy0⟩ := Subtype.ext hK.symm
    rw [← map_mul, hJK, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨y, rfl⟩⟩

/-- Paper: Complete (III.2.3.1.5), p. 260. The signed residue class group C_{I,S} is isomorphic
to the kernel of Cl_{I,S}(F) → Cl(F) by [(ā, sgn_S(a))] ↦ [(a)]_{I,S}. -/
theorem signedResidueClass_equiv_ker :
    ∃ e : SignedResidueClass I S ≃* (rayForget I S).ker, ∀ x : Resˣ × Signs,
      ((e (QuotientGroup.mk x) : RayClassGroup I S)) = rayDelta I S x := by
  refine ⟨(QuotientGroup.quotientMulEquivOfEq (rayDelta_ker I S).symm).trans
    ((QuotientGroup.quotientKerEquivRange (rayDelta I S)).trans
      (MulEquiv.subgroupCongr (rayDelta_range I S))), fun x ↦ ?_⟩
  rfl

end ResiduesSigns

section RationalHelpers

/-- The quotient of `𝓞 ℚ` by a natural number `n` is `ZMod n`. -/
private theorem sec5a_ratQuot (I : (Ideal (𝓞 ℚ))⁰) (n : ℕ)
    (hI : I.val = Ideal.span {(n : 𝓞 ℚ)}) : Nonempty (𝓞 ℚ ⧸ I.val ≃+* ZMod n) :=
  ⟨(Ideal.quotientEquiv I.val (Ideal.span {(n : ℤ)}) Rat.ringOfIntegersEquiv (by
    rw [hI, Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, map_natCast])).trans
    (Int.quotientSpanNatEquivZMod n)⟩

/-- The units of `𝓞 ℚ` are `±1`. -/
private theorem sec5a_ratUnits (e : (𝓞 ℚ)ˣ) : e = 1 ∨ e = -1 := by
  let f := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (f e) with h | h
  · exact Or.inl (f.injective (h.trans (map_one f).symm))
  · refine Or.inr (f.injective (h.trans (Units.ext ?_)))
    simp [f]

/-- `𝓞 ℚ` has two units. -/
private theorem sec5a_card_ratUnits : Nat.card (𝓞 ℚ)ˣ = 2 := by
  rw [Nat.card_congr (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv).toEquiv,
    Nat.card_eq_fintype_card]
  rfl

/-- `ℚ` has exactly one real place. -/
private theorem sec5a_card_ratRealPlaces :
    Nat.card {τ : InfinitePlace ℚ // τ.IsReal} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
    ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩⟩⟩

/-- The class group of `ℚ` is trivial. -/
private theorem sec5a_ratClassGroup_subsingleton : Subsingleton (ClassGroup (𝓞 ℚ)) := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  refine ⟨fun c c' ↦ ?_⟩
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨J', rfl⟩ := ClassGroup.mk0_surjective c'
  rw [(ClassGroup.mk0_eq_one_iff J.property).mpr (IsPrincipalIdealRing.principal _),
    (ClassGroup.mk0_eq_one_iff J'.property).mpr (IsPrincipalIdealRing.principal _)]

/-- The Chinese remainder bijection on units modulo `15`. -/
private theorem sec5a_crt15 : Function.Bijective (fun u : (ZMod 15)ˣ ↦
    (Units.map (ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3)).toMonoidHom u,
      Units.map (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5)).toMonoidHom u)) := by
  decide

/-- A ring homomorphism to `ZMod m` from a ring identified with `ZMod n` is reduction. -/
private theorem sec5a_zmod_factor {n m : ℕ} {Q : Type*} [CommRing Q] (φ : Q ≃+* ZMod n)
    (h : m ∣ n) (r : Q →+* ZMod m) (x : Q) : r x = ZMod.castHom h (ZMod m) (φ x) := by
  have hr : r.comp φ.symm.toRingHom = ZMod.castHom h (ZMod m) := Subsingleton.elim _ _
  rw [← hr, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]

end RationalHelpers

section Fifteen

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)
local notation "NoReal" => (∅ : Set RealPlaces)

/-- Paper: Complete Example III.2.3.1.4, p. 260. Take F = ℚ and I = (15), with reductions to
𝔽₃ and 𝔽₅. A primitive residue is a pair (b₃, b₅) ∈ 𝔽₃^× × 𝔽₅^×, and the unit −1
changes it to (−b₃, −b₅). With S = ∅, the residues (1, 1) and (−1, 1) lie in
different orbits and there are 2·4/2 = 4 orbits. With the real place included,
[(b₃, b₅, s)] ↦ (s b₃, s b₅) is a bijection onto 𝔽₃^× × 𝔽₅^×. -/
theorem fifteenUnitOrbits (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(15 : 𝓞 ℚ)})
    (r₃ : 𝓞 ℚ ⧸ I.val →+* ZMod 3) (r₅ : 𝓞 ℚ ⧸ I.val →+* ZMod 5) :
    Function.Bijective (fun b : (𝓞 ℚ ⧸ I.val)ˣ ↦
        (Units.map r₃.toMonoidHom b, Units.map r₅.toMonoidHom b)) ∧
      (∀ S : Set RealPlaces, ∀ e : (𝓞 ℚ)ˣ, (e : 𝓞 ℚ) = -1 →
        (signedUnitHom I S e).1 = -1 ∧ ∀ τ, (signedUnitHom I S e).2 τ = -1) ∧
      (∀ (b b' : (𝓞 ℚ ⧸ I.val)ˣ) (s : NoReal → SignTypeˣ),
        r₃ b = 1 → r₅ b = 1 → r₃ b' = -1 → r₅ b' = 1 →
          (QuotientGroup.mk (b, s) : SignedResidueClass I NoReal) ≠ QuotientGroup.mk (b', s)) ∧
      Nat.card (SignedResidueClass I NoReal) = 4 ∧
      ∀ τ : AllReal,
        ∃ e : SignedResidueClass I AllReal ≃ (ZMod 3)ˣ × (ZMod 5)ˣ,
          ∀ (b : (𝓞 ℚ ⧸ I.val)ˣ) (s : AllReal → SignTypeˣ),
            ((e (QuotientGroup.mk (b, s))).1 : ZMod 3) = ((s τ : SignType) : ZMod 3) * r₃ b ∧
            ((e (QuotientGroup.mk (b, s))).2 : ZMod 5) = ((s τ : SignType) : ZMod 5) * r₅ b := by
  obtain ⟨φ⟩ := sec5a_ratQuot I 15 (by rw [hI, Nat.cast_ofNat])
  have hbij : Function.Bijective (fun b : (𝓞 ℚ ⧸ I.val)ˣ ↦
      (Units.map r₃.toMonoidHom b, Units.map r₅.toMonoidHom b)) := by
    have hfun : (fun b : (𝓞 ℚ ⧸ I.val)ˣ ↦
        (Units.map r₃.toMonoidHom b, Units.map r₅.toMonoidHom b)) =
        (fun u : (ZMod 15)ˣ ↦
          (Units.map (ZMod.castHom (by norm_num : 3 ∣ 15) (ZMod 3)).toMonoidHom u,
            Units.map (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5)).toMonoidHom u)) ∘
          (Units.mapEquiv φ.toMulEquiv) := by
      funext b
      exact Prod.ext (Units.ext (sec5a_zmod_factor φ _ r₃ b))
        (Units.ext (sec5a_zmod_factor φ _ r₅ b))
    rw [hfun]
    exact sec5a_crt15.comp (Units.mapEquiv φ.toMulEquiv).bijective
  have hsu_ne : ∀ S : Set RealPlaces, signedUnitHom I S (-1) ≠ 1 := by
    intro S h
    have h1 := congrArg (fun u : (𝓞 ℚ ⧸ I.val)ˣ ↦ φ (u : 𝓞 ℚ ⧸ I.val)) (congrArg Prod.fst h)
    rw [(sec5a_signedUnitHom_neg_one I S).1, Prod.fst_one, Units.val_neg, Units.val_one, map_neg,
      map_one] at h1
    exact absurd h1 (by decide)
  have hinj : ∀ S : Set RealPlaces, Function.Injective (signedUnitHom I S) := by
    intro S
    rw [injective_iff_map_eq_one]
    intro u hu
    rcases sec5a_ratUnits u with rfl | rfl
    · rfl
    · exact absurd hu (hsu_ne S)
  have hcard : ∀ S : Set RealPlaces,
      Nat.card (SignedResidueClass I S) * 2 = 8 * Nat.card (S → SignTypeˣ) := by
    intro S
    have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup (signedUnitHom I S).range
    rw [← Nat.card_congr (MonoidHom.ofInjective (hinj S)).toEquiv, sec5a_card_ratUnits,
      Nat.card_prod, Nat.card_congr (Units.mapEquiv φ.toMulEquiv).toEquiv,
      Nat.card_eq_fintype_card (α := (ZMod 15)ˣ)] at hquot
    have h8 : Fintype.card (ZMod 15)ˣ = 8 := by decide
    rw [h8] at hquot
    exact hquot.symm
  refine ⟨hbij, fun S e he ↦ ?_, ?_, ?_, ?_⟩
  · obtain rfl : e = -1 := Units.ext (by rw [he, Units.val_neg, Units.val_one])
    exact sec5a_signedUnitHom_neg_one I S
  · intro b b' s hb3 hb5 hb3' hb5' heq
    obtain ⟨e, he⟩ := (signedResidueClass_eq_iff I NoReal _ _).mp heq
    have h1 := congrArg Units.val (congrArg Prod.fst he)
    rw [Prod.fst_mul, Units.val_mul] at h1
    dsimp only at h1
    rcases sec5a_ratUnits e with rfl | rfl
    · rw [map_one, Prod.fst_one, Units.val_one, one_mul] at h1
      have h31 : (1 : ZMod 3) = -1 := hb3.symm.trans ((congrArg r₃ h1).trans hb3')
      exact absurd h31 (by decide)
    · rw [(sec5a_signedUnitHom_neg_one I NoReal).1, Units.val_neg, Units.val_one, neg_one_mul] at h1
      have h51 : r₅ (b' : 𝓞 ℚ ⧸ I.val) = -1 := by rw [← h1, map_neg, hb5]
      rw [hb5'] at h51
      exact absurd h51 (by decide)
  · have h := hcard NoReal
    rw [Nat.card_fun, Nat.card_of_isEmpty (α := ((∅ : Set RealPlaces) : Type)), pow_zero] at h
    omega
  · intro τ
    let ψ₃ : (𝓞 ℚ ⧸ I.val)ˣ × (AllReal → SignTypeˣ) →* (ZMod 3)ˣ :=
      (Units.map (SignType.castHom : SignType →*₀ ZMod 3).toMonoidHom).comp
          ((Pi.evalMonoidHom (fun _ : AllReal ↦ SignTypeˣ) τ).comp (MonoidHom.snd _ _)) *
        (Units.map r₃.toMonoidHom).comp (MonoidHom.fst _ _)
    let ψ₅ : (𝓞 ℚ ⧸ I.val)ˣ × (AllReal → SignTypeˣ) →* (ZMod 5)ˣ :=
      (Units.map (SignType.castHom : SignType →*₀ ZMod 5).toMonoidHom).comp
          ((Pi.evalMonoidHom (fun _ : AllReal ↦ SignTypeˣ) τ).comp (MonoidHom.snd _ _)) *
        (Units.map r₅.toMonoidHom).comp (MonoidHom.fst _ _)
    have hψ₃ : ∀ x, (ψ₃ x : ZMod 3) = ((x.2 τ : SignType) : ZMod 3) * r₃ (x.1 : 𝓞 ℚ ⧸ I.val) :=
      fun x ↦ rfl
    have hψ₅ : ∀ x, (ψ₅ x : ZMod 5) = ((x.2 τ : SignType) : ZMod 5) * r₅ (x.1 : 𝓞 ℚ ⧸ I.val) :=
      fun x ↦ rfl
    have hker : (signedUnitHom I AllReal).range ≤ (ψ₃.prod ψ₅).ker := by
      rintro _ ⟨u, rfl⟩
      rw [MonoidHom.mem_ker]
      rcases sec5a_ratUnits u with rfl | rfl
      · rw [map_one, map_one]
      · obtain ⟨h1, h2⟩ := sec5a_signedUnitHom_neg_one I AllReal
        refine Prod.ext (Units.ext ?_) (Units.ext ?_)
        · rw [MonoidHom.prod_apply, hψ₃, h1, h2 τ, Prod.fst_one, Units.val_one, Units.val_neg,
            Units.val_one, Units.val_neg, Units.val_one, SignType.coe_neg_one, map_neg, map_one,
            neg_one_mul, neg_neg]
        · rw [MonoidHom.prod_apply, hψ₅, h1, h2 τ, Prod.snd_one, Units.val_one, Units.val_neg,
            Units.val_one, Units.val_neg, Units.val_one, SignType.coe_neg_one, map_neg, map_one,
            neg_one_mul, neg_neg]
    let Θ := QuotientGroup.lift (signedUnitHom I AllReal).range (ψ₃.prod ψ₅) hker
    have hΘ : ∀ x, Θ (QuotientGroup.mk x) = (ψ₃ x, ψ₅ x) := fun x ↦ rfl
    have hsurj : Function.Surjective Θ := by
      rintro ⟨u, v⟩
      obtain ⟨b, hb⟩ := hbij.2 (u, v)
      refine ⟨QuotientGroup.mk (b, 1), ?_⟩
      rw [hΘ]
      have hb1 : Units.map r₃.toMonoidHom b = u := congrArg Prod.fst hb
      have hb2 : Units.map r₅.toMonoidHom b = v := congrArg Prod.snd hb
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · rw [hψ₃]
        dsimp only
        rw [Pi.one_apply, Units.val_one, SignType.coe_one, one_mul, ← hb1]
        rfl
      · rw [hψ₅]
        dsimp only
        rw [Pi.one_apply, Units.val_one, SignType.coe_one, one_mul, ← hb2]
        rfl
    have : Finite (𝓞 ℚ ⧸ I.val) := Finite.of_equiv _ φ.symm.toEquiv
    have hbijΘ : Function.Bijective Θ := by
      refine (Nat.bijective_iff_surjective_and_card Θ).mpr ⟨hsurj, ?_⟩
      have h := hcard AllReal
      rw [Nat.card_fun, Nat.card_univ, sec5a_card_ratRealPlaces,
        Nat.card_eq_fintype_card (α := SignTypeˣ)] at h
      have h2 : Fintype.card SignTypeˣ ^ 1 = 2 := by decide
      have h8 : Fintype.card (ZMod 3)ˣ * Fintype.card (ZMod 5)ˣ = 8 := by decide
      rw [h2] at h
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := (ZMod 3)ˣ),
        Nat.card_eq_fintype_card (α := (ZMod 5)ˣ), h8]
      change Nat.card (SignedResidueClass I AllReal) = 8
      omega
    exact ⟨Equiv.ofBijective Θ hbijΘ, fun b s ↦ ⟨hψ₃ (b, s), hψ₅ (b, s)⟩⟩

/-- Paper: Complete Definition III.2.3.1.2 and Lemma III.2.3.1.3, p. 259. Non-vacuity of the ray class
group and of δ: for F = ℚ, I = (3) and the real place, the residue 2 with
positive sign is realized by a = 2, and (2) is not ray principal, since its
generators ±2 are either ≢ 1 mod 3 or negative. -/
theorem rayDeltaRationalWitness (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    ∃ (a : ℚˣ) (b : (𝓞 ℚ ⧸ I.val)ˣ), (a : ℚ) = 2 ∧
      HasSignedResidue I Set.univ a b 1 ∧ rayDelta I Set.univ (b, 1) ≠ 1 ∧
      Nat.card (RayClassGroup I Set.univ) = 2 := by
  obtain ⟨φ⟩ := sec5a_ratQuot I 3 (by rw [hI, Nat.cast_ofNat])
  have hφ2 : φ (Ideal.Quotient.mk I.val 2) = 2 := by rw [map_ofNat, map_ofNat]
  have h2u : IsUnit (Ideal.Quotient.mk I.val 2) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I.val 2, φ.injective ?_⟩
    rw [map_mul, map_one, hφ2]
    decide
  let τ0 : (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal}) :=
    ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
  have hneg : signedUnitHom I Set.univ (-1) ≠ 1 := by
    intro h
    have h2 := congrFun (congrArg Prod.snd h) τ0
    rw [(sec5a_signedUnitHom_neg_one I Set.univ).2 τ0, Prod.snd_one, Pi.one_apply] at h2
    exact absurd h2 (by decide)
  refine ⟨Units.mk0 2 two_ne_zero, h2u.unit, rfl, ⟨⟨2, 1, one_ne_zero,
    by rw [map_one]; exact isUnit_one, by rw [Units.val_mk0, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, map_one, mul_one, map_ofNat],
    by rw [map_one, mul_one, IsUnit.unit_spec]⟩, ?_⟩,
    ?_, ?_⟩
  · funext τ
    apply Units.ext
    rw [sec5a_modulusSigns_coe, Units.val_mk0, map_ofNat, Pi.one_apply, Units.val_one]
    exact sign_pos two_pos
  · rw [Ne, ← MonoidHom.mem_ker, rayDelta_ker, MonoidHom.mem_range]
    rintro ⟨e, he⟩
    rcases sec5a_ratUnits e with rfl | rfl
    · rw [map_one] at he
      have hb := congrArg (fun x : (𝓞 ℚ ⧸ I.val)ˣ × _ ↦ φ (x.1 : 𝓞 ℚ ⧸ I.val)) he
      simp only [Prod.fst_one, Units.val_one, map_one, IsUnit.unit_spec, hφ2] at hb
      exact absurd hb (by decide)
    · have h2 := congrFun (congrArg Prod.snd he) τ0
      rw [(sec5a_signedUnitHom_neg_one I Set.univ).2 τ0] at h2
      dsimp only at h2
      rw [Pi.one_apply] at h2
      exact absurd h2 (by decide)
  · have := sec5a_ratClassGroup_subsingleton
    obtain ⟨e, -⟩ := signedResidueClass_equiv_ker I Set.univ
    have hker : (rayForget I Set.univ).ker = ⊤ :=
      eq_top_iff.mpr fun c _ ↦ MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    have hinj : Function.Injective (signedUnitHom I Set.univ) := by
      rw [injective_iff_map_eq_one]
      intro u hu
      rcases sec5a_ratUnits u with rfl | rfl
      · rfl
      · exact absurd hu hneg
    have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup (signedUnitHom I Set.univ).range
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, sec5a_card_ratUnits, Nat.card_prod,
      Nat.card_congr (Units.mapEquiv φ.toMulEquiv).toEquiv, Nat.card_fun, Nat.card_univ,
      sec5a_card_ratRealPlaces, Nat.card_eq_fintype_card (α := (ZMod 3)ˣ),
      Nat.card_eq_fintype_card (α := SignTypeˣ)] at hquot
    have h4 : Fintype.card (ZMod 3)ˣ * Fintype.card SignTypeˣ ^ 1 = 4 := by decide
    rw [← Subgroup.card_top (G := RayClassGroup I Set.univ), ← hker, ← Nat.card_congr e.toEquiv]
    change Nat.card ((_ × _) ⧸ (signedUnitHom I Set.univ).range) = 2
    omega

end Fifteen

end Masullo.ADIII
