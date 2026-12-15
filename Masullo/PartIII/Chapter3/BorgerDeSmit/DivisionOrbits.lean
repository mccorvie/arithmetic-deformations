module

public import Masullo.PartIII.Chapter3.AnalyticGroups.ComplexMultiplication
public import Masullo.PartIII.Chapter3.AnalyticGroups.WeberObstruction
public import Masullo.PartIII.Chapter3.BorgerDeSmit.FormalLambda
public import Masullo.PartIII.Chapter3.BorgerDeSmit.FormalKernel
import Masullo.PartIII.Chapter3.BorgerDeSmit.DivisionOrbits_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §11.2 "The questions of Borger and de Smit", pp. 42–43 (TeX lines 4205–4298,
`sub:borger-de-smit`). The division tuples of all annihilators on the conjugate modules
(Definition 11.25), the annihilator after an ideal isogeny (Lemma 11.26), and the comparison with
the Deligne–Ribet monoid and the generic ray class algebra (Proposition 11.27). Definitions
11.22–11.23 and Lemma 11.24 are in Sec11e; §§11.2.1–11.2.2 (Lemma 11.28, the Chebyshev order and
Example 11.2.1) are in Sec11f. This file imports both, so it is the whole of §11.2.

Conventions.
* Division points are, as in Sec3c/Sec6a, `R_w`-algebra maps `R_w⟦T⟧ → \bar{H_w}` at the chosen
  place `w = places.above v`; the transported point `[x]P` is `P ∘ subst [x]^γ`.
* In the generic comparison (11.2.6), the coordinate ring `𝒪(X_{I,S})` enters through the
  canonical generic-fibre interface `SignedGenericFiber c I S (H ⊗_B X) Ω` of Theorem 4.3(2)
  (Sec3c; its product decomposition is `SignedGenericFiber.product_decomposition`, Sec3,
  (7.3.4)). The ray class algebra `R_A(𝔣)` of Borger and de Smit is not formalized; it enters
  through the cited decomposition of its generic fibre, as explicit hypotheses.

Standing hypotheses: an ordinary Hilbert class field `g : Ground F H`, coherent principalizers
`c : CoherentGenerators g` and an integral model `M : IntegralModel c` (Theorem 1.9), implicit
through `M`; the division places `places : DivisionPlaces H I S` of Definition 6.1. No
archimedean bound (11.1.2) is used in §11.2. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

/-! ### Ideal arithmetic helpers -/

section Sec11IdealHelpers

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- A nonzero ideal divides `c` as soon as each of its exact prime powers does. -/
private theorem sec11_dvd_of_forall_prime_pow (I : Ideal A) :
    ∀ c : Ideal A, I ≠ 0 →
      (∀ v : HeightOneSpectrum A, v.asIdeal ∣ I → v.asIdeal ^ multiplicity v.asIdeal I ∣ c) →
      I ∣ c := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun c h _ ↦ (h rfl).elim
  | h₂ x hx => exact fun c _ _ ↦ hx.dvd
  | h₃ J p hJ hp ih =>
    intro c _ h
    have hpJ : p * J ≠ 0 := mul_ne_zero hp.ne_zero hJ
    have hpc : p ∣ c := by
      have h0 := h ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ (dvd_mul_right p J)
      have hpos : 0 < multiplicity p (p * J) := multiplicity_pos_of_dvd (dvd_mul_right p J)
        (Ideal.finiteMultiplicity (Ideal.isPrime_of_prime hp).ne_top hpJ)
      exact (dvd_pow_self p hpos.ne').trans h0
    obtain ⟨c', rfl⟩ := hpc
    refine mul_dvd_mul_left p (ih c' hJ fun v hv ↦ ?_)
    have hv' := h v (hv.mul_left p)
    have hfin : FiniteMultiplicity v.asIdeal (p * J) :=
      Ideal.finiteMultiplicity v.isPrime.ne_top hpJ
    have hvprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    by_cases hvp : v.asIdeal = p
    · have hle : multiplicity v.asIdeal J + 1 ≤ multiplicity v.asIdeal (p * J) := by
        apply hfin.le_multiplicity_of_pow_dvd
        rw [pow_succ', ← hvp]
        exact mul_dvd_mul_left _ (pow_multiplicity_dvd v.asIdeal J)
      have h2 := (pow_dvd_pow v.asIdeal hle).trans hv'
      rw [pow_succ', ← hvp] at h2
      exact (mul_dvd_mul_iff_left hvprime.ne_zero).mp h2
    · have hle : multiplicity v.asIdeal J ≤ multiplicity v.asIdeal (p * J) :=
        hfin.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd v.asIdeal J).mul_left p)
      have hnd : ¬ v.asIdeal ∣ p := fun hd ↦
        hvp (associated_iff_eq.mp ((hvprime.dvd_prime_iff_associated hp).mp hd))
      exact hvprime.pow_dvd_of_dvd_mul_left _ hnd ((pow_dvd_pow v.asIdeal hle).trans hv')

/-- `𝔭^m ∣ (x) 𝔞` exactly when `x ∈ 𝔭^{m - v_𝔭(𝔞)}`. -/
private theorem sec11_pow_dvd_span_mul_iff (v : HeightOneSpectrum A) {a : Ideal A} (ha : a ≠ 0)
    (m : ℕ) (x : A) :
    v.asIdeal ^ m ∣ Ideal.span {x} * a ↔ x ∈ v.asIdeal ^ (m - multiplicity v.asIdeal a) := by
  have hv : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have hfin : FiniteMultiplicity v.asIdeal a := Ideal.finiteMultiplicity v.isPrime.ne_top ha
  obtain ⟨a', ha'⟩ := pow_multiplicity_dvd v.asIdeal a
  have hnd : ¬ v.asIdeal ∣ a' := by
    rintro ⟨b, rfl⟩
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
      ⟨b, by rw [pow_succ, mul_assoc]; exact ha'⟩
  generalize multiplicity v.asIdeal a = k at ha' ⊢
  subst ha'
  rw [← Ideal.dvd_span_singleton]
  rcases le_or_gt m k with hmk | hmk
  · rw [Nat.sub_eq_zero_of_le hmk, pow_zero]
    exact iff_of_true (((pow_dvd_pow _ hmk).mul_right a').mul_left _) (one_dvd _)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hmk
    have hn : k + n + 1 - k = n + 1 := by omega
    rw [hn, mul_left_comm, add_assoc, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ hv.ne_zero)]
    exact ⟨fun h ↦ hv.pow_dvd_of_dvd_mul_right _ hnd h, fun h ↦ h.mul_right a'⟩

/-- For `I = D J` and `D = 𝔞 + I`, membership in `J` is tested at the primes of `I`. -/
private theorem sec11_mem_cofactor_iff {a D J I : Ideal A} (hI : I ≠ 0) (ha : a ≠ 0)
    (hD : D = a ⊔ I) (hJ : I = D * J) (x : A) :
    x ∈ J ↔ ∀ v : HeightOneSpectrum A, v.asIdeal ∣ I →
      x ∈ v.asIdeal ^ (multiplicity v.asIdeal I - multiplicity v.asIdeal a) := by
  have hD0 : D ≠ 0 := fun h ↦ hI (by rw [hJ, h, zero_mul])
  have step : x ∈ J ↔ I ∣ Ideal.span {x} * a := by
    rw [← Ideal.dvd_span_singleton, ← mul_dvd_mul_iff_left hD0, ← hJ, Ideal.dvd_iff_le,
      Ideal.dvd_iff_le, hD, mul_comm (a ⊔ I), Ideal.mul_sup, sup_le_iff]
    exact and_iff_left Ideal.mul_le_right
  rw [step]
  exact ⟨fun h v _ ↦ (sec11_pow_dvd_span_mul_iff v ha _ x).mp ((pow_multiplicity_dvd _ _).trans h),
    fun h ↦ sec11_dvd_of_forall_prime_pow I _ hI fun v hv ↦
      (sec11_pow_dvd_span_mul_iff v ha _ x).mpr (h v hv)⟩

end Sec11IdealHelpers

/-! ### Series helpers -/

section Sec11SeriesHelpers

open PowerSeries TauCeti

universe uF uH
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {w : HeightOneSpectrum (𝓞 H)}

private theorem sec11_map_subst_series {R S : Type*} [CommRing R] [CommRing S]
    (a : R →+* S) (f h : PowerSeries R) (hh : h.constantCoeff = 0) :
    PowerSeries.map a (f.subst h) = (f.map a).subst (h.map a) :=
  PowerSeries.map_subst (.of_constantCoeff_zero' hh) _

private theorem sec11_point_comp_subst {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (P : PowerSeries A →ₐ[A] L) {f : PowerSeries A} (hf : f.constantCoeff = 0)
    (x : PowerSeries A) :
    (P.comp (substAlgHom (.of_constantCoeff_zero' hf))) x = P (x.subst f) := by
  rw [AlgHom.comp_apply, coe_substAlgHom]

/-- A point vanishing at `f` vanishes at every `h ∘ f` with `h(0) = 0`. -/
private theorem sec11_point_subst_eq_zero {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (P : PowerSeries A →ₐ[A] L) {f h : PowerSeries A} (hf : f.constantCoeff = 0)
    (hh : h.constantCoeff = 0) (hP : P f = 0) : P (h.subst f) = 0 := by
  obtain ⟨k, hk⟩ := PowerSeries.dvd_subst_of_constantCoeff_eq_zero
    (.of_constantCoeff_zero' hf) hh
  rw [hk, map_mul, hP, zero_mul]

private theorem sec11_sigma_mul (g : Ground F H) (a b : (Ideal (𝓞 F))⁰) :
    g.sigma (a * b) = g.sigma a * g.sigma b := by
  simp only [Ground.sigma, map_mul]

private theorem sec11_conjugateCoeffMap_comp (γ δ : Gal(H/F)) :
    (conjugateCoeffMap w γ).comp (RingOfIntegers.mapAlgEquiv δ).toRingHom =
      conjugateCoeffMap w (γ * δ) :=
  RingHom.ext fun _ ↦ rfl

private theorem sec11_conjugateIdealSeries_mul (γ : Gal(H/F)) (a b : (Ideal (𝓞 F))⁰) :
    conjugateIdealSeries M w γ (a * b) =
      PowerSeries.subst (conjugateIdealSeries M w γ a)
        (conjugateIdealSeries M w (γ * g.sigma a) b) := by
  dsimp only [conjugateIdealSeries]
  rw [M.idealHom_mul, sec11_map_subst_series _ _ _ (M.idealHom a).zero_constantCoeff,
    ← RingHom.comp_apply, ← PowerSeries.map_comp, sec11_conjugateCoeffMap_comp]

private theorem sec11_conjugateScalarSeries_one (γ : Gal(H/F)) :
    conjugateScalarSeries M w γ 1 = X := by
  rw [conjugateScalarSeries, M.action.act_one, FormalGroupHom.id_toPowerSeries,
    PowerSeries.map_X]

private theorem sec11_conjugateScalarSeries_mul (γ : Gal(H/F)) (x y : 𝓞 F) :
    conjugateScalarSeries M w γ (x * y) =
      PowerSeries.subst (conjugateScalarSeries M w γ y) (conjugateScalarSeries M w γ x) := by
  rw [conjugateScalarSeries, M.action.act_mul_toPowerSeries,
    sec11_map_subst_series _ _ _ (M.action.act _).zero_constantCoeff]
  rfl

private theorem sec11_conjugate_scalar_ideal_comm (γ : Gal(H/F)) (x : 𝓞 F)
    (a : (Ideal (𝓞 F))⁰) :
    PowerSeries.subst (conjugateIdealSeries M w γ a)
        (conjugateScalarSeries M w (γ * g.sigma a) x) =
      PowerSeries.subst (conjugateScalarSeries M w γ x) (conjugateIdealSeries M w γ a) := by
  have h := (M.idealHom a).comp_act_toPowerSeries x
  rw [FormalModule.map_act, FormalGroupHom.map_toPowerSeries] at h
  have hm := congrArg (PowerSeries.map (conjugateCoeffMap w γ)) h
  rw [sec11_map_subst_series _ _ _ (M.action.act _).zero_constantCoeff,
    sec11_map_subst_series _ _ _ (M.idealHom a).zero_constantCoeff,
    ← RingHom.comp_apply, ← PowerSeries.map_comp] at hm
  exact hm.symm

private theorem sec11_idealSignVector_mul {I : (Ideal (𝓞 F))⁰}
    {S : Set {τ : InfinitePlace F // τ.IsReal}} (places : DivisionPlaces H I S)
    (γ : Gal(H/F)) (a b : (Ideal (𝓞 F))⁰) :
    idealSignVector c places γ (a * b) =
      idealSignVector c places γ a * idealSignVector c places (γ * g.sigma a) b := by
  funext τ
  apply Units.ext
  simp only [Pi.mul_apply, Units.val_mul, idealSignVector_apply, idealPrincipalizer_mul,
    map_mul, sign_mul]
  rfl

section Sec11DivisionHelpers

variable {v : HeightOneSpectrum (𝓞 F)}

private theorem sec11_subst_point_eq_zero_iff {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (P : PowerSeries A →ₐ[A] L) {f h : PowerSeries A} (hf : f.constantCoeff = 0)
    (hh : h.constantCoeff = 0) (hu : IsUnit (coeff 1 f)) :
    P (f.subst h) = 0 ↔ P h = 0 := by
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr hf
  have hr₀ : IsUnit r.constantCoeff := by
    rwa [hr, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at hu
  let hs : HasSubst h := .of_constantCoeff_zero' hh
  have hr' : IsUnit (P (r.subst h)) := by
    rw [← coe_substAlgHom hs]
    exact ((PowerSeries.isUnit_iff_constantCoeff.mpr hr₀).map (substAlgHom hs)).map P
  rw [hr, subst_mul hs, subst_X hs, map_mul, mul_eq_zero, or_iff_left hr'.ne_zero]

private theorem sec11_idealHom_unit_series : (M.idealHom 1).toPowerSeries = X := by
  apply PowerSeries.map_injective (algebraMap (𝓞 H) H) (RingOfIntegers.coe_injective (K := H))
  rw [M.idealHom_map, PowerSeries.map_X, isogenySeries]
  have hσ : g.sigma 1 = 1 := by simp only [Ground.sigma, map_one]
  have hπ : idealPrincipalizer c 1 = 1 := by
    have h := primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil])
    exact (congrArg Prod.fst h).symm
  rw [hπ, show ((1 : 𝓞 H) : H) = 1 from rfl, one_smul]
  have hm : (idealLog c).map (g.sigma 1).toRingHom = idealLog c := by
    rw [hσ]
    exact congrFun (show (PowerSeries.map (RingHom.id H) : PowerSeries H → PowerSeries H) = id
      from PowerSeries.map_id) _
  have hsubst (B : PowerSeries H) (hB : B = idealLog c) (hU : IsUnit (coeff 1 B)) :
      (B.substInvOfIsUnit hU).subst (idealLog c) = X := by
    subst B
    exact PowerSeries.subst_substInvOfIsUnit_left _ (idealLog_constantCoeff c) hU
  exact hsubst _ hm ((idealLog_coeff_one c (g.sigma 1)) ▸ isUnit_one)

private theorem sec11_idealHom_linear_all (a : (Ideal (𝓞 F))⁰) :
    coeff 1 (M.idealHom a).toPowerSeries = idealPrincipalizer c a := by
  apply RingOfIntegers.coe_injective (K := H)
  have hz : (((idealPrincipalizer c a : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
    rw [constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  rw [← coeff_map (algebraMap (𝓞 H) H), M.idealHom_map, isogenySeries,
    coeff_one_subst hz, coeff_one_substInvOfIsUnit, coeff_smul, idealLog_linear, smul_eq_mul,
    mul_one]
  have hu : (((idealLog_coeff_one c (g.sigma a)) ▸ isUnit_one :
      IsUnit (coeff 1 ((idealLog c).map (g.sigma a).toRingHom))).unit : Hˣ) = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec, idealLog_coeff_one, Units.val_one]
  rw [hu, inv_one, Units.val_one, map_one, one_mul]

/-- At an untwisted place, the scalar [y] for y ∈ 𝔭_v^n is divisible by Φ_{𝔭_v^n}: both
generate the kernel ideal of Lemma 3.2 up to the scalar [ϖ^n]. -/
private theorem sec11_untwisted_division_dvd_scalar {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (n : ℕ+) {y : 𝓞 F} (hy : y ∈ v.asIdeal ^ (n : ℕ)) :
    (M.idealHom (primeIdeal v ^ (n : ℕ))).toPowerSeries.map
        (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) ∣
      (M.action.act y).toPowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) := by
  obtain ⟨s⟩ := localGround_nonempty g hw
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  have hmem : algebraMap (𝓞 F) (v.adicCompletionIntegers F) y ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ (n : ℕ) := by
    have h := HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers (K := F) (v := v)
      (n : ℕ)
    rw [← h] at hy
    exact hy
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hmem
  have h2 : (ρ.act (algebraMap (𝓞 F) (v.adicCompletionIntegers F) y)).toPowerSeries ∈
      Ideal.span {(ρ.act (π ^ (n : ℕ))).toPowerSeries} :=
    Ideal.mem_span_singleton.mpr (ρ.act_dvd_act_of_dvd hmem)
  rw [← hspan π hπ, hρ] at h2
  exact Ideal.mem_span_singleton.mp h2

/-- The completed integers at the Galois-translated place γ⁻¹w map to those at w, extending
the conjugation γ of 𝒪_H. -/
private theorem sec11_exists_twistedCompletion (γ : Gal(H/F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 H)) (θ : w'.adicCompletionIntegers H →+* w.adicCompletionIntegers H),
      (∀ v : HeightOneSpectrum (𝓞 F), w.asIdeal.LiesOver v.asIdeal → w'.asIdeal.LiesOver v.asIdeal) ∧
      θ.comp (algebraMap (𝓞 H) (w'.adicCompletionIntegers H)) = conjugateCoeffMap w γ := by
  let e : 𝓞 H ≃+* 𝓞 H := (RingOfIntegers.mapAlgEquiv γ).toRingEquiv
  let q := Ideal.comap e w.asIdeal
  have hq : q ≠ ⊥ := by
    intro h
    apply w.ne_bot
    rw [← Ideal.map_comap_eq_self_of_equiv e w.asIdeal]
    exact (congrArg (Ideal.map e) h).trans Ideal.map_bot
  let w' : HeightOneSpectrum (𝓞 H) := ⟨q, Ideal.comap_isPrime _ _, hq⟩
  have hvw : w.asIdeal = Ideal.map e w'.asIdeal :=
    (Ideal.map_comap_eq_self_of_equiv e w.asIdeal).symm
  let σ : H ≃+* H := IsFractionRing.ringEquivOfRingEquiv e
  have hσ : ∀ x, w.valuation H (σ x) = w'.valuation H x :=
    HeightOneSpectrum.valuation_ringEquivOfRingEquiv e hvw
  let Θ := HeightOneSpectrum.adicCompletionCongr w' w σ hσ
  let θ : w'.adicCompletionIntegers H →+* w.adicCompletionIntegers H :=
    (Θ.toRingHom.comp (w'.adicCompletionIntegers H).subtype).codRestrict
      (w.adicCompletionIntegers H) fun x ↦
        (HeightOneSpectrum.adicCompletionCongr_mem_adicCompletionIntegers_iff hσ).mpr x.2
  refine ⟨w', θ, fun v hv ↦ ?_, RingHom.ext fun r ↦ Subtype.ext ?_⟩
  · rw [Ideal.liesOver_iff] at hv ⊢
    rw [hv]
    ext x
    change algebraMap (𝓞 F) (𝓞 H) x ∈ w.asIdeal ↔ e (algebraMap (𝓞 F) (𝓞 H) x) ∈ w.asIdeal
    rw [show e (algebraMap (𝓞 F) (𝓞 H) x) = algebraMap (𝓞 F) (𝓞 H) x from
      (RingOfIntegers.mapAlgEquiv γ).commutes x]
  · change Θ ((algebraMap (𝓞 H) (w'.adicCompletionIntegers H) r : w'.adicCompletion H)) =
      (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (e r) : w.adicCompletion H)
    rw [← ValuationSubring.algebraMap_apply, ← ValuationSubring.algebraMap_apply,
      ← HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
      ← HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
      HeightOneSpectrum.adicCompletionCongr_algebraMap,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]

/-- At the twisted place, [y]^γ for y ∈ 𝔭_v^n is divisible by Φ_{𝔭_v^n}^γ. -/
private theorem sec11_conjugate_division_dvd_scalar {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F)) (n : ℕ+) {y : 𝓞 F}
    (hy : y ∈ v.asIdeal ^ (n : ℕ)) :
    conjugateIdealSeries M w γ (primeIdeal v ^ (n : ℕ)) ∣ conjugateScalarSeries M w γ y := by
  obtain ⟨w', θ, hover, hθ⟩ := sec11_exists_twistedCompletion (w := w) γ
  have h := map_dvd (PowerSeries.map θ) (sec11_untwisted_division_dvd_scalar M (hover v hw) n hy)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, hθ] at h
  exact h

/-- At an untwisted place, for z ∉ 𝔭_v^{m+1} the scalar [z] divides Φ_{𝔭_v^m}: in the
completed base, z divides ϖ^m. -/
private theorem sec11_untwisted_scalar_dvd_division (hw : w.asIdeal.LiesOver v.asIdeal) (m : ℕ)
    {z : 𝓞 F} (hz : z ∉ v.asIdeal ^ (m + 1)) :
    (M.action.act z).toPowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) ∣
      (M.idealHom (primeIdeal v ^ m)).toPowerSeries.map
        (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) := by
  obtain ⟨s⟩ := localGround_nonempty g hw
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m.toPNat'
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  have hmem (k : ℕ) : algebraMap (𝓞 F) (v.adicCompletionIntegers F) z ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ k ↔ z ∈ v.asIdeal ^ k := by
    rw [← HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers (K := F) (v := v) k]
    rfl
  have hmax : IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hy0 : algebraMap (𝓞 F) (v.adicCompletionIntegers F) z ≠ 0 := by
    intro h0
    apply hz
    rw [← hmem, h0]
    exact Ideal.zero_mem _
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy0 hπ
  have hkm : k ≤ m := by
    by_contra hlt
    apply hz
    rw [← hmem, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow π (Nat.succ_le_of_lt (not_le.mp hlt))).trans hk.symm.dvd
  have h1 := ρ.act_dvd_act_of_dvd (hk.dvd.trans (pow_dvd_pow π hkm))
  rw [hρ] at h1
  refine h1.trans ?_
  rcases m with _ | m
  · rw [pow_zero, pow_zero, ρ.act_one, FormalGroupHom.id_toPowerSeries, sec11_idealHom_unit_series,
      PowerSeries.map_X]
  · have h2 : M.divisionSeries s (m + 1).toPNat' ∈ M.divisionIdeal s (m + 1).toPNat' :=
      Ideal.subset_span rfl
    rw [hspan π hπ, Ideal.mem_span_singleton] at h2
    exact h2

/-- At the twisted place, for z ∉ 𝔭_v^{m+1} the scalar [z]^γ divides Φ_{𝔭_v^m}^γ. -/
private theorem sec11_conjugate_scalar_dvd_division (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    (m : ℕ) {z : 𝓞 F} (hz : z ∉ v.asIdeal ^ (m + 1)) :
    conjugateScalarSeries M w γ z ∣ conjugateIdealSeries M w γ (primeIdeal v ^ m) := by
  obtain ⟨w', θ, hover, hθ⟩ := sec11_exists_twistedCompletion (w := w) γ
  have h := map_dvd (PowerSeries.map θ) (sec11_untwisted_scalar_dvd_division M (hover v hw) m hz)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, hθ] at h
  exact h

private theorem sec11_conjugateIdealSeries_linear_unit (hw : w.asIdeal.LiesOver v.asIdeal)
    (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) (ha : ¬ a.val ≤ v.asIdeal) :
    IsUnit (coeff 1 (conjugateIdealSeries M w γ a)) := by
  rw [conjugateIdealSeries, coeff_map, sec11_idealHom_linear_all, conjugateCoeffMap,
    RingHom.comp_apply, w.isUnit_algebraMap_adicCompletionIntegers_iff]
  intro hz
  have hm : (RingOfIntegers.mapAlgEquiv γ).toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) =
      algebraMap (𝓞 F) (𝓞 H) := RingHom.ext (RingOfIntegers.mapAlgEquiv γ).commutes
  have hle : a.val.map (algebraMap (𝓞 F) (𝓞 H)) ≤ w.asIdeal := by
    have h := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    rwa [← Set.image_singleton, ← Ideal.map_span, idealPrincipalizer_generates, Ideal.map_map,
      hm] at h
  apply ha
  have hover : v.asIdeal = Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal :=
    (Ideal.liesOver_iff w.asIdeal v.asIdeal).mp hw
  rw [Ideal.map_le_iff_le_comap, ← hover] at hle
  exact hle

/-- Local form of Lemma 11.26: on a primitive `𝔭^m`-division point `P`, the point
`Φ_𝔞(P)` with `𝔞 = 𝔭^k 𝔞'`, `𝔭 ∤ 𝔞'`, is killed by `[x]` exactly for `x ∈ 𝔭^{m - k}`. -/
private theorem sec11_local_annihilates_iff (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    {m : ℕ}
    (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H))
    (hP : P (conjugateIdealSeries M w γ (primeIdeal v ^ m)) = 0)
    (hP1 : P (conjugateIdealSeries M w γ (primeIdeal v ^ (m - 1))) ≠ 0)
    (k : ℕ) (a' : (Ideal (𝓞 F))⁰) (ha' : ¬ a'.val ≤ v.asIdeal) (x : 𝓞 F) :
    P (PowerSeries.subst (conjugateScalarSeries M w γ x)
        (conjugateIdealSeries M w γ (primeIdeal v ^ k * a'))) = 0 ↔
      x ∈ v.asIdeal ^ (m - k) := by
  have hc0 := conjugateIdealSeries_constantCoeff M w γ (primeIdeal v ^ k)
  have hs0 := conjugateScalarSeries_constantCoeff M w (γ * g.sigma (primeIdeal v ^ k)) x
  have h1 : PowerSeries.subst (conjugateScalarSeries M w γ x)
      (conjugateIdealSeries M w γ (primeIdeal v ^ k * a')) =
      PowerSeries.subst (PowerSeries.subst (conjugateIdealSeries M w γ (primeIdeal v ^ k))
        (conjugateScalarSeries M w (γ * g.sigma (primeIdeal v ^ k)) x))
        (conjugateIdealSeries M w (γ * g.sigma (primeIdeal v ^ k)) a') := by
    rw [sec11_conjugateIdealSeries_mul,
      PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hc0)
        (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M w γ x)),
      ← sec11_conjugate_scalar_ideal_comm]
  have hh0 : (PowerSeries.subst (conjugateIdealSeries M w γ (primeIdeal v ^ k))
      (conjugateScalarSeries M w (γ * g.sigma (primeIdeal v ^ k)) x)).constantCoeff = 0 := by
    obtain ⟨q, hq⟩ := PowerSeries.dvd_subst_of_constantCoeff_eq_zero
      (.of_constantCoeff_zero' hc0) hs0
    rw [hq]
    exact (map_mul PowerSeries.constantCoeff _ q).trans (by rw [hc0, zero_mul])
  rw [h1, sec11_subst_point_eq_zero_iff P (conjugateIdealSeries_constantCoeff M w _ a') hh0
    (sec11_conjugateIdealSeries_linear_unit M hw _ a' ha')]
  rcases le_or_gt m k with hkm | hkm
  · rw [Nat.sub_eq_zero_of_le hkm, pow_zero, Ideal.one_eq_top]
    refine iff_of_true (sec11_point_subst_eq_zero _ hc0 hs0 ?_) Submodule.mem_top
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [pow_add, sec11_conjugateIdealSeries_mul]
    exact sec11_point_subst_eq_zero _ (conjugateIdealSeries_constantCoeff M w γ _)
      (conjugateIdealSeries_constantCoeff M w _ _) hP
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hkm
    have hn : k + n + 1 - k = n + 1 := by omega
    have hn1 : k + n + 1 - 1 = k + n := by omega
    rw [hn]
    rw [hn1] at hP1
    constructor
    · intro h0
      by_contra hx
      obtain ⟨q, hq⟩ := sec11_conjugate_scalar_dvd_division M hw
        (γ * g.sigma (primeIdeal v ^ k)) n hx
      apply hP1
      rw [pow_add, sec11_conjugateIdealSeries_mul, hq,
        PowerSeries.subst_mul (.of_constantCoeff_zero' hc0), map_mul, h0, zero_mul]
    · intro hx
      have hx' : x ∈ v.asIdeal ^ ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℕ) := hx
      obtain ⟨q, hq⟩ := sec11_conjugate_division_dvd_scalar M hw
        (γ * g.sigma (primeIdeal v ^ k)) ⟨n + 1, Nat.succ_pos n⟩ hx'
      rw [PNat.mk_coe] at hq
      rw [hq, PowerSeries.subst_mul (.of_constantCoeff_zero' hc0), map_mul,
        ← sec11_conjugateIdealSeries_mul, ← pow_add, ← add_assoc, hP, zero_mul]

end Sec11DivisionHelpers

end Sec11SeriesHelpers

/-! ### Division tuples of all annihilators -/

section AllAnnihilators

universe uF uH
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (places : DivisionPlaces H I S)

local notation "Support" => {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val}
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.3.2.2.4, p. 295, (III.3.2.2.4). A signed division tuple of `G^γ` at level `I`
with no primitivity condition ("tuples of all annihilators are admitted"): the label `γ`, a
sign vector, and at each `v ∣ I` a point of the `𝔭_v^{m_v}`-division module of the conjugate
`G^γ` at the chosen place `w = places.above v`, i.e. a point killed by `Φ^γ_{𝔭_v^{m_v}}`
(Lemma 3.2), `m_v` being the exponent of `𝔭_v` in `I`. -/
structure DivisionTuple where
  /-- The conjugate `G^γ` carrying the tuple. -/
  component : Gal(H/F)
  /-- The sign vector. -/
  signs : Signs
  /-- The division point at each prime of the level. -/
  point (v : Support) :
    let Rw := (places.above v).adicCompletionIntegers H
    PowerSeries Rw →ₐ[Rw] AlgebraicClosure ((places.above v).adicCompletion H)
  /-- Each point lies in the `𝔭_v^{m_v}`-division module: it is killed by `Φ^γ_{𝔭_v^{m_v}}`. -/
  annihilated (v : Support) :
    point v (conjugateIdealSeries M (places.above v) component
      (primeIdeal v.val ^ multiplicity v.val.asIdeal I.val)) = 0

variable {M places}

/-- Paper: Complete Definition III.3.2.2.4, p. 295. A primitive signed division tuple (Definition 6.1) is a
division tuple. -/
@[expose] def PrimitiveDivisionTuple.toDivisionTuple (P : PrimitiveDivisionTuple M places) :
    DivisionTuple M places where
  component := P.component
  signs := P.signs
  point := P.point
  annihilated v := (P.exactOrder v).1

/-- Paper: Complete Definition III.3.2.2.4, p. 295. A division tuple is primitive when no point is killed by
`Φ^γ_{𝔭_v^{m_v - 1}}`, i.e. every `P_v` generates the `𝔭_v^{m_v}`-division module. -/
@[expose] def DivisionTuple.IsPrimitive (P : DivisionTuple M places) : Prop :=
  ∀ v : Support, P.point v (conjugateIdealSeries M (places.above v) P.component
    (primeIdeal v.val ^ (multiplicity v.val.asIdeal I.val - 1))) ≠ 0

/-- Paper: Complete Definition III.3.2.2.4, p. 295. The tuple of a primitive tuple is primitive. -/
theorem PrimitiveDivisionTuple.toDivisionTuple_isPrimitive (P : PrimitiveDivisionTuple M places) :
    P.toDivisionTuple.IsPrimitive :=
  fun v ↦ (P.exactOrder v).2

/-- Paper: Complete Lemma III.3.2.2.5, p. 295. `x ∈ A` annihilates the tuple when `[x]^γ P_v = 0` at every
`v ∣ I`, i.e. `P_v([x]^γ) = 0`. The ideal `Ann_A` of (11.2.4) is the set of such `x`. -/
@[expose] def DivisionTuple.Annihilates (P : DivisionTuple M places) (x : 𝓞 F) : Prop :=
  ∀ v : Support, P.point v (conjugateScalarSeries M (places.above v) P.component x) = 0

/-- Paper: Complete Definition III.3.2.2.4, p. 295. The scalar `[x]^γ` preserves the `𝔭_v^{m_v}`-division
module of `G^γ`. -/
theorem DivisionTuple.scalarTransport_annihilated (x : 𝓞 F) (P : DivisionTuple M places)
    (v : Support) :
    ((P.point v).comp (PowerSeries.substAlgHom (.of_constantCoeff_zero'
      (conjugateScalarSeries_constantCoeff M (places.above v) P.component x))))
      (conjugateIdealSeries M (places.above v) P.component
        (primeIdeal v.val ^ multiplicity v.val.asIdeal I.val)) = 0 := by
  rw [sec11_point_comp_subst _ (conjugateScalarSeries_constantCoeff M _ _ x),
    ← sec11_conjugate_scalar_ideal_comm]
  exact sec11_point_subst_eq_zero _ (conjugateIdealSeries_constantCoeff M _ _ _)
    (conjugateScalarSeries_constantCoeff M _ _ x) (P.annihilated v)

/-- Paper: Complete Definition III.3.2.2.4, p. 295. The diagonal action of a global unit `e` on division points
and signs: `((P_v)_v, s) ↦ (([e]^γ P_v)_v, sgn_S(e) s)` with the same label. -/
@[expose] def DivisionTuple.unitTransport (e : (𝓞 F)ˣ) (P : DivisionTuple M places) :
    DivisionTuple M places where
  component := P.component
  signs := modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) * P.signs
  point v := (P.point v).comp (PowerSeries.substAlgHom (.of_constantCoeff_zero'
    (conjugateScalarSeries_constantCoeff M (places.above v) P.component e)))
  annihilated v := DivisionTuple.scalarTransport_annihilated (e : 𝓞 F) P v

/-- Paper: Complete Lemma III.3.2.2.5, p. 295. Formula (III.2.4.1.2) makes sense for every nonzero integral ideal on
all division tuples: `Φ^γ_𝔞` sends the `𝔭_v^{m_v}`-division module of `G^γ` into that of
`G^{γσ_𝔞}`. -/
theorem DivisionTuple.idealTransport_annihilated (a : (Ideal (𝓞 F))⁰) (P : DivisionTuple M places)
    (v : Support) :
    ((P.point v).comp (PowerSeries.substAlgHom (.of_constantCoeff_zero'
      (conjugateIdealSeries_constantCoeff M (places.above v) P.component a))))
      (conjugateIdealSeries M (places.above v) (P.component * g.sigma a)
        (primeIdeal v.val ^ multiplicity v.val.asIdeal I.val)) = 0 := by
  rw [sec11_point_comp_subst _ (conjugateIdealSeries_constantCoeff M _ _ a),
    ← sec11_conjugateIdealSeries_mul, mul_comm a, sec11_conjugateIdealSeries_mul]
  exact sec11_point_subst_eq_zero _ (conjugateIdealSeries_constantCoeff M _ _ _)
    (conjugateIdealSeries_constantCoeff M _ _ a) (P.annihilated v)

/-- Paper: Complete Lemma III.3.2.2.5, p. 295, and (III.2.4.1.2). The transport `Ψ_𝔞` by any nonzero integral ideal
`𝔞` on division tuples: `((P_v)_v, s)` with label `γ` goes to
`((Φ^γ_𝔞(P_v))_v, s · (sgn τ̃(γπ_𝔞))_{τ ∈ S})` with label `γσ_𝔞`. -/
@[expose] def DivisionTuple.idealTransport (a : (Ideal (𝓞 F))⁰) (P : DivisionTuple M places) :
    DivisionTuple M places where
  component := P.component * g.sigma a
  signs := P.signs * idealSignVector c places P.component a
  point v := (P.point v).comp (PowerSeries.substAlgHom (.of_constantCoeff_zero'
    (conjugateIdealSeries_constantCoeff M (places.above v) P.component a)))
  annihilated v := DivisionTuple.idealTransport_annihilated a P v

section Sec11TupleHelpers

open PowerSeries

private theorem sec11_tuple_ext {P Q : DivisionTuple M places}
    (hc : P.component = Q.component) (hs : P.signs = Q.signs)
    (hp : ∀ v x, P.point v x = Q.point v x) : P = Q := by
  have hpts : P.point = Q.point := funext fun v ↦ AlgHom.ext (hp v)
  cases P
  cases Q
  cases hc
  cases hs
  cases hpts
  rfl

private theorem sec11_unitTransport_point (e : (𝓞 F)ˣ) (P : DivisionTuple M places) (v : Support)
    (y : PowerSeries ((places.above v).adicCompletionIntegers H)) :
    (P.unitTransport e).point v y =
      P.point v (PowerSeries.subst
        (conjugateScalarSeries M (places.above v) P.component (e : 𝓞 F)) y) :=
  sec11_point_comp_subst _ (conjugateScalarSeries_constantCoeff M _ _ _) y

private theorem sec11_idealTransport_point (a : (Ideal (𝓞 F))⁰) (P : DivisionTuple M places)
    (v : Support) (y : PowerSeries ((places.above v).adicCompletionIntegers H)) :
    (P.idealTransport a).point v y =
      P.point v (PowerSeries.subst (conjugateIdealSeries M (places.above v) P.component a) y) :=
  sec11_point_comp_subst _ (conjugateIdealSeries_constantCoeff M _ _ _) y

private theorem sec11_unitTransport_one (P : DivisionTuple M places) :
    P.unitTransport 1 = P := by
  refine sec11_tuple_ext rfl ?_ ?_
  · change modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom 1) * P.signs = P.signs
    rw [map_one, map_one, one_mul]
  · intro v y
    rw [sec11_unitTransport_point, Units.val_one, sec11_conjugateScalarSeries_one,
      PowerSeries.X_subst]

private theorem sec11_unitTransport_mul (e d : (𝓞 F)ˣ) (P : DivisionTuple M places) :
    (P.unitTransport d).unitTransport e = P.unitTransport (e * d) := by
  refine sec11_tuple_ext rfl ?_ ?_
  · change modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) *
        (modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom d) * P.signs) =
      modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom (e * d)) * P.signs
    rw [map_mul, map_mul, mul_assoc]
  · intro v y
    rw [sec11_unitTransport_point, sec11_unitTransport_point, sec11_unitTransport_point,
      Units.val_mul, sec11_conjugateScalarSeries_mul,
      subst_comp_subst_apply
        (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))
        (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))]
    rfl

/-- The annihilator only grows along the unit action. -/
private theorem sec11_annihilates_unitTransport (e : (𝓞 F)ˣ) (P : DivisionTuple M places)
    (x : 𝓞 F) (h : P.Annihilates x) : (P.unitTransport e).Annihilates x := by
  intro v
  have hv : P.point v (conjugateScalarSeries M (places.above v) P.component x) = 0 := h v
  change (P.unitTransport e).point v
    (conjugateScalarSeries M (places.above v) P.component x) = 0
  rw [sec11_unitTransport_point, ← sec11_conjugateScalarSeries_mul, mul_comm,
    sec11_conjugateScalarSeries_mul]
  exact sec11_point_subst_eq_zero _ (conjugateScalarSeries_constantCoeff M _ _ _)
    (conjugateScalarSeries_constantCoeff M _ _ _) hv

/-- Lemma 11.26 for any primitive division tuple: the annihilator of `Ψ_𝔞(Q)` is `I/(𝔞 + I)`. -/
private theorem sec11_annihilates_idealTransport_iff (Q : DivisionTuple M places)
    (hQ : Q.IsPrimitive) (a D J : (Ideal (𝓞 F))⁰) (hD : D.val = a.val ⊔ I.val)
    (hJ : I = D * J) (x : 𝓞 F) :
    (Q.idealTransport a).Annihilates x ↔ x ∈ J.val := by
  have hI0 : I.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have ha0 : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  have hconv (v : Support) : (Q.idealTransport a).point v
      (conjugateScalarSeries M (places.above v) (Q.component * g.sigma a) x) =
      Q.point v (PowerSeries.subst (conjugateScalarSeries M (places.above v) Q.component x)
        (conjugateIdealSeries M (places.above v) Q.component a)) := by
    rw [sec11_idealTransport_point, sec11_conjugate_scalar_ideal_comm]
  have key (v : Support) :
      Q.point v (PowerSeries.subst (conjugateScalarSeries M (places.above v) Q.component x)
        (conjugateIdealSeries M (places.above v) Q.component a)) = 0 ↔
      x ∈ v.val.asIdeal ^
        (multiplicity v.val.asIdeal I.val - multiplicity v.val.asIdeal a.val) := by
    have hfin : FiniteMultiplicity v.val.asIdeal a.val :=
      Ideal.finiteMultiplicity v.val.isPrime.ne_top ha0
    obtain ⟨a', ha'⟩ := pow_multiplicity_dvd v.val.asIdeal a.val
    have hnd : ¬ a' ≤ v.val.asIdeal := by
      intro hle
      obtain ⟨b, rfl⟩ := Ideal.dvd_iff_le.mpr hle
      exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
        ⟨b, by rw [pow_succ, mul_assoc]; exact ha'⟩
    have ha'0 : a' ≠ 0 := by
      rintro rfl
      exact ha0 (by rw [ha', mul_zero])
    generalize multiplicity v.val.asIdeal a.val = k at ha' ⊢
    have hae : a = primeIdeal v.val ^ k * ⟨a', mem_nonZeroDivisors_iff_ne_zero.mpr ha'0⟩ :=
      Subtype.ext ha'
    rw [hae]
    exact sec11_local_annihilates_iff M (places.liesOver v) Q.component (Q.point v)
      (Q.annihilated v) (hQ v) k _ hnd x
  rw [sec11_mem_cofactor_iff hI0 ha0 hD (congrArg Subtype.val hJ) x]
  exact ⟨fun h v hv ↦ (key ⟨v, hv⟩).mp ((hconv ⟨v, hv⟩).symm.trans (h ⟨v, hv⟩)),
    fun h v ↦ (hconv v).trans ((key v).mpr (h v.val v.property))⟩

end Sec11TupleHelpers

/-- Paper: Complete Lemma III.3.2.2.5 and Proposition III.3.2.2.6, pp. 295, 296. The composition rule: the isogenies
and their sign multipliers compose by ideal multiplication, `Ψ_𝔟 Ψ_𝔞 = Ψ_{𝔞𝔟}` on tuples. -/
theorem DivisionTuple.idealTransport_mul (a b : (Ideal (𝓞 F))⁰) (P : DivisionTuple M places) :
    P.idealTransport (a * b) = (P.idealTransport a).idealTransport b := by
  refine sec11_tuple_ext ?_ ?_ fun v y ↦ ?_
  · change P.component * g.sigma (a * b) = P.component * g.sigma a * g.sigma b
    rw [sec11_sigma_mul, mul_assoc]
  · change P.signs * idealSignVector c places P.component (a * b) =
      P.signs * idealSignVector c places P.component a *
        idealSignVector c places (P.component * g.sigma a) b
    rw [sec11_idealSignVector_mul, mul_assoc]
  · rw [sec11_idealTransport_point, sec11_idealTransport_point, sec11_idealTransport_point,
      PowerSeries.subst_comp_subst_apply
        (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _))
        (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _)),
      sec11_conjugateIdealSeries_mul]
    rfl

/-- Paper: Complete Lemma III.3.2.2.5, p. 295. The isogenies are `A`-linear, so `Ψ_𝔞` commutes with the
diagonal action of the global units. -/
theorem DivisionTuple.idealTransport_unitTransport (a : (Ideal (𝓞 F))⁰) (e : (𝓞 F)ˣ)
    (P : DivisionTuple M places) :
    (P.unitTransport e).idealTransport a = (P.idealTransport a).unitTransport e := by
  refine sec11_tuple_ext rfl ?_ fun v y ↦ ?_
  · exact mul_assoc _ _ _
  · rw [sec11_idealTransport_point, sec11_unitTransport_point, sec11_unitTransport_point,
      sec11_idealTransport_point,
      PowerSeries.subst_comp_subst_apply
        (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _))
        (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _)),
      PowerSeries.subst_comp_subst_apply
        (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))
        (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _))]
    exact congrArg (fun z ↦ P.point v (PowerSeries.subst z y))
      (sec11_conjugate_scalar_ideal_comm M P.component (e : 𝓞 F) a).symm

/-- Paper: Complete Definition III.3.2.2.4, p. 295, (III.3.2.2.4). Two tuples lie in the same `E`-orbit when one
global unit carries the first to the second. -/
@[expose] def DivisionTuple.UnitRelated (P Q : DivisionTuple M places) : Prop :=
  ∃ e : (𝓞 F)ˣ, P.unitTransport e = Q

variable (M places) in
/-- Paper: Complete Definition III.3.2.2.4, p. 295. Lying in the same unit orbit is an equivalence relation. -/
theorem DivisionTuple.unitRelated_equivalence :
    Equivalence (DivisionTuple.UnitRelated (M := M) (places := places)) := by
  refine ⟨fun P ↦ ⟨1, sec11_unitTransport_one P⟩, fun {P Q} ⟨e, he⟩ ↦ ⟨e⁻¹, ?_⟩,
    fun {P Q T} ⟨e, he⟩ ⟨d, hd⟩ ↦ ⟨d * e, ?_⟩⟩
  · rw [← he, sec11_unitTransport_mul, inv_mul_cancel, sec11_unitTransport_one]
  · rw [← sec11_unitTransport_mul, he, hd]

variable (M places) in
/-- Paper: Complete Definition III.3.2.2.4, p. 295. The unit-orbit relation on division tuples. -/
@[expose] def allDivisionSetoid : Setoid (DivisionTuple M places) where
  r := DivisionTuple.UnitRelated
  iseqv := DivisionTuple.unitRelated_equivalence M places

variable (M places) in
/-- Paper: Complete Definition III.3.2.2.4, p. 295, (III.3.2.2.4). The set
`𝒟_{I,S} = ∐_{γ ∈ Gal(H/F)} 𝒟^γ_{I,S,tuples} / E` of unit orbits of signed division tuples of all
annihilators on the conjugate modules. -/
@[expose] def AllDivisionOrbit : Type _ := Quotient (allDivisionSetoid M places)

variable (M places) in
/-- Paper: Complete Definition III.3.2.2.4, p. 295. The orbit of a division tuple. -/
@[expose] def AllDivisionOrbit.mk : DivisionTuple M places → AllDivisionOrbit M places :=
  Quotient.mk _

/-- Paper: Complete Definition III.3.2.2.4, p. 295. Every orbit has a representative. -/
theorem AllDivisionOrbit.mk_surjective : Function.Surjective (AllDivisionOrbit.mk M places) :=
  Quotient.mk_surjective

/-- Paper: Complete Definition III.3.2.2.4, p. 295. Two tuples have the same orbit exactly when one global
unit carries the first to the second. -/
theorem AllDivisionOrbit.mk_eq_mk_iff (P Q : DivisionTuple M places) :
    AllDivisionOrbit.mk M places P = AllDivisionOrbit.mk M places Q ↔ P.UnitRelated Q :=
  Quotient.eq

/-- Paper: Complete Definition III.3.2.2.4, p. 295. The label `γ` of the component of an orbit. -/
@[expose] def AllDivisionOrbit.component : AllDivisionOrbit M places → Gal(H/F) :=
  Quotient.lift DivisionTuple.component <| by
    rintro _ _ ⟨_, rfl⟩
    rfl

/-- Paper: Complete Definition III.3.2.2.4, p. 295. The label of an orbit is that of any representative. -/
theorem AllDivisionOrbit.component_mk (P : DivisionTuple M places) :
    (AllDivisionOrbit.mk M places P).component = P.component :=
  rfl

/-- Paper: Complete Lemma III.3.2.2.5, p. 295. `Ψ_𝔞` respects unit orbits. -/
theorem DivisionTuple.idealTransport_unitRelated (a : (Ideal (𝓞 F))⁰) {P Q : DivisionTuple M places}
    (h : P.UnitRelated Q) : (P.idealTransport a).UnitRelated (Q.idealTransport a) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, (DivisionTuple.idealTransport_unitTransport a e P).symm⟩

/-- Paper: Complete Lemma III.3.2.2.5 and Proposition III.3.2.2.6, pp. 295, 296. The map
`Ψ_𝔞 : 𝒟_{I,S} → 𝒟_{I,S}` induced by any nonzero integral ideal. -/
@[expose] def allOrbitIdealMap (a : (Ideal (𝓞 F))⁰) :
    AllDivisionOrbit M places → AllDivisionOrbit M places :=
  Quotient.map (DivisionTuple.idealTransport a)
    (fun _ _ h ↦ DivisionTuple.idealTransport_unitRelated a h)

/-- Paper: Complete Lemma III.3.2.2.5, p. 295. `Ψ_𝔞` on the orbit of a tuple is the orbit of its transport. -/
theorem allOrbitIdealMap_mk (a : (Ideal (𝓞 F))⁰) (P : DivisionTuple M places) :
    allOrbitIdealMap a (AllDivisionOrbit.mk M places P) =
      AllDivisionOrbit.mk M places (P.idealTransport a) :=
  rfl

/-- Paper: Complete Lemma III.3.2.2.5, p. 295. The annihilator is an invariant of the unit orbit, so
`Ann_A` of an orbit in (11.2.4) is that of any representative. -/
theorem DivisionTuple.annihilates_iff_of_unitRelated {P Q : DivisionTuple M places}
    (h : P.UnitRelated Q) (x : 𝓞 F) : P.Annihilates x ↔ Q.Annihilates x := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨sec11_annihilates_unitTransport e P x, fun hx ↦ ?_⟩
  have h' := sec11_annihilates_unitTransport e⁻¹ (P.unitTransport e) x hx
  rwa [sec11_unitTransport_mul, inv_mul_cancel, sec11_unitTransport_one] at h'

/-- Paper: Complete Lemma III.3.2.2.5, p. 295, (III.3.2.2.5). For a primitive signed tuple `P` in the identity
component and any nonzero integral ideal `𝔞`, with `D = gcd(𝔞, I) = 𝔞 ⊔ I` and `I = D J`,
the annihilator of `Ψ_𝔞(P)` is `J = I/D`. -/
theorem annihilates_idealTransport_iff (P : PrimitiveDivisionTuple M places)
    (hP : P.component = 1) (a D J : (Ideal (𝓞 F))⁰) (hD : D.val = a.val ⊔ I.val)
    (hJ : I = D * J) (x : 𝓞 F) :
    (P.toDivisionTuple.idealTransport a).Annihilates x ↔ x ∈ J.val :=
  sec11_annihilates_idealTransport_iff P.toDivisionTuple P.toDivisionTuple_isPrimitive a D J hD hJ x

/-- Paper: Complete Proposition III.3.2.2.6, p. 296, (III.3.2.2.6). For a primitive signed tuple `P` in the identity
component, `[𝔞] ↦ Ψ_𝔞(P)` is a well-defined bijection `DR(𝔣) → 𝒟_{I,S}` intertwining
multiplication by integral ideals with the formal isogenies and their sign actions. -/
theorem deligneRibet_divisionOrbit_bijection (P : PrimitiveDivisionTuple M places)
    (hP : P.component = 1) :
    ∃ φ : DeligneRibet I S → AllDivisionOrbit M places, Function.Bijective φ ∧
      (∀ a : (Ideal (𝓞 F))⁰, φ (DeligneRibet.mk I S a) =
        AllDivisionOrbit.mk M places (P.toDivisionTuple.idealTransport a)) ∧
      ∀ (b : (Ideal (𝓞 F))⁰) (x : DeligneRibet I S),
        φ (DeligneRibet.mk I S b * x) = allOrbitIdealMap b (φ x) := by
  sorry

variable (M places) in
/-- Paper: Complete Lemma III.3.2.2.5 and Proposition III.3.2.2.6, pp. 295, 296. Non-vacuity of the hypotheses: a
primitive signed tuple in the identity component exists (Lemma 6.2). -/
theorem exists_primitiveDivisionTuple_component_one :
    ∃ P : PrimitiveDivisionTuple M places, P.component = 1 := by
  obtain ⟨T, hT⟩ := DivisionOrbit.component_surjective M places 1
  obtain ⟨P, rfl⟩ := DivisionOrbit.mk_surjective M places T
  exact ⟨P, (DivisionOrbit.component_mk M places P).symm.trans hT⟩

end AllAnnihilators

/-- Paper: Complete Definition III.3.2.2.4 and Proposition III.3.2.2.6, pp. 295, 296. Nontriviality witness, as in the
example "three annihilators at level nine" of §7.3: over `ℚ` with `I = (9)` and the real place,
`𝒟_{I,S}` has nine elements (residues `0`, `3, 6` and the six units modulo `9`), matching
`DR(𝔣) = Cl_{(9),∞} ⊔ Cl_{(3),∞} ⊔ Cl_{(1),∞}` of size `6 + 2 + 1`. -/
theorem rationalNineAllOrbitsWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c),
      ∀ I : (Ideal (𝓞 ℚ))⁰, I.val = Ideal.span {(9 : 𝓞 ℚ)} →
        Nonempty (DivisionPlaces ℚ I Set.univ) ∧
          ∀ places : DivisionPlaces ℚ I Set.univ, Nat.card (AllDivisionOrbit M places) = 9 := by
  sorry

/-! ### The generic algebras -/

section GenericComparison

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Proposition III.3.2.2.6, proof, p. 296. Composing `Spec X → Spec B` with
`Spec B → Spec A` gives the same generic ring, since `F ⊗_A B = H`:
`F ⊗_A X ≃ H ⊗_B X` as `F`-algebras for every `B`-algebra `X`. -/
theorem genericFiber_baseChange (X : Type*) [CommRing X] [Algebra (𝓞 H) X] [Algebra (𝓞 F) X]
    [IsScalarTower (𝓞 F) (𝓞 H) X] :
    Nonempty (F ⊗[𝓞 F] X ≃ₐ[F] H ⊗[𝓞 H] X) := by
  let : Algebra X (F ⊗[𝓞 F] X) := Algebra.TensorProduct.rightAlgebra
  let : Algebra X (H ⊗[𝓞 H] X) := Algebra.TensorProduct.rightAlgebra
  have h1 : IsLocalization (Algebra.algebraMapSubmonoid X (𝓞 F)⁰) (F ⊗[𝓞 F] X) :=
    IsLocalization.tensorRight F (𝓞 F)⁰
  have hH : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 H) (𝓞 F)⁰) H :=
    IsIntegralClosure.isLocalization (𝓞 F) F H (𝓞 H)
  have h2 : IsLocalization (Algebra.algebraMapSubmonoid X
      (Algebra.algebraMapSubmonoid (𝓞 H) (𝓞 F)⁰)) (H ⊗[𝓞 H] X) :=
    IsLocalization.tensorRight H (Algebra.algebraMapSubmonoid (𝓞 H) (𝓞 F)⁰)
  rw [Algebra.algebraMapSubmonoid_map_map] at h2
  let φ : F ⊗[𝓞 F] X ≃ₐ[X] H ⊗[𝓞 H] X :=
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid X (𝓞 F)⁰) _ _
  have hcomm : (φ : F ⊗[𝓞 F] X →+* H ⊗[𝓞 H] X).comp (algebraMap F (F ⊗[𝓞 F] X)) =
      algebraMap F (H ⊗[𝓞 H] X) := by
    apply IsLocalization.ringHom_ext (𝓞 F)⁰
    ext a
    have e1 : algebraMap F (F ⊗[𝓞 F] X) (algebraMap (𝓞 F) F a) =
        algebraMap X (F ⊗[𝓞 F] X) (algebraMap (𝓞 F) X a) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one (A := F) a, TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one]
      rfl
    have e2 : algebraMap F (H ⊗[𝓞 H] X) (algebraMap (𝓞 F) F a) =
        algebraMap X (H ⊗[𝓞 H] X) (algebraMap (𝓞 F) X a) := by
      rw [Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H,
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) X,
        Algebra.algebraMap_eq_smul_one (A := H) (algebraMap (𝓞 F) (𝓞 H) a),
        TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      rfl
    simp only [RingHom.comp_apply]
    rw [e1, e2]
    exact φ.commutes _
  exact ⟨AlgEquiv.ofCommutes φ.toRingEquiv fun r ↦ RingHom.congr_fun hcomm r⟩

/-- Paper: Complete Proposition III.3.2.2.6, p. 296, (ADIII 11.2.6). The generic comparison
`F ⊗_A 𝒪(X_{I,S}) ≃ ∏_{J ∣ I} F_{J,S} ≃ F ⊗_A R_A(𝔣)` of `F`-algebras.
Interfaces: `X = 𝒪(X_{I,S})` enters through its canonical generic-fibre specification
`SignedGenericFiber c I S (H ⊗[𝓞 H] X) Ω` of Theorem 4.3(2) (Sec3c), whose decomposition into
`∏_{J ∣ I} F_{J,S}` is `SignedGenericFiber.product_decomposition` of Sec3 / (7.3.4); the signed
ray class fields `F_{J,S}` are intermediate fields of an algebraic closure with the split-prime
characterization `IsSignedRayField`; the ray class algebra `R = R_A(𝔣)` enters through the
decomposition of its generic fibre quoted from Borger–de Smit (§1 and Cor. 9.10), whose factor
indexed by `D ∣ I` is `F_{I/D,S}` (hypotheses `hL`, `eR`). This is a conditional theorem, not a
literature axiom: the cited input is a hypothesis, the conclusion is to be proved. -/
theorem genericAlgebraComparison {g : Ground F H} {c : CoherentGenerators g}
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (Ω : Type*) [Field Ω] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω]
    [IsAlgClosure F Ω] [IsAlgClosure H Ω]
    (K : {J : (Ideal (𝓞 F))⁰ // J.val ∣ I.val} → IntermediateField F Ω)
    (hK : ∀ J, IsSignedRayField J.val S (K J))
    (X : Type*) [CommRing X] [Algebra (𝓞 H) X] [Algebra (𝓞 F) X] [IsScalarTower (𝓞 F) (𝓞 H) X]
    (hX : SignedGenericFiber c I S (H ⊗[𝓞 H] X) Ω)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (L : {D : (Ideal (𝓞 F))⁰ // D.val ∣ I.val} → IntermediateField F Ω)
    (hL : ∀ (D : {D : (Ideal (𝓞 F))⁰ // D.val ∣ I.val}) (J : (Ideal (𝓞 F))⁰),
      I = D.val * J → IsSignedRayField J S (L D))
    (eR : F ⊗[𝓞 F] R ≃ₐ[F] ((D : {D : (Ideal (𝓞 F))⁰ // D.val ∣ I.val}) → L D)) :
    Nonempty (F ⊗[𝓞 F] X ≃ₐ[F] ((J : {J : (Ideal (𝓞 F))⁰ // J.val ∣ I.val}) → K J)) ∧
      Nonempty (((J : {J : (Ideal (𝓞 F))⁰ // J.val ∣ I.val}) → K J) ≃ₐ[F] F ⊗[𝓞 F] R) := by
  classical
  constructor
  · obtain ⟨e0⟩ := genericFiber_baseChange (F := F) (H := H) X
    obtain ⟨K', hK', ⟨e1⟩⟩ := hX.product_decomposition
    have hKeq : ∀ J, (K' J).restrictScalars F = K J := fun J ↦
      (signedRayField_existsUnique F Ω J.val S).unique (hK' J) (hK J)
    have hmem (J) (x : Ω) : x ∈ K' J ↔ x ∈ K J := by
      rw [← hKeq J, IntermediateField.mem_restrictScalars]
    let e2 : ∀ J, K' J ≃ₐ[F] K J := fun J ↦
      { toFun := fun x ↦ ⟨x.1, (hmem J _).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (hmem J _).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨e0.trans ((e1.restrictScalars F).trans (AlgEquiv.piCongrRight e2))⟩
  · have hex (D : {D : (Ideal (𝓞 F))⁰ // D.val ∣ I.val}) :
        ∃ J : {J : (Ideal (𝓞 F))⁰ // J.val ∣ I.val}, I = D.val * J.val := by
      obtain ⟨J, hJ⟩ := D.property
      have hJ0 : J ≠ 0 := by
        rintro rfl
        exact mem_nonZeroDivisors_iff_ne_zero.mp I.property (hJ.trans (mul_zero _))
      exact ⟨⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩, Dvd.intro_left _ hJ.symm⟩,
        Subtype.ext hJ⟩
    choose τ hτ using hex
    have hinv : Function.Involutive τ := by
      intro D
      apply Subtype.ext
      apply Subtype.ext
      have h1 : I.val = D.val.val * (τ D).val.val := congrArg Subtype.val (hτ D)
      have h2 : I.val = (τ D).val.val * (τ (τ D)).val.val := congrArg Subtype.val (hτ (τ D))
      have h0 : (τ D).val.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (τ D).val.property
      exact (mul_left_cancel₀ h0 ((mul_comm _ _).trans (h1.symm.trans h2))).symm
    have hLK : ∀ D, K (τ D) = L D := fun D ↦
      (signedRayField_existsUnique F Ω (τ D).val S).unique (hK (τ D)) (hL D (τ D).val (hτ D))
    exact ⟨((AlgEquiv.piCongrLeft' F (fun J ↦ K J) hinv.toPerm).trans
      (AlgEquiv.piCongrRight fun D ↦ IntermediateField.equivOfEq (hLK D))).trans eR.symm⟩

end GenericComparison

/-- Paper: Complete Proposition III.3.2.2.6, p. 296. Joint non-vacuity witness for all hypotheses of
`genericAlgebraComparison` at the nontrivial modulus `I = (3)`, `S = {∞}` over `ℚ` (`H = ℚ`,
`X = R = 𝓞_ℚ[T]/(T^3 - 1)`, so `ℚ ⊗ X ≃ ℚ × ℚ(ζ_3)`): the two divisors `(1)` and `(3)` have
distinct signed ray class fields `ℚ` and `ℚ(ζ_3)`, so `K` and `L` genuinely differ under the
reindexing `D ↦ I/D`. The generic fibre of `X` carries a `SignedGenericFiber` structure (compare
`threeOrbitFieldWitness` of Sec3). -/
theorem genericAlgebraComparison_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (I : (Ideal (𝓞 ℚ))⁰)
      (K L : {J : (Ideal (𝓞 ℚ))⁰ // J.val ∣ I.val} → IntermediateField ℚ (AlgebraicClosure ℚ)),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      (∀ J, IsSignedRayField J.val Set.univ (K J)) ∧
      (∀ (D : {D : (Ideal (𝓞 ℚ))⁰ // D.val ∣ I.val}) (J : (Ideal (𝓞 ℚ))⁰),
        I = D.val * J → IsSignedRayField J Set.univ (L D)) ∧
      (let X := Polynomial (𝓞 ℚ) ⧸ Ideal.span {(Polynomial.X ^ 3 - 1 : Polynomial (𝓞 ℚ))}
       Nonempty (SignedGenericFiber c I Set.univ (ℚ ⊗[𝓞 ℚ] X) (AlgebraicClosure ℚ)) ∧
         Nonempty (ℚ ⊗[𝓞 ℚ] X ≃ₐ[ℚ] ((D : {D : (Ideal (𝓞 ℚ))⁰ // D.val ∣ I.val}) → L D))) ∧
      ∃ D : {D : (Ideal (𝓞 ℚ))⁰ // D.val ∣ I.val}, K D ≠ L D := by
  sorry

end Masullo.ADIII
