module

public import Masullo.PartIII.Chapter2.GaloisRealization.SignedReduction
import Masullo.PartIII.Chapter2.GaloisRealization.GlobalCharacter_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §§7.1–7.2, pp. 25–27. The character with prescribed Frobenius values and its
point field (Definition 7.1, (7.1.1)–(7.1.2)), surjectivity and normality (Lemma 7.2),
recognition by completely split primes (Lemma 7.3), the split primes of the point field
(Proposition 7.4, (7.1.3)–(7.1.4)), the realization by global class field theory and the
Artin isomorphism (Lemma 7.5, (7.2.1)–(7.2.2)), H_∅ = H (Definition 7.6), the Galois groups
of Lemma 7.7 (7.2.4)–(7.2.5), and complex conjugation and the real places outside S
(Lemma 7.9) (TeX lines 2373–2621). The group-theoretic preliminaries are in Sec7a and §7.3 is
in Sec7.

Encoding. The absolute Galois group Gal(H̄/H) is `Gal(Ω/H)` for a field Ω carrying
compatible F- and H-algebra structures, with its Krull topology; C_{I,S} carries the discrete
topology. An arithmetic Frobenius at a prime 𝔔 of B = 𝒪_H is an element acting as
x ↦ x^{#(B/𝔔)} modulo some prime of the integral closure of B in Ω above 𝔔 (Mathlib's
`IsArithFrobAt`). The ray class field F_{I,S} is not constructed: it enters through the
split-prime interface `IsSignedRayField` of Sec3b, and its Artin map through the Frobenius
interface `IsRayArtinMap` below. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section Sec7bLevelHelpers

variable {K : Type*} [Field K] [NumberField K]

/-- A prime not dividing a nonzero level L is prime to L. -/
private theorem sec7b_mk0_prime_mem {L : (Ideal (𝓞 K))⁰} (w : HeightOneSpectrum (𝓞 K))
    (hw : ¬ w.asIdeal ∣ L.val) :
    FractionalIdeal.mk0 K (primeIdeal w) ∈ idealsPrimeToLevel L := by
  refine Subgroup.subset_closure ⟨primeIdeal w, ?_, rfl⟩
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  exact hw (Ideal.dvd_iff_le.mpr
    ((w.isMaximal.eq_of_le h le_sup_left).symm ▸ (le_sup_right : L.val ≤ _)))

/-- The primes dividing a nonzero level form a finite set. -/
private theorem sec7b_finite_dvd (L : (Ideal (𝓞 K))⁰) :
    {w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ L.val}.Finite :=
  Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.mp L.property)

/-- A fractional ideal prime to L has valuation zero at every prime dividing L. -/
private theorem sec7b_count_eq_zero_of_mem {L : (Ideal (𝓞 K))⁰}
    {b : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hb : b ∈ idealsPrimeToLevel L)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal ∣ L.val) :
    FractionalIdeal.count K w (b : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    have hJ0 : J.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp J.property
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal K w hJ0]
    by_contra hne
    have hdvd : w.asIdeal ∣ J.val :=
      (Associates.count_ne_zero_iff_dvd hJ0 w.irreducible).mp (by exact_mod_cast hne)
    have htop := Ideal.isCoprime_iff_sup_eq.mp hJ
    exact w.isPrime.ne_top (top_le_iff.mp (htop ▸ sup_le (Ideal.le_of_dvd hdvd)
      (Ideal.le_of_dvd hw)))
  | one => rw [Units.val_one, FractionalIdeal.count_one]
  | mul x y _ _ hx hy =>
    rw [Units.val_mul, FractionalIdeal.count_mul K w x.ne_zero y.ne_zero, hx, hy, add_zero]
  | inv x _ hx => rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hx, neg_zero]

/-- A unit fractional ideal with valuation zero at every prime of a set T is a product of
integer powers of primes outside T. -/
private theorem sec7b_mem_closure_primes (T : Set (HeightOneSpectrum (𝓞 K)))
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hb : ∀ w ∈ T, FractionalIdeal.count K w (b : FractionalIdeal (𝓞 K)⁰ K) = 0) :
    b ∈ Subgroup.closure {x | ∃ w ∉ T, FractionalIdeal.mk0 K (primeIdeal w) = x} := by
  classical
  have hfin := Filter.eventually_cofinite.mp
    (FractionalIdeal.finite_factors (K := K) (b : FractionalIdeal (𝓞 K)⁰ K))
  set s := hfin.toFinset
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v
        (b : FractionalIdeal (𝓞 K)⁰ K)) ⊆ s := by
    intro v hv
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h0
    rw [Function.mem_mulSupport, h0, zpow_zero] at hv
    exact hv rfl
  have key : b = ∏ v ∈ s, FractionalIdeal.mk0 K (primeIdeal v) ^
      FractionalIdeal.count K v (b : FractionalIdeal (𝓞 K)⁰ K) := by
    refine Units.ext ?_
    rw [Units.coe_prod]
    conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K b.ne_zero]
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0]
    rfl
  rw [key]
  refine Subgroup.prod_mem _ fun v hv ↦ Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) _
  refine ⟨v, fun hvT ↦ ?_, rfl⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
  exact hv (hb v hvT)

/-- A nonzero element of v-adic valuation one generates a fractional ideal of valuation zero
at v. -/
private theorem sec7b_count_spanSingleton_eq_zero (v : HeightOneSpectrum (𝓞 K)) {y : K}
    (hy : y ≠ 0) (hv : v.valuation K y = 1) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ y) = 0 := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hdR : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hd0 : algebraMap (𝓞 K) K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hdR
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hy
    exact hy rfl
  have hspan : ∀ x : 𝓞 K, x ≠ 0 → (Ideal.span {x} : Ideal (𝓞 K)) ≠ 0 := fun x hx ↦
    (Ideal.span_singleton_eq_bot.not).mpr hx
  have hmul : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K d) *
      ((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰), div_mul_cancel₀ _ hd0]
  have hc := FractionalIdeal.count_mul K v
    ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr hy)
    ((FractionalIdeal.coeIdeal_ne_zero).mpr (hspan d hdR))
  rw [hmul, FractionalIdeal.count_coeIdeal K v (hspan n hn0),
    FractionalIdeal.count_coeIdeal K v (hspan d hdR)] at hc
  have hval : v.intValuation n = v.intValuation d := by
    have e := congrArg (v.valuation K) (div_mul_cancel₀ (algebraMap (𝓞 K) K n) hd0).symm
    rw [map_mul, hv, one_mul] at e
    exact (HeightOneSpectrum.valuation_of_algebraMap v n).symm.trans
      (e.trans (HeightOneSpectrum.valuation_of_algebraMap v d))
  rw [HeightOneSpectrum.intValuation_if_neg _ hn0,
    HeightOneSpectrum.intValuation_if_neg _ hdR] at hval
  have := WithZero.exp_injective hval
  omega

end Sec7bLevelHelpers

section Sec7bGaloisHelpers

variable {H : Type*} [Field H] [NumberField H] {Ω : Type*} [Field Ω] [Algebra H Ω]

/-- The ring of integers of H is the ring of Gal(H̄/H)-invariants of its integral closure in
an algebraic closure H̄ = Ω. -/
private theorem sec7b_isInvariant [IsAlgClosure H Ω] :
    Algebra.IsInvariant (𝓞 H) (integralClosure (𝓞 H) Ω) Gal(Ω/H) := by
  refine ⟨fun b hb ↦ ?_⟩
  have hfix : ∀ f : Gal(Ω/H), f (b : Ω) = b := fun f ↦ congrArg Subtype.val (hb f)
  obtain ⟨h, hh⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : Ω)).mpr hfix
  have hint : IsIntegral (𝓞 H) h := by
    have := b.2
    rw [← hh] at this
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (𝓞 H) H Ω)
      (algebraMap H Ω).injective).mp this
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hh]
  rfl

/-- Galois theory for a continuous character of Gal(H̄/H) with discrete target: the fixed
field of its kernel is finite Galois over H with Galois group Gal(H̄/H)/ker ρ. -/
private theorem sec7b_fixedField_ker [IsAlgClosure H Ω] {G : Type*} [Group G]
    (ρ : Gal(Ω/H) →* G) (hcont : @Continuous _ _ _ ⊥ ρ) :
    FiniteDimensional H (IntermediateField.fixedField ρ.ker) ∧
      IsGalois H (IntermediateField.fixedField ρ.ker) ∧
      Nonempty (Gal(IntermediateField.fixedField ρ.ker/H) ≃* Gal(Ω/H) ⧸ ρ.ker) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hopen : IsOpen (ρ.ker : Set Gal(Ω/H)) := by
    have h := hcont.isOpen_preimage {1} (isOpen_discrete _)
    convert h using 1
    exact Set.ext fun _ ↦ MonoidHom.mem_ker
  let K₀ : ClosedSubgroup Gal(Ω/H) := ⟨ρ.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have : K₀.Normal := ρ.normal_ker
  have hfix : (IntermediateField.fixedField ρ.ker).fixingSubgroup = ρ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField K₀
  have hopen' : IsOpen (IntermediateField.fixedField ρ.ker).fixingSubgroup.carrier := by
    rw [hfix]
    exact hopen
  have hnormal : (IntermediateField.fixedField ρ.ker).fixingSubgroup.Normal := by
    rw [hfix]
    exact ρ.normal_ker
  exact ⟨(InfiniteGalois.isOpen_iff_finite _).mp hopen',
    (InfiniteGalois.normal_iff_isGalois _).mp hnormal,
    ⟨(InfiniteGalois.normalAutEquivQuotient K₀).symm⟩⟩

end Sec7bGaloisHelpers

section Realization

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {Ω : Type*} [Field Ω] [Algebra H Ω]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.2.5.1.1, p. 268. σ ∈ Gal(H̄/H) is an arithmetic Frobenius element at the
prime 𝔔 = w of B: for some prime of the integral closure of B in Ω lying over 𝔔, σ acts on
that integral closure as x ↦ x^{#(B/𝔔)} modulo the prime. -/
@[expose] def IsFrobeniusAbove (σ : Gal(Ω/H)) (w : HeightOneSpectrum (𝓞 H)) : Prop :=
  ∃ Q : Ideal (integralClosure (𝓞 H) Ω), Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
    IsArithFrobAt (𝓞 H) σ Q

/-- Paper: Complete Definition III.2.5.1.1, p. 268. Non-vacuity: every prime of B has an arithmetic Frobenius
element in Gal(H̄/H). -/
theorem exists_isFrobeniusAbove [IsAlgClosure H Ω] (w : HeightOneSpectrum (𝓞 H)) :
    ∃ σ : Gal(Ω/H), IsFrobeniusAbove σ w := by
  classical
  have hfaith : FaithfulSMul (𝓞 H) (integralClosure (𝓞 H) Ω) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab ↦ ?_
    have h := congrArg Subtype.val hab
    have hinj : Function.Injective (algebraMap (𝓞 H) Ω) := by
      rw [IsScalarTower.algebraMap_eq (𝓞 H) H Ω]
      exact (algebraMap H Ω).injective.comp RingOfIntegers.coe_injective
    exact hinj h
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure (𝓞 H) Ω) w.asIdeal
  -- Gal(H̄/H) is profinite and acts continuously on the discrete ring of integers of H̄
  let _ : TopologicalSpace (integralClosure (𝓞 H) Ω) := ⊥
  have : DiscreteTopology (integralClosure (𝓞 H) Ω) := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω/H) (integralClosure (𝓞 H) Ω) :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
      convert stabilizer_isOpen_of_isIntegral (K := H) (x : Ω) using 2
      ext g
      simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff]
      rfl
  have := sec7b_isInvariant (H := H) (Ω := Ω)
  -- lift the q-power Frobenius of the (algebraic) residue extension to the decomposition group
  have hsurj := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω/H)) w.asIdeal Q
  let _ := Ideal.Quotient.field w.asIdeal
  let _ := Ideal.Quotient.field Q
  have : Finite (𝓞 H ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  let _ : Fintype (𝓞 H ⧸ w.asIdeal) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := hsurj
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 H ⧸ w.asIdeal) (integralClosure (𝓞 H) Ω ⧸ Q))
  refine ⟨σ.val, Q, hQ.isPrime, hQw, fun x ↦ ?_⟩
  rw [← Ideal.Quotient.eq, map_pow]
  have h := congrArg (fun e ↦ e (Ideal.Quotient.mk Q x)) hσ
  simp only [Ideal.Quotient.stabilizerHom_apply,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at h
  rw [← Ideal.over_def Q w.asIdeal, Nat.card_eq_fintype_card]
  exact h

/-- Paper: Complete Definition III.2.5.1.1, (III.2.5.1.2)–(III.2.5.1.3), p. 268. A realization of the signed ideal action
over H: a continuous character ρ_{I,S} : Gal(H̄/H) → C_{I,S} (Krull topology on the source,
discrete topology on the finite target) whose value at every arithmetic Frobenius element at a
prime 𝔔 of B is the value (5.2.5) Θ_{I,S}(𝔔) = [(ξ_v mod I, sgn_S(ξ_v))], for all 𝔔 prime
to IB outside a finite set T.
Deviation: the prescribed value is written as Θ_{I,S}(𝔔), which equals the right side of
(5.2.5) by `normCharacter_prime`; this avoids fixing a coherent family. -/
@[expose] def IsSignedRealization (g : Ground F H) (ρ : Gal(Ω/H) →* SignedResidueClass I S) :
    Prop :=
  @Continuous _ _ _ ⊥ ρ ∧
    ∃ T : Finset (HeightOneSpectrum (𝓞 H)), ∀ w ∉ T,
      ∀ (hw : FractionalIdeal.mk0 H (primeIdeal w) ∈ idealsPrimeToLevel (extendedLevel H I))
        (σ : Gal(Ω/H)), IsFrobeniusAbove σ w → ρ σ = normCharacter I S g ⟨_, hw⟩

variable {I S}

/-- Paper: Complete Definition III.2.5.1.1, (III.2.5.1.3), p. 268. The point field L = H̄^{ker ρ} of a character of
Gal(H̄/H). -/
@[expose] def realizationField {G : Type*} [Group G] (ρ : Gal(Ω/H) →* G) : IntermediateField H Ω :=
  IntermediateField.fixedField ρ.ker

/-- Paper: Complete Definition III.2.5.1.1, (III.2.5.1.3), p. 268. The point field is the fixed field of the kernel. -/
theorem realizationField_def {G : Type*} [Group G] (ρ : Gal(Ω/H) →* G) :
    realizationField ρ = IntermediateField.fixedField ρ.ker :=
  rfl

/-- Paper: Complete Lemma III.2.5.1.2, p. 268. Every realization ρ_{I,S} is surjective. The paper's proof uses
Lemma 5.8 (`normCharacter_surjective_avoiding`, proved upstream in `Sec5`). -/
theorem IsSignedRealization.surjective [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    Function.Surjective ρ := by
  classical
  obtain ⟨T, hT⟩ := hρ.2
  set T' : Set (HeightOneSpectrum (𝓞 H)) :=
    ↑T ∪ {w | w.asIdeal ∣ (extendedLevel H I).val} with hT'
  set G := Subgroup.closure {x | ∃ w ∉ T', FractionalIdeal.mk0 H (primeIdeal w) = x}
  have hG : G ≤ idealsPrimeToLevel (extendedLevel H I) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact sec7b_mk0_prime_mem w fun h ↦ hw (Or.inr h)
  -- on G the norm character takes values in the image of ρ (Frobenius values, (7.1.2))
  have hval : ∀ x (hx : x ∈ G), normCharacter I S g ⟨x, hG hx⟩ ∈ ρ.range := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨σ, hσ⟩ := exists_isFrobeniusAbove (Ω := Ω) w
      exact ⟨σ, hT w (fun h ↦ hw (Or.inl h)) _ σ hσ⟩
    | one =>
      have h1 : (⟨1, hG (one_mem G)⟩ : idealsPrimeToLevel (extendedLevel H I)) = 1 := rfl
      rw [h1, map_one]
      exact one_mem _
    | mul x y hx hy ihx ihy =>
      have hxy : (⟨x * y, hG (mul_mem hx hy)⟩ : idealsPrimeToLevel (extendedLevel H I)) =
          ⟨x, hG hx⟩ * ⟨y, hG hy⟩ := rfl
      rw [hxy, map_mul]
      exact mul_mem ihx ihy
    | inv x hx ih =>
      have hinv : (⟨x⁻¹, hG (inv_mem hx)⟩ : idealsPrimeToLevel (extendedLevel H I)) =
          (⟨x, hG hx⟩)⁻¹ := rfl
      rw [hinv, map_inv]
      exact inv_mem ih
  intro c
  obtain ⟨y, hy, hyT, rfl⟩ := normCharacter_surjective_avoiding I S g c
    (T.filter fun w ↦ ¬ w.asIdeal ∣ (extendedLevel H I).val)
    (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  -- Lemma 5.8: (y) is supported away from T and the primes of IB
  have hmem : toPrincipalIdeal (𝓞 H) H y ∈ G := by
    refine sec7b_mem_closure_primes T' _ fun w hw ↦ ?_
    by_cases hdvd : w.asIdeal ∣ (extendedLevel H I).val
    · exact sec7b_count_eq_zero_of_mem hy w hdvd
    · have hwT : w ∈ T := by
        rcases hw with hw | hw
        · exact hw
        · exact absurd hw hdvd
      rw [coe_toPrincipalIdeal]
      exact sec7b_count_spanSingleton_eq_zero w y.ne_zero
        (hyT w (Finset.mem_filter.mpr ⟨hwT, hdvd⟩))
  exact hval _ hmem

/-- Paper: Complete Lemma III.2.5.1.2, p. 268. [L : H] = |C_{I,S}| for the point field L of a realization. -/
theorem IsSignedRealization.finrank_eq [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    Module.finrank H (realizationField ρ) = Nat.card (SignedResidueClass I S) := by
  obtain ⟨hfin, hgal, ⟨e⟩⟩ := sec7b_fixedField_ker ρ hρ.1
  rw [realizationField_def, ← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hρ.surjective).toEquiv]

section CharacterComparison

/-- The inclusion of the ring of integers of an intermediate field into the integral closure. -/
private def sec7b_incl (L : IntermediateField H Ω) [NumberField L] :
    𝓞 L →+* integralClosure (𝓞 H) Ω :=
  ((algebraMap L Ω).comp (algebraMap (𝓞 L) L)).codRestrict (integralClosure (𝓞 H) Ω) fun x ↦
    ((RingOfIntegers.isIntegral_coe x).algebraMap (B := Ω)).tower_top

private theorem sec7b_incl_coe (L : IntermediateField H Ω) [NumberField L] (x : 𝓞 L) :
    ((sec7b_incl L x : integralClosure (𝓞 H) Ω) : Ω) = ((x : L) : Ω) := rfl

private theorem sec7b_incl_algebraMap (L : IntermediateField H Ω) [NumberField L] (a : 𝓞 H) :
    sec7b_incl L (algebraMap (𝓞 H) (𝓞 L) a) = algebraMap (𝓞 H) (integralClosure (𝓞 H) Ω) a := by
  apply Subtype.ext
  rw [sec7b_incl_coe]
  rfl

/-- Restriction of an arithmetic Frobenius element of Gal(H̄/H) to a finite Galois subfield. -/
private theorem sec7b_restrict_frob [IsAlgClosure H Ω] (L : IntermediateField H Ω) [NumberField L]
    [IsGalois H L] (w : HeightOneSpectrum (𝓞 H)) (τ : Gal(Ω/H))
    (Q : Ideal (integralClosure (𝓞 H) Ω)) [Q.IsPrime] (hQ : Q.LiesOver w.asIdeal)
    (hτ : IsArithFrobAt (𝓞 H) τ Q) :
    (Q.comap (sec7b_incl L)).LiesOver w.asIdeal ∧
      IsArithFrobAt (𝓞 H) (AlgEquiv.restrictNormalHom L τ) (Q.comap (sec7b_incl L)) := by
  have hunder : (Q.comap (sec7b_incl L)).under (𝓞 H) = Q.under (𝓞 H) := by
    ext a
    simp only [Ideal.under_def, Ideal.mem_comap, sec7b_incl_algebraMap]
  refine ⟨⟨by rw [hunder]; exact hQ.over⟩, fun x ↦ ?_⟩
  have h := hτ (sec7b_incl L x)
  rw [hunder, Ideal.mem_comap, map_sub, map_pow]
  convert h using 2
  apply Subtype.ext
  rw [sec7b_incl_coe]
  exact AlgEquiv.restrictNormal_commutes τ L (x : L)

open NumberField.Chebotarev

private theorem sec7b_fixing_ker [IsAlgClosure H Ω] {G : Type*} [Group G]
    {φ : Gal(Ω/H) →* G} (hc : @Continuous _ _ _ ⊥ φ) :
    (realizationField φ).fixingSubgroup = φ.ker := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hopen : IsOpen (φ.ker : Set Gal(Ω/H)) := by
    convert hc.isOpen_preimage {1} (isOpen_discrete _) using 1
    exact Set.ext fun _ ↦ MonoidHom.mem_ker
  exact InfiniteGalois.fixingSubgroup_fixedField
    (⟨φ.ker, Subgroup.isClosed_of_isOpen _ hopen⟩ : ClosedSubgroup Gal(Ω/H))

private theorem sec7b_restrict_eq_one [IsAlgClosure H Ω] {G : Type*} [Group G]
    {φ : Gal(Ω/H) →* G} (hc : @Continuous _ _ _ ⊥ φ) [IsGalois H (realizationField φ)]
    (σ : Gal(Ω/H)) :
    σ.restrictNormal (realizationField φ) = 1 ↔ φ σ = 1 := by
  rw [← MonoidHom.mem_ker, ← sec7b_fixing_ker hc, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro he x hx
    have h := σ.restrictNormal_commutes (realizationField φ) ⟨x, hx⟩
    rw [he] at h
    exact h.symm
  · intro h
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((σ.restrictNormal_commutes (realizationField φ) x).trans (h x x.property))

/-- Apply Chebotarev to the fixed field of the kernel of the ratio. Each conjugacy class
contains a Frobenius outside the exceptional set, and each such Frobenius acts trivially. -/
private theorem sec7b_eq_of_frobenius [IsAlgClosure H Ω] {G : Type*} [CommGroup G]
    (ρ ρ' : Gal(Ω/H) →* G) (hc : @Continuous _ _ _ ⊥ ρ) (hc' : @Continuous _ _ _ ⊥ ρ')
    (T : Set (HeightOneSpectrum (𝓞 H))) (hT : T.Finite)
    (h : ∀ w ∉ T, ∀ σ : Gal(Ω/H), IsFrobeniusAbove σ w → ρ σ = ρ' σ) : ρ = ρ' := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let φ := ρ / ρ'
  have hφ : Continuous φ := hc.div' hc'
  let L := realizationField φ
  have hfin : FiniteDimensional H L := (sec7b_fixedField_ker φ hφ).1
  have hgal : IsGalois H L := (sec7b_fixedField_ker φ hφ).2.1
  have : NumberField L := NumberField.of_module_finite H L
  apply MonoidHom.ext
  intro σ
  obtain ⟨w, hwC, hwT⟩ := ((infinite_frobeniusPrimeSet H L
    (ConjClasses.mk (σ.restrictNormal L))).sdiff hT).nonempty
  obtain ⟨τ, Q, hQp, hQw, hτ⟩ := exists_isFrobeniusAbove (Ω := Ω) w
  obtain ⟨hPw, hτL⟩ := sec7b_restrict_frob L w τ Q hQw hτ
  have hur : ∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver w.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 H) P := fun P _ _ ↦ isUnramifiedAt_of_mem_frobeniusPrimeSet hwC P
  have hmem := mem_frobeniusPrimeSet_mk_of_isArithFrobAt (𝔭 := w) hur
    (Q.comap (sec7b_incl L)) hτL
  have he : AlgEquiv.restrictNormalHom L τ = 1 :=
    (sec7b_restrict_eq_one hφ τ).mpr (div_eq_one.mpr (h w hwT τ ⟨Q, hQp, hQw, hτ⟩))
  rw [he] at hmem
  apply div_eq_one.mp
  apply (sec7b_restrict_eq_one hφ σ).mp
  apply isConj_one_right.mp
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hmem hwC

open scoped Pointwise

variable [Algebra F Ω] [IsScalarTower F H Ω] [IsGalois F H]

private def sec7b_conj (γ : Gal(Ω/F)) : Gal(Ω/H) ≃* Gal(Ω/H) :=
  RingEquiv.algAutCongr (γ.restrictNormal H).toRingEquiv γ.toRingEquiv
    (fun y ↦ (γ.restrictNormal_commutes H y).symm)

private theorem sec7b_conj_apply (γ : Gal(Ω/F)) (σ : Gal(Ω/H)) (x : Ω) :
    sec7b_conj γ σ x = γ (σ (γ.symm x)) :=
  RingEquiv.algAutCongr_apply _ _ _ _ _

private theorem sec7b_conj_continuous [IsAlgClosure H Ω] [IsAlgClosure F Ω] (γ : Gal(Ω/F)) :
    Continuous (sec7b_conj (H := H) γ) := by
  have hc := AlgEquiv.continuous_restrictScalarsHomTC F H Ω
  have hi := hc.isClosedEmbedding (AlgEquiv.restrictScalars_injective F)
  apply hi.isEmbedding.continuous_iff.mpr
  refine (γ.continuous_autCongr.comp hc).congr fun σ ↦ AlgEquiv.ext fun x ↦ ?_
  exact (sec7b_conj_apply γ σ x).symm

/-- Conjugate a prime of the integral closure by pulling back along γ⁻¹. -/
private theorem sec7b_conj_frob (γ : Gal(Ω/F)) {σ : Gal(Ω/H)}
    {w : HeightOneSpectrum (𝓞 H)} (h : IsFrobeniusAbove σ w) :
    IsFrobeniusAbove (sec7b_conj γ σ) (γ.restrictNormal H • w) := by
  obtain ⟨Q, hQ, hQw, hf⟩ := h
  let δ := γ.restrictNormal H
  let e := RingOfIntegers.mapAlgEquiv δ
  have hcomm : (algebraMap (𝓞 H) Ω).comp e.symm.toRingHom =
      γ.symm.toRingHom.comp (algebraMap (𝓞 H) Ω) := by
    ext a
    apply γ.injective
    exact ((γ.restrictNormal_commutes H (δ.symm a)).symm.trans
      (congrArg (algebraMap H Ω) (δ.apply_symm_apply a))).trans (γ.apply_symm_apply _).symm
  let f : integralClosure (𝓞 H) Ω →+* integralClosure (𝓞 H) Ω :=
    (γ.symm.toRingHom.comp (integralClosure (𝓞 H) Ω).val.toRingHom).codRestrict _
      fun x ↦ IsIntegral.map_of_comp_eq _ _ hcomm x.property
  have hfw : (Q.comap f).LiesOver (δ • w).asIdeal := by
    constructor
    rw [HeightOneSpectrum.asIdeal_smul_eq_comap, hQw.over]
    ext a
    exact Iff.of_eq (congrArg (fun b ↦ b ∈ Q) (Subtype.ext (RingHom.congr_fun hcomm a)))
  refine ⟨Q.comap f, inferInstance, hfw, fun x ↦ ?_⟩
  have hcard : Nat.card (𝓞 H ⧸ (Q.comap f).under (𝓞 H)) = Nat.card (𝓞 H ⧸ Q.under (𝓞 H)) := by
    rw [← hfw.over, ← hQw.over, ← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard,
      HeightOneSpectrum.asIdeal_smul, Ideal.absNorm_smul]
  rw [hcard, Ideal.mem_comap, map_sub, map_pow]
  convert hf (f x) using 2
  apply Subtype.ext
  exact (congrArg γ.symm (sec7b_conj_apply γ σ x)).trans (γ.symm_apply_apply _)

private theorem sec7b_conj_invariant [IsAlgClosure H Ω] [IsAlgClosure F Ω]
    {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) (γ : Gal(Ω/F)) :
    ρ = ρ.comp (sec7b_conj γ).toMonoidHom := by
  let _ : TopologicalSpace (SignedResidueClass I S) := ⊥
  obtain ⟨hc, T, hT⟩ := hρ
  let U := (T : Set (HeightOneSpectrum (𝓞 H))) ∪ {w | w.asIdeal ∣ (extendedLevel H I).val}
  have hU : U.Finite := T.finite_toSet.union (sec7b_finite_dvd _)
  let δ := γ.restrictNormal H
  refine sec7b_eq_of_frobenius _ _ hc (hc.comp (sec7b_conj_continuous γ))
    (U ∪ (δ • ·) ⁻¹' U) (hU.union (hU.preimage (MulAction.injective δ).injOn)) ?_
  intro w hw σ hσ
  have h₁ : w ∉ U := fun h ↦ hw (Or.inl h)
  have h₂ : δ • w ∉ U := fun h ↦ hw (Or.inr h)
  have hw₁ := sec7b_mk0_prime_mem (L := extendedLevel H I) w fun h ↦ h₁ (Or.inr h)
  have hw₂ := sec7b_mk0_prime_mem (L := extendedLevel H I) (δ • w) fun h ↦ h₂ (Or.inr h)
  refine (hT w (fun h ↦ h₁ (Or.inl h)) hw₁ σ hσ).trans (Eq.trans ?_
    (hT (δ • w) (fun h ↦ h₂ (Or.inl h)) hw₂ _ (sec7b_conj_frob γ hσ)).symm)
  obtain ⟨α, hα⟩ := fractionalNorm_isPrincipal g (FractionalIdeal.mk0 H (primeIdeal w))
  have hmem := fractionalNorm_mem_idealsPrimeToLevel I g _ hw₁
  rw [hα] at hmem
  obtain ⟨x, hx⟩ := exists_residue_of_mem I α hmem
  have hs : HasSignedResidue I S α x (modulusSigns S α) := ⟨hx, rfl⟩
  refine (normCharacter_apply I S g ⟨_, hw₁⟩ α x _ hα hs).trans
    (normCharacter_apply I S g ⟨_, hw₂⟩ α x _ ?_ hs).symm
  rw [← hα]
  apply Units.ext
  rw [fractionalNorm_mk0, fractionalNorm_mk0]
  exact congrArg (fun J : Ideal (𝓞 F) ↦ (J : FractionalIdeal (𝓞 F)⁰ F))
    ((congrArg (Ideal.relNorm (𝓞 F)) (HeightOneSpectrum.asIdeal_smul δ w)).trans
      (Ideal.relNorm_smul (𝓞 F) δ w.asIdeal))

end CharacterComparison

/-- Paper: Complete Lemma III.2.5.1.2, p. 268. The point field L of a realization is Galois over F. -/
theorem IsSignedRealization.isGalois [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]
    {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) :
    IsGalois F ((realizationField ρ).restrictScalars F) := by
  have : IsGalois F H := g.abelian.toIsGalois
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  refine isGalois_iff.mpr ⟨inferInstance, IntermediateField.normal_iff_forall_map_le'.mpr ?_⟩
  rintro γ _ ⟨x, hx, rfl⟩ σ
  have hk : sec7b_conj γ.symm σ.val ∈ ρ.ker := by
    rw [MonoidHom.mem_ker]
    exact (DFunLike.congr_fun (sec7b_conj_invariant hρ γ.symm) σ.val).symm.trans σ.property
  have he : sec7b_conj γ.symm σ.val x = x :=
    (hx : x ∈ IntermediateField.fixedField ρ.ker) ⟨_, hk⟩
  rw [sec7b_conj_apply] at he
  exact γ.symm_apply_eq.mp he

section Recognition

open NumberField.Chebotarev

variable [Algebra F Ω]

private theorem sec7b_split_iff_fixes (K L : IntermediateField F Ω) (hle : K ≤ L)
    [FiniteDimensional F K] [IsGalois F K] [NumberField L] [IsGalois F L]
    {v : HeightOneSpectrum (𝓞 F)} {σ : Gal(L/F)}
    (hv : v ∈ frobeniusPrimeSet F L (ConjClasses.mk σ)) :
    (v.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K ↔
      ∀ x : K, σ (IntermediateField.inclusion hle x) = IntermediateField.inclusion hle x := by
  let : Algebra K L := RingHom.toAlgebra (IntermediateField.inclusion hle)
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField K := NumberField.of_module_finite F K
  have hres : v ∈ frobeniusPrimeSet F K (ConjClasses.mk (σ.restrictNormal K)) :=
    frobeniusPrimeSet_subset_map_restrictNormalHom (M := K) _ hv
  rw [← mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank]
  constructor
  · intro hs x
    have heq : ConjClasses.mk (1 : Gal(K/F)) = ConjClasses.mk (σ.restrictNormal K) := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hs hres
    have he := isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    exact (σ.restrictNormal_commutes K x).symm.trans (by rw [he]; rfl)
  · intro hfix
    have he : σ.restrictNormal K = 1 := by
      apply AlgEquiv.ext
      intro x
      exact (algebraMap K L).injective ((σ.restrictNormal_commutes K x).trans (hfix x))
    rw [he] at hres
    exact hres

/-- In the compositum, an automorphism fixing K' has a Frobenius prime splitting in K'.
By hypothesis it then fixes K as well. -/
private theorem sec7b_le_of_split (K K' : IntermediateField F Ω)
    [FiniteDimensional F K] [FiniteDimensional F K'] [IsGalois F K] [IsGalois F K']
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, (v.asIdeal.primesOver (𝓞 K')).ncard = Module.finrank F K' →
      (v.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K) : K ≤ K' := by
  let L := K ⊔ K'
  have h₁ : K ≤ L := le_sup_left
  have h₂ : K' ≤ L := le_sup_right
  let : Algebra K' L := RingHom.toAlgebra (IntermediateField.inclusion h₂)
  have : IsScalarTower F K' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField L := NumberField.of_module_finite F L
  have : IsGalois K' L := IsGalois.tower_top_of_isGalois F K' L
  intro x hx
  have hmem : IntermediateField.inclusion h₁ ⟨x, hx⟩ ∈ Set.range (algebraMap K' L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨v, hv, hvT⟩ := ((infinite_frobeniusPrimeSet F L
      (ConjClasses.mk (σ.restrictScalars F))).sdiff T.finite_toSet).nonempty
    have hs := (sec7b_split_iff_fixes K' L h₂ hv).mpr (fun y ↦ σ.commutes y)
    exact (sec7b_split_iff_fixes K L h₁ hv).mp (h v hvT hs) ⟨x, hx⟩
  obtain ⟨y, hy⟩ := hmem
  have he : y.val = x := congrArg (fun z : L ↦ (z : Ω)) hy
  exact he ▸ y.property

end Recognition

/-- Paper: Complete Lemma III.2.5.1.3, p. 268. Two finite Galois extensions K, K' of F inside F̄ with the same
completely split primes outside a finite set T coincide. A prime splits completely in K when
it has [K : F] primes above it in 𝒪_K. -/
theorem eq_of_splitsCompletely_iff [Algebra F Ω] (K K' : IntermediateField F Ω)
    [FiniteDimensional F K] [FiniteDimensional F K'] [IsGalois F K] [IsGalois F K']
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, ((v.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K ↔
      (v.asIdeal.primesOver (𝓞 K')).ncard = Module.finrank F K')) :
    K = K' := by
  exact le_antisymm (sec7b_le_of_split K K' T fun v hv ↦ (h v hv).mpr)
    (sec7b_le_of_split K' K T fun v hv ↦ (h v hv).mp)

section Splitting

open NumberField.Chebotarev

private theorem sec7b_ray_mk0 (J : (Ideal (𝓞 F))⁰) :
    IsRayPrincipal I S (FractionalIdeal.mk0 F J) ↔
      ∃ a : 𝓞 F, Ideal.span {a} = J.val ∧ a - 1 ∈ I.val ∧
        ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a := by
  constructor
  · rintro ⟨z, hz, hpos, b, d, -, hd, hb, hbd⟩
    have he := congrArg Units.val hz
    rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] at he
    have hmem := FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (z : F)
    rw [he, FractionalIdeal.mem_coeIdeal] at hmem
    obtain ⟨a, -, ha⟩ := hmem
    refine ⟨a, FractionalIdeal.coeIdeal_injective (K := F) ?_, ?_, ?_⟩
    · dsimp only
      rw [FractionalIdeal.coeIdeal_span_singleton, ha, he]
    · have hab : a * d = b := by
        apply IsFractionRing.injective (𝓞 F) F
        rw [map_mul, ha]
        exact hb.symm
      rw [← Ideal.Quotient.eq]
      apply hd.mul_right_cancel
      rw [← map_mul, hab, map_one, one_mul, Ideal.Quotient.eq]
      exact hbd
    · intro τ hτ
      rw [RingOfIntegers.coe_eq_algebraMap, ha]
      exact hpos τ hτ
  · rintro ⟨a, ha, hcong, hpos⟩
    have ha0 : a ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero J.property
      (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
    let z := Units.mk0 (algebraMap (𝓞 F) F a)
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr ha0)
    refine ⟨z, Units.ext ?_, hpos, a, 1, one_ne_zero, by rw [map_one]; exact isUnit_one, ?_, hcong⟩
    · rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, ← ha,
        FractionalIdeal.coeIdeal_span_singleton]
      rfl
    · rw [RingOfIntegers.coe_eq_algebraMap (1 : 𝓞 F), map_one, mul_one]
      rfl

private theorem sec7b_norm_eq_one_iff (g : Ground F H)
    (b : idealsPrimeToLevel (extendedLevel H I)) :
    normCharacter I S g b = 1 ↔ IsRayPrincipal I S (fractionalNorm F b.val) := by
  obtain ⟨α, hα⟩ := fractionalNorm_isPrincipal g b.val
  have hmem := fractionalNorm_mem_idealsPrimeToLevel I g _ b.property
  rw [hα] at hmem
  obtain ⟨x, hx⟩ := exists_residue_of_mem I α hmem
  have hs : HasSignedResidue I S α x (modulusSigns S α) := ⟨hx, rfl⟩
  rw [normCharacter_apply I S g b α x _ hα hs]
  refine (QuotientGroup.eq_one_iff (N := (signedUnitHom I S).range) _).trans ?_
  rw [← rayDelta_ker, MonoidHom.mem_ker, rayDelta_apply I S α x _ hs,
    RayClassGroup.mk_eq_one_iff, hα]

private theorem sec7b_frob_ground {L : Type*} [Field L] [NumberField L] [Algebra F L]
    [Algebra H L] [IsScalarTower F H L] (g : Ground F H) [IsGalois F H]
    (v : HeightOneSpectrum (𝓞 F)) {P : Ideal (𝓞 L)} [P.IsPrime] [P.LiesOver v.asIdeal]
    {σ : Gal(L/F)} (hσ : IsArithFrobAt (𝓞 F) σ P) :
    σ.restrictNormal H = g.artin (ClassGroup.mk0 (primeIdeal v)) := by
  have hw := Ideal.LiesOver.tower_bot P (P.under (𝓞 H)) v.asIdeal
  let w : HeightOneSpectrum (𝓞 H) :=
    ⟨_, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot (P.under (𝓞 H))⟩
  have : Algebra.IsUnramifiedAt (𝓞 F) (P.under (𝓞 H)) := g.unramified w
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσ.restrictNormal (g.arithmetic v w hw)

private theorem sec7b_split_principal {L : Type*} [Field L] [NumberField L] [Algebra F L]
    [Algebra H L] [IsScalarTower F H L] [IsGalois F L] (g : Ground F H)
    (v : HeightOneSpectrum (𝓞 F))
    (hs : (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank F L) :
    ClassGroup.mk0 (primeIdeal v) = 1 := by
  have : IsGalois F H := g.abelian.toIsGalois
  have hv : v ∈ frobeniusPrimeSet F L (ConjClasses.mk 1) :=
    mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mpr hs
  obtain ⟨P, hP⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have := P.property.1
  have := P.property.2
  apply g.artin.injective
  rw [← sec7b_frob_ground g v hP, map_one]
  exact map_one (AlgEquiv.restrictNormalHom H : Gal(L/F) →* Gal(H/F))

private theorem sec7b_split_over_principal [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) [NumberField (realizationField ρ)]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hn : Ideal.relNorm (𝓞 F) w.asIdeal = v.asIdeal)
    (hur : ∀ (P : Ideal (𝓞 (realizationField ρ))) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) P)
    (σ : Gal(Ω/H)) (hσ : IsFrobeniusAbove σ w) :
    (v.asIdeal.primesOver (𝓞 (realizationField ρ))).ncard =
      Module.finrank F (realizationField ρ) ↔ ρ σ = 1 := by
  let L := realizationField ρ
  have : IsGalois F L := hρ.isGalois
  have : IsGalois H L := (sec7b_fixedField_ker ρ hρ.1).2.1
  obtain ⟨Q, hQ, hQw, hf⟩ := hσ
  obtain ⟨hPw, hP⟩ := sec7b_restrict_frob L w σ Q hQw hf
  let P := Q.comap (sec7b_incl L)
  have hPv : P.LiesOver v.asIdeal := Ideal.LiesOver.trans P w.asIdeal v.asIdeal
  let τ := σ.restrictNormal L
  have ht : IsArithFrobAt (𝓞 F) (τ.restrictScalars F) P := by
    have hcard : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = Nat.card (𝓞 H ⧸ P.under (𝓞 H)) := by
      rw [← hPv.over, ← hPw.over, ← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard,
        ← hn, Ideal.absNorm_relNorm]
    intro x
    rw [hcard]
    exact hP x
  have hmem := mem_frobeniusPrimeSet_mk_of_isArithFrobAt (𝔭 := v) hur P ht
  rw [← mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank, ← sec7b_restrict_eq_one hρ.1]
  constructor
  · intro hs
    have he : ConjClasses.mk (1 : Gal(L/F)) = ConjClasses.mk (τ.restrictScalars F) := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hs hmem
    exact AlgEquiv.restrictScalars_injective F
      (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he))
  · intro he
    have ht1 : τ.restrictScalars F = 1 := congrArg (AlgEquiv.restrictScalars F) he
    rw [ht1] at hmem
    exact hmem

end Splitting

/-- Paper: Complete Proposition III.2.5.1.4, (III.2.5.1.4), p. 269. Up to finitely many excluded primes, a prime 𝔭
of A prime to I splits completely in the point field L of a realization if and only if it has
a generator a with a ≡ 1 mod I and τ(a) > 0 for τ ∈ S. (Surjectivity and normality are
Lemma 7.2.) -/
theorem IsSignedRealization.splitsCompletely_iff [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ T, ¬ v.asIdeal ∣ I.val →
      ((v.asIdeal.primesOver (𝓞 ((realizationField ρ).restrictScalars F))).ncard =
          Module.finrank F ((realizationField ρ).restrictScalars F) ↔
        ∃ a : 𝓞 F, Ideal.span {a} = v.asIdeal ∧ a - 1 ∈ I.val ∧
          ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a) := by
  classical
  let L := realizationField ρ
  have : FiniteDimensional H L := (sec7b_fixedField_ker ρ hρ.1).1
  have : NumberField L := NumberField.of_module_finite H L
  have : IsGalois F L := hρ.isGalois
  obtain ⟨T, hT⟩ := hρ.2
  let U := (T : Set (HeightOneSpectrum (𝓞 H))) ∪ {w | w.asIdeal ∣ (extendedLevel H I).val}
  have hU : U.Finite := T.finite_toSet.union (sec7b_finite_dvd _)
  refine ⟨(hU.image (HeightOneSpectrum.under (𝓞 F))).toFinset ∪
    NumberField.Chebotarev.ramifiedPrimes F L, fun v hv _ ↦ ?_⟩
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset,
    NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hv
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 H) v.asIdeal
  let w : HeightOneSpectrum (𝓞 H) :=
    ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have hw : w ∉ U := fun h ↦ hv.1 ⟨w, h, HeightOneSpectrum.ext hPv.over.symm⟩
  have hb := sec7b_mk0_prime_mem (L := extendedLevel H I) w fun h ↦ hw (Or.inr h)
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAbove (Ω := Ω) w
  have key (hc : ClassGroup.mk0 (primeIdeal v) = 1) :
      (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank F L ↔
        IsRayPrincipal I S (FractionalIdeal.mk0 F (primeIdeal v)) := by
    have hn := relNorm_prime_eq_pow g v w hPv
    rw [hc, orderOf_one, pow_one] at hn
    have hN : fractionalNorm F (FractionalIdeal.mk0 H (primeIdeal w)) =
        FractionalIdeal.mk0 F (primeIdeal v) := by
      apply Units.ext
      rw [fractionalNorm_mk0, FractionalIdeal.coe_mk0]
      exact congrArg (fun J : Ideal (𝓞 F) ↦ (J : FractionalIdeal (𝓞 F)⁰ F)) hn
    rw [sec7b_split_over_principal hρ v w hPv hn hv.2 σ hσ,
      hT w (fun h ↦ hw (Or.inl h)) hb σ hσ, sec7b_norm_eq_one_iff, ← hN]
  constructor
  · intro hs
    exact (sec7b_ray_mk0 (primeIdeal v)).mp ((key (sec7b_split_principal (L := L) g v hs)).mp hs)
  · rintro ⟨a, ha, hcong, hpos⟩
    have hc : ClassGroup.mk0 (primeIdeal v) = 1 :=
      (ClassGroup.mk0_eq_one_iff (primeIdeal v).property).mpr ⟨a, ha.symm⟩
    exact (key hc).mpr ((sec7b_ray_mk0 (primeIdeal v)).mpr ⟨a, ha, hcong, hpos⟩)

/-- Paper: Complete Proposition III.2.5.1.4, p. 269. Hence L is uniquely determined over F by the splitting
characterization of the ray class field of modulus (I, S): it equals every field with that
characterization (Lemma 7.3). -/
theorem IsSignedRealization.restrictScalars_eq [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (K : IntermediateField F Ω) (hK : IsSignedRayField I S K) :
    (realizationField ρ).restrictScalars F = K := by
  classical
  have : FiniteDimensional H (realizationField ρ) := (sec7b_fixedField_ker ρ hρ.1).1
  have : FiniteDimensional F ((realizationField ρ).restrictScalars F) :=
    FiniteDimensional.trans F H (realizationField ρ)
  have := hρ.isGalois
  obtain ⟨hfin, hab, hsplit⟩ := hK
  have := hab.toIsGalois
  obtain ⟨T, hT⟩ := hρ.splitsCompletely_iff (F := F)
  apply eq_of_splitsCompletely_iff _ _ (T ∪ (sec7b_finite_dvd I).toFinset)
  intro v hv
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
  exact (hT v hv.1 hv.2).trans (hsplit v hv.2).symm

section RayComparison

-- TauCeti constructs its ray class field over a field in Type. As in Appendix B,
-- RayClassAlgebras, pull the modulus back to a small copy of F. Compare the two
-- ray class groups on integral ideals before transporting the Artin action.

variable {K L E : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field E] [NumberField E]

/-- The splitting test, stated independently of an ambient algebraic closure. -/
private def sec7b_signedGenerator (I : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal})
    (p : Ideal (𝓞 K)) : Prop :=
  ∃ a : 𝓞 K, Ideal.span {a} = p ∧ a - 1 ∈ I.val ∧
    ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a

private theorem sec7b_comap_ne_bot {R T : Type*} [CommRing R] [CommRing T] (f : R ≃+* T)
    {P : Ideal T} (hP : P ≠ ⊥) : P.comap f ≠ ⊥ := by
  intro h
  apply hP
  rw [← Ideal.map_comap_of_surjective f f.surjective P, h, Ideal.map_bot]

private def sec7b_pullReal (f : K ≃+* F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    {τ : InfinitePlace K // τ.IsReal} :=
  ⟨τ.val.comap (f : K →+* F), (InfinitePlace.isReal_comap_iff f).mpr τ.property⟩

private theorem sec7b_signedGenerator_comap (f : K ≃+* F) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (p : Ideal (𝓞 F)) :
    sec7b_signedGenerator ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
      mem_nonZeroDivisors_of_ne_zero (sec7b_comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
      (sec7b_pullReal f '' S) (p.comap (RingOfIntegers.mapRingEquiv f)) ↔ sec7b_signedGenerator I S p := by
  let e := RingOfIntegers.mapRingEquiv f
  have span (a : 𝓞 K) : Ideal.span {a} = p.comap e ↔ Ideal.span {e a} = p := by
    have h : Ideal.map e (Ideal.span {a}) = Ideal.span {e a} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← h]
    exact ⟨fun he ↦ he.symm ▸ Ideal.map_comap_of_surjective e e.surjective p, fun he ↦
      (Ideal.comap_map_of_bijective e e.bijective).symm.trans (congrArg (Ideal.comap e) he)⟩
  have sign (a : 𝓞 K) (τ : {τ : InfinitePlace F // τ.IsReal}) :
      InfinitePlace.embedding_of_isReal (sec7b_pullReal f τ).property a =
        InfinitePlace.embedding_of_isReal τ.property (e a) := by
    dsimp only [sec7b_pullReal]
    rw [InfinitePlace.embedding_of_isReal_comap (f : K →+* F) τ.property]
    rfl
  have mem (a : 𝓞 K) : a - 1 ∈ I.val.comap e ↔ e a - 1 ∈ I.val := by
    rw [Ideal.mem_comap, map_sub, map_one]
  constructor
  · rintro ⟨a, ha, hI, hs⟩
    exact ⟨e a, (span a).mp ha, (mem a).mp hI, fun τ hτ ↦
      (sign a τ) ▸ hs _ (Set.mem_image_of_mem _ hτ)⟩
  · rintro ⟨b, hb, hI, hs⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    refine ⟨a, (span a).mpr hb, (mem a).mpr hI, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [sign]
    exact hs τ hτ

variable [Algebra K L] [Algebra F E]

private theorem sec7b_comap_over_iff (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) (Q : Ideal (𝓞 E)) :
    (Q.comap (RingOfIntegers.mapRingEquiv g)).LiesOver (p.comap (RingOfIntegers.mapRingEquiv f)) ↔
      Q.LiesOver p := by
  have hu : (Q.comap (RingOfIntegers.mapRingEquiv g)).under (𝓞 K) =
      (Q.under (𝓞 F)).comap (RingOfIntegers.mapRingEquiv f) := by
    ext a
    exact Iff.of_eq (congrArg (fun x ↦ x ∈ Q)
      (RingHom.congr_fun (RingEquiv.algebraMap_comp_mapRingEquiv f g he) a).symm)
  exact ⟨fun h ↦ ⟨Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv f).surjective
    (h.over.trans hu)⟩, fun h ↦ ⟨(congrArg _ h.over).trans hu.symm⟩⟩

open TauCeti.GlobalNumberFields

variable (f : K ≃+* F) (I S)

private def sec7b_mod : Modulus K :=
  ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
    sec7b_comap_ne_bot _ (nonZeroDivisors.ne_zero I.property),
    (sec7b_pullReal f '' S).toFinite.toFinset⟩

private theorem sec7b_comap_mem (J : (Ideal (𝓞 F))⁰) (hJ : IsCoprime J.val I.val) :
    J.val.comap (RingOfIntegers.mapRingEquiv f) ∈ integralIdealsPrimeTo (sec7b_mod I S f) := by
  let e := RingOfIntegers.mapRingEquiv f
  refine Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
    ⟨sec7b_comap_ne_bot e (nonZeroDivisors.ne_zero J.property), ?_⟩)
  exact (map_sup e.idealComapOrderIso J.val I.val).symm.trans
    ((congrArg e.idealComapOrderIso hJ.sup_eq).trans (map_top e.idealComapOrderIso))

private theorem sec7b_map_mem (J : integralIdealsPrimeTo (sec7b_mod I S f)) :
    J.val.map (RingOfIntegers.mapRingEquiv f) ≠ ⊥ ∧
      IsCoprime (J.val.map (RingOfIntegers.mapRingEquiv f)) I.val := by
  let e := RingOfIntegers.mapRingEquiv f
  obtain ⟨h0, h⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp J.property)
  refine ⟨(Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr h0,
    Ideal.isCoprime_iff_sup_eq.mpr ?_⟩
  have he : J.val ⊔ I.val.comap e = ⊤ := h
  have hm := congrArg (Ideal.map e) he
  rwa [Ideal.map_sup, Ideal.map_comap_of_surjective e e.surjective, Ideal.map_top] at hm

private def sec7b_pushIdeal (J : integralIdealsPrimeTo (sec7b_mod I S f)) : (Ideal (𝓞 F))⁰ :=
  ⟨J.val.map (RingOfIntegers.mapRingEquiv f),
    mem_nonZeroDivisors_of_ne_zero (sec7b_map_mem I S f J).1⟩

private def sec7b_push : integralIdealsPrimeTo (sec7b_mod I S f) →* idealsPrimeToLevel I where
  toFun J := ⟨FractionalIdeal.mk0 F (sec7b_pushIdeal I S f J),
    Subgroup.subset_closure ⟨sec7b_pushIdeal I S f J, (sec7b_map_mem I S f J).2, rfl⟩⟩
  map_one' := by
    have he : sec7b_pushIdeal I S f 1 = 1 := Subtype.ext
      (by simp only [sec7b_pushIdeal, OneMemClass.coe_one, Ideal.one_eq_top, Ideal.map_top])
    exact Subtype.ext ((congrArg (FractionalIdeal.mk0 F) he).trans (map_one _))
  map_mul' J J' := by
    have he : sec7b_pushIdeal I S f (J * J') =
        sec7b_pushIdeal I S f J * sec7b_pushIdeal I S f J' :=
      Subtype.ext (Ideal.map_mul (RingOfIntegers.mapRingEquiv f) J.val J'.val)
    exact Subtype.ext ((congrArg (FractionalIdeal.mk0 F) he).trans (map_mul _ _ _))

private theorem sec7b_push_comap (J : (Ideal (𝓞 F))⁰) (hJ : IsCoprime J.val I.val) :
    (sec7b_push I S f ⟨_, sec7b_comap_mem I S f J hJ⟩).val = FractionalIdeal.mk0 F J :=
  congrArg (FractionalIdeal.mk0 F) (Subtype.ext (Ideal.map_comap_of_surjective
    (RingOfIntegers.mapRingEquiv f) (RingOfIntegers.mapRingEquiv f).surjective J.val))

private theorem sec7b_push_one (J : integralIdealsPrimeTo (sec7b_mod I S f)) :
    idealClass (sec7b_mod I S f) J = 1 ↔ Masullo.ADIII.RayClassGroup.mk I S (sec7b_push I S f J) = 1 := by
  rw [RayClassGroup.mk_eq_one_iff, idealClass_eq_one_iff_exists_generator]
  refine Iff.trans ?_ (sec7b_ray_mk0 (I := I) (S := S) (sec7b_pushIdeal I S f J)).symm
  refine Iff.trans ?_ (sec7b_signedGenerator_comap f I S (J.val.map (RingOfIntegers.mapRingEquiv f)))
  rw [Ideal.comap_map_of_bijective _ (RingOfIntegers.mapRingEquiv f).bijective]
  have hmS (w) : w ∈ (sec7b_mod I S f).infinitePart ↔ w ∈ sec7b_pullReal f '' S :=
    Set.Finite.mem_toFinset _
  simp only [hmS]
  exact ⟨fun ⟨a, ha, hs, e⟩ ↦ ⟨a, e.symm, ha, hs⟩, fun ⟨a, e, ha, hs⟩ ↦ ⟨a, ha, hs, e.symm⟩⟩

/-- Comparison via integral representatives. Triviality on either side is the same
signed generator condition, including when the finite level is the unit ideal. -/
private theorem sec7b_rayEquiv :
    ∃ e : TauCeti.GlobalNumberFields.RayClassGroup (sec7b_mod I S f) ≃* Masullo.ADIII.RayClassGroup I S,
      ∀ J, e (idealClass (sec7b_mod I S f) J) = Masullo.ADIII.RayClassGroup.mk I S (sec7b_push I S f J) := by
  let p := (Masullo.ADIII.RayClassGroup.mk I S).comp (sec7b_push I S f)
  let q := idealClassLift p (fun J ↦ (sec7b_push_one I S f J).mp)
  have hq (J) : q (idealClass (sec7b_mod I S f) J) = Masullo.ADIII.RayClassGroup.mk I S (sec7b_push I S f J) :=
    idealClassLift_idealClass _ _ _
  have hi : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨J, rfl⟩ := idealClass_surjective _ x
    exact (sec7b_push_one I S f J).mpr ((hq J).symm.trans (MonoidHom.mem_ker.mp hx))
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨⟨b, hb⟩, rfl⟩ := Masullo.ADIII.RayClassGroup.mk_surjective I S x
    suffices Masullo.ADIII.RayClassGroup.mk I S ⟨b, hb⟩ ∈ q.range from this
    induction hb using Subgroup.closure_induction with
    | mem b h =>
      obtain ⟨J, hJ, rfl⟩ := h
      exact ⟨_, (hq ⟨_, sec7b_comap_mem I S f J hJ⟩).trans
        (congrArg _ (Subtype.ext (sec7b_push_comap I S f J hJ)))⟩
    | one => exact (map_one (Masullo.ADIII.RayClassGroup.mk I S)) ▸ q.range.one_mem
    | mul b c hb hc ihb ihc =>
      exact (map_mul (Masullo.ADIII.RayClassGroup.mk I S) ⟨b, hb⟩ ⟨c, hc⟩).symm ▸ q.range.mul_mem ihb ihc
    | inv b hb ih =>
      exact (map_inv (Masullo.ADIII.RayClassGroup.mk I S) ⟨b, hb⟩).symm ▸ q.range.inv_mem ih
  exact ⟨MulEquiv.ofBijective q ⟨hi, hs⟩, hq⟩

end RayComparison

section RayModel

open TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields (idealClass integralIdealsPrimeTo)

variable (I S)
variable {k : Type} [Field k] [NumberField k] (f : k ≃+* F)
variable {E : Type*} [Field E] [Algebra F E]

/-- Reciprocity with unramifiedness at all primes away from the level. -/
private def sec7b_reciprocity (e : RayClassGroup I S ≃* Gal(E/F)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val)
    (Q : Ideal (𝓞 E)) (_hQ : Q.IsPrime), Q.LiesOver v.asIdeal →
    Algebra.IsUnramifiedAt (𝓞 F) Q ∧
      IsArithFrobAt (𝓞 F) (e (RayClassGroup.mk I S (primeToLevel I v hv))) Q

private theorem sec7b_transport_reciprocity
    (g : rayClassField (sec7b_mod I S f) ≃+* E)
    (he : ∀ c, g (algebraMap k _ c) = algebraMap F E (f c))
    (e : TauCeti.GlobalNumberFields.RayClassGroup (sec7b_mod I S f) ≃* RayClassGroup I S)
    (he' : ∀ J, e (idealClass (sec7b_mod I S f) J) = RayClassGroup.mk I S (sec7b_push I S f J)) :
    sec7b_reciprocity I S
      (e.symm.trans ((rayClassArtinEquiv (sec7b_mod I S f)).trans (RingEquiv.algAutCongr f g he))) := by
  intro v hv Q hQ hQv
  have : NumberField E := NumberField.of_ringEquiv _ _ g
  let m := sec7b_mod I S f
  let p : integralIdealsPrimeTo m := ⟨_, sec7b_comap_mem I S f (primeIdeal v)
    (primeIdeal_isCoprime_of_not_dvd v hv)⟩
  let P := Q.comap (RingOfIntegers.mapRingEquiv g)
  have : P.IsPrime := hQ.comap _
  have : P.LiesOver p.val := (sec7b_comap_over_iff f g he v.asIdeal Q).mpr hQv
  have hm := isAdmissibleModulus_rayClassField m
  refine ⟨(RingEquiv.isUnramifiedAt_iff_of_eq_comap (q := Q) (RingOfIntegers.mapRingEquiv f)
    (RingOfIntegers.mapRingEquiv g) (RingEquiv.algebraMap_comp_mapRingEquiv f g he) rfl).mp
    (hm.isUnramifiedAt_of_integralIdealsPrimeTo p P), ?_⟩
  have heq : e.symm (RayClassGroup.mk I S (primeToLevel I v hv)) = idealClass m p := by
    apply e.symm_apply_eq.mpr
    rw [he' p]
    exact congrArg _ (Subtype.ext (sec7b_push_comap I S f (primeIdeal v)
      (primeIdeal_isCoprime_of_not_dvd v hv)).symm)
  rw [MulEquiv.trans_apply, heq, MulEquiv.trans_apply, rayClassArtinEquiv_apply]
  have h := RingEquiv.isArithFrobAt_algAutCongr f g he
    (isArithFrobAt_rayClassArtinMap_idealClass hm p P)
  have hPQ : P.comap (RingOfIntegers.mapRingEquiv g).symm = Q := by
    ext x
    simp only [P, Ideal.mem_comap, RingEquiv.apply_symm_apply]
  rw [hPQ] at h
  exact h

private theorem sec7b_embed [Algebra F Ω] [IsAlgClosure F Ω] (L : Type) [Field L] [NumberField L]
    [Algebra k L] [IsAbelianGalois k L] :
    ∃ (K : IntermediateField F Ω) (g : L ≃+* K), FiniteDimensional F K ∧ IsAbelianGalois F K ∧
      ∀ c, g (algebraMap k L c) = algebraMap F K (f c) := by
  let : Algebra F L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  let i := IsAlgClosed.lift (R := F) (S := L) (M := Ω)
  let g := i.equivFieldRange.toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv L _ g
  have he (c : k) : g (algebraMap k L c) = algebraMap F i.fieldRange (f c) := by
    rw [← i.equivFieldRange.commutes (f c)]
    exact congrArg i.equivFieldRange (congrArg (algebraMap k L) (f.symm_apply_apply c).symm)
  exact ⟨_, g, inferInstance, IsAbelianGalois.of_equiv_equiv f g
    (RingHom.ext fun c ↦ (he c).symm), he⟩

private theorem sec7b_rayModel [Algebra F Ω] [IsAlgClosure F Ω] :
    ∃ K : IntermediateField F Ω, FiniteDimensional F K ∧ IsAbelianGalois F K ∧
      ∃ e : RayClassGroup I S ≃* Gal(K/F), sec7b_reciprocity I S e := by
  have : Small.{0} F := Module.Finite.small ℚ F
  let k := Shrink.{0} F
  let f : k ≃+* F := Shrink.ringEquiv F
  have : NumberField k := NumberField.of_ringEquiv F k f.symm
  obtain ⟨K, g, hfin, hab, he⟩ := sec7b_embed (Ω := Ω) f (rayClassField (sec7b_mod I S f))
  obtain ⟨e, he'⟩ := sec7b_rayEquiv I S f
  exact ⟨K, hfin, hab, _, sec7b_transport_reciprocity I S f g he e he'⟩

end RayModel

variable (I S) in
/-- Paper: Complete Lemma III.2.5.2.1, p. 269. The global existence theorem over H (applied to the kernel of
Θ_{I,S} on the ray class group of H of modulus (IB, S_H), Lemma 5.10) supplies a realization
(7.1.2). Standard result: the existence theorem of global class field theory over H
(Neukirch, Algebraic Number Theory, Ch. VI, cited as [10, Ch. VI] in the paper). -/
theorem exists_isSignedRealization [IsAlgClosure H Ω] (g : Ground F H) :
    ∃ ρ : Gal(Ω/H) →* SignedResidueClass I S, IsSignedRealization I S g ρ := by
  classical
  let J := extendedLevel H I
  let R := realPlacesAbove H S
  obtain ⟨K, hfin, hab, e, he⟩ := sec7b_rayModel (Ω := Ω) J R
  let ψ := (normCharacterRay I S g).comp e.symm.toMonoidHom
  let ρ := ψ.comp (AlgEquiv.restrictNormalHom K : Gal(Ω/H) →* Gal(K/H))
  refine ⟨ρ, ?_, (sec7b_finite_dvd J).toFinset, fun w hw hwJ σ hσ ↦ ?_⟩
  · let _ : TopologicalSpace (SignedResidueClass I S) := ⊥
    have : DiscreteTopology Gal(K/H) := krullTopology_discreteTopology_of_finiteDimensional H K
    exact (continuous_of_discreteTopology (f := ψ)).comp
      (InfiniteGalois.restrictNormalHom_continuous K)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    have : NumberField K := NumberField.of_module_finite H K
    obtain ⟨Q, hQ, hQw, hf⟩ := hσ
    obtain ⟨hPw, hP⟩ := sec7b_restrict_frob K w σ Q hQw hf
    obtain ⟨hu, ha⟩ := he w hw (Q.comap (sec7b_incl K)) inferInstance hPw
    have hres := NumberField.isArithFrobAt_eq_of_isUnramifiedAt hP ha
    exact (congrArg ψ hres).trans (congrArg (normCharacterRay I S g)
      (e.symm_apply_apply (RayClassGroup.mk J R (primeToLevel J w hw))))

section RayIdentification

open NumberField.Chebotarev

variable [Algebra F Ω] [IsAlgClosure F Ω]

private theorem sec7b_ray_spec (K : IntermediateField F Ω) [FiniteDimensional F K]
    [IsAbelianGalois F K] (e : RayClassGroup I S ≃* Gal(K/F)) (he : sec7b_reciprocity I S e) :
    IsSignedRayField I S K := by
  have : NumberField K := NumberField.of_module_finite F K
  refine ⟨inferInstance, inferInstance, fun v hv ↦ ?_⟩
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  have hu : ∀ (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) P := fun P hP hPv ↦ (he v hv P hP hPv).1
  let x := RayClassGroup.mk I S (primeToLevel I v hv)
  have hm : v ∈ frobeniusPrimeSet F K (ConjClasses.mk (e x)) :=
    mem_frobeniusPrimeSet_mk_of_isArithFrobAt hu Q (he v hv Q hQ.isPrime hQv).2
  have hr : x = 1 ↔ _ := (RayClassGroup.mk_eq_one_iff I S (primeToLevel I v hv)).trans
    (sec7b_ray_mk0 (I := I) (S := S) (primeIdeal v))
  refine mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.symm.trans
    (Iff.trans ?_ hr)
  constructor
  · intro hs
    have heq : ConjClasses.mk (1 : Gal(K/F)) = ConjClasses.mk (e x) := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hs hm
    exact (map_eq_one_iff e e.injective).mp
      (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq))
  · intro hx
    rw [hx, map_one] at hm
    exact hm

end RayIdentification

/-- Paper: Complete Lemma III.2.5.2.1, p. 269. The kernel of a realization has fixed field the ray class field
F_{I,S}: viewed over F, the point field is finite abelian over F and its completely split
primes away from I are exactly the primes with a generator ≡ 1 mod I positive at S. -/
theorem IsSignedRealization.isSignedRayField [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    IsSignedRayField I S ((realizationField ρ).restrictScalars F) := by
  obtain ⟨K, hfin, hab, e, he⟩ := sec7b_rayModel (Ω := Ω) I S
  have hK := sec7b_ray_spec K e he
  rw [hρ.restrictScalars_eq K hK]
  exact hK

variable (I) in
/-- Paper: Complete Lemma III.2.5.2.1, (III.2.5.2.1)–(III.2.5.2.2), pp. 269, 270. The arithmetic Artin map
Art_{I,S} : 𝓘(I) → Gal(K/F) of an extension K of F, characterized on primes: for v ∤ I
the image of 𝔭_v is an arithmetic Frobenius at every prime of 𝒪_K above 𝔭_v. -/
@[expose] def IsRayArtinMap [Algebra F Ω] (K : IntermediateField F Ω)
    (art : idealsPrimeToLevel I →* (K ≃ₐ[F] K)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) (Q : Ideal (𝓞 K)), Q.IsPrime →
    Q.LiesOver v.asIdeal →
      (RingOfIntegers.mapAlgEquiv (art (primeToLevel I v hv))).toAlgHom.IsArithFrobAt Q

section RayReciprocity

variable [Algebra F Ω] [IsAlgClosure F Ω]

private theorem sec7b_ray_unique {K K' : IntermediateField F Ω}
    (hK : IsSignedRayField I S K) (hK' : IsSignedRayField I S K') : K = K' := by
  obtain ⟨hf, ha, hs⟩ := hK
  obtain ⟨hf', ha', hs'⟩ := hK'
  apply eq_of_splitsCompletely_iff K K' (sec7b_finite_dvd I).toFinset
  intro v hv
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
  exact (hs v hv).trans (hs' v hv).symm

private theorem sec7b_ray_reciprocity (K : IntermediateField F Ω) (hK : IsSignedRayField I S K) :
    ∃ e : RayClassGroup I S ≃* Gal(K/F), sec7b_reciprocity I S e := by
  obtain ⟨K', hfin, hab, e, he⟩ := sec7b_rayModel (Ω := Ω) I S
  rw [sec7b_ray_unique hK (sec7b_ray_spec K' e he)]
  exact ⟨e, he⟩

end RayReciprocity

/-- Paper: Complete Lemma III.2.5.2.1, proof, p. 269. Standard result: the Artin reciprocity law for the ray
class field (Neukirch, Algebraic Number Theory, Ch. VI, cited as [10, Ch. VI] in the paper).
For K with the split-prime characterization of F_{I,S} there is an arithmetic Artin map
𝓘(I) → Gal(K/F); it is surjective with kernel the ray principal subgroup 𝒫^1_{I,S}, so it
induces Art_{I,S} : Cl_{I,S}(F) ≃ Gal(F_{I,S}/F). -/
theorem exists_isRayArtinMap [Algebra F Ω] [IsAlgClosure F Ω] (K : IntermediateField F Ω)
    (hK : IsSignedRayField I S K) :
    ∃ art : idealsPrimeToLevel I →* (K ≃ₐ[F] K), IsRayArtinMap I K art ∧
      Function.Surjective art ∧ art.ker = rayPrincipalSubgroup I S := by
  obtain ⟨e, he⟩ := sec7b_ray_reciprocity K hK
  refine ⟨e.toMonoidHom.comp (RayClassGroup.mk I S), fun v hv P hP hPv ↦
    (he v hv P hP hPv).2, e.surjective.comp (RayClassGroup.mk_surjective I S), ?_⟩
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_eq_one_iff _ e.injective, RayClassGroup.mk_eq_one_iff, mem_rayPrincipalSubgroup_iff]

section ArtinGenerators

/-- A map on fractional ideals prime to I is determined on primes outside I. -/
private theorem sec7b_prime_ext {G : Type*} [Group G] {f f' : idealsPrimeToLevel I →* G}
    (h : ∀ v hv, f (primeToLevel I v hv) = f' (primeToLevel I v hv)) : f = f' := by
  apply MonoidHom.ext
  rintro ⟨b, hb⟩
  let T := {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ I.val}
  let D := Subgroup.closure {x | ∃ v ∉ T, FractionalIdeal.mk0 F (primeIdeal v) = x}
  have hD : D ≤ idealsPrimeToLevel I := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    exact sec7b_mk0_prime_mem v hv
  have hmem : b ∈ D := sec7b_mem_closure_primes T b (sec7b_count_eq_zero_of_mem hb)
  let i := Subgroup.inclusion hD
  suffices he : ∀ x (hx : x ∈ D), (f.comp i) ⟨x, hx⟩ = (f'.comp i) ⟨x, hx⟩ from he b hmem
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact h v hv
  | one => exact (map_one (f.comp i)).trans (map_one (f'.comp i)).symm
  | mul x y hx hy ihx ihy =>
    exact (map_mul (f.comp i) ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· * ·) ihx ihy).trans (map_mul (f'.comp i) _ _).symm)
  | inv x hx ih =>
    exact (map_inv (f.comp i) ⟨x, hx⟩).trans
      ((congrArg Inv.inv ih).trans (map_inv (f'.comp i) _).symm)

end ArtinGenerators

section ArtinComparison

private def sec7b_delta (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    SignedResidueClass I S →* RayClassGroup I S :=
  QuotientGroup.lift _ (rayDelta I S) (fun _ h ↦ MonoidHom.mem_ker.mp
    (by rw [rayDelta_ker]; exact h))

private theorem sec7b_delta_apply {a : Fˣ} {b : Resˣ} {s : Signs} (h : HasSignedResidue I S a b s) :
    sec7b_delta I S (QuotientGroup.mk (b, s)) =
      RayClassGroup.mk I S ⟨_, h.mem_idealsPrimeToLevel⟩ :=
  rayDelta_apply I S a b s h

private theorem sec7b_delta_norm (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal ∣ I.val) (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hb : FractionalIdeal.mk0 H (primeIdeal w) ∈ idealsPrimeToLevel (extendedLevel H I)) :
    sec7b_delta I S (normCharacter I S g ⟨_, hb⟩) =
      RayClassGroup.mk I S (primeToLevel I v hv) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨α, hα⟩ := fractionalNorm_isPrincipal g (FractionalIdeal.mk0 H (primeIdeal w))
  have hmem := fractionalNorm_mem_idealsPrimeToLevel I g _ hb
  rw [hα] at hmem
  obtain ⟨x, hx⟩ := exists_residue_of_mem I α hmem
  have hs : HasSignedResidue I S α x (modulusSigns S α) := ⟨hx, rfl⟩
  rw [normCharacter_apply I S g ⟨_, hb⟩ α x _ hα hs, sec7b_delta_apply hs, ← map_pow]
  refine congrArg (RayClassGroup.mk I S) (Subtype.ext ?_)
  have hN : fractionalNorm F (FractionalIdeal.mk0 H (primeIdeal w)) =
      FractionalIdeal.mk0 F (primeIdeal v) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
    apply Units.ext
    rw [fractionalNorm_mk0, Units.val_pow_eq_pow_val, FractionalIdeal.coe_mk0,
      ← FractionalIdeal.coeIdeal_pow]
    exact congrArg (fun J : Ideal (𝓞 F) ↦ (J : FractionalIdeal (𝓞 F)⁰ F))
      (Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal v.asIdeal)
  exact hα.symm.trans hN

private theorem sec7b_restriction_equiv [IsAlgClosure H Ω] {G : Type*} [Group G]
    (ρ : Gal(Ω/H) →* G) (hc : @Continuous _ _ _ ⊥ ρ) (hs : Function.Surjective ρ)
    [IsGalois H (realizationField ρ)] :
    ∃ e : G ≃* Gal(realizationField ρ/H),
      ∀ σ : Gal(Ω/H), e (ρ σ) = σ.restrictNormal (realizationField ρ) := by
  let L := realizationField ρ
  let r : Gal(Ω/H) →* Gal(L/H) := AlgEquiv.restrictNormalHom L
  have hk : ρ.ker = r.ker := (sec7b_fixing_ker hc).symm.trans L.restrictNormalHom_ker.symm
  let a := QuotientGroup.quotientKerEquivOfSurjective ρ hs
  let b := QuotientGroup.quotientKerEquivOfSurjective r (AlgEquiv.restrictNormalHom_surjective Ω)
  refine ⟨a.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk).trans b), fun σ ↦ ?_⟩
  have heq : a.symm (ρ σ) = QuotientGroup.mk σ := a.symm_apply_eq.mpr rfl
  rw [MulEquiv.trans_apply, heq, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

variable [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]

/-- On the full absolute Galois group, the norm prescription agrees with restriction
through the ray Artin map. The exponent in the Frobenius tower law is the residue degree. -/
private theorem sec7b_artin_action {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) (L : IntermediateField H Ω)
    [NumberField L] [IsGalois H L] [IsGalois F L]
    (A : RayClassGroup I S ≃* Gal(L/F)) (hA : sec7b_reciprocity I S A) (σ : Gal(Ω/H)) :
    A (sec7b_delta I S (ρ σ)) = (σ.restrictNormal L).restrictScalars F := by
  let r := A.symm.toMonoidHom.comp (AlgEquiv.restrictScalarsHom F : Gal(L/H) →* Gal(L/F))
  let ψ := r.comp (AlgEquiv.restrictNormalHom L : Gal(Ω/H) →* Gal(L/H))
  let _ : TopologicalSpace (SignedResidueClass I S) := ⊥
  have : DiscreteTopology (SignedResidueClass I S) := ⟨rfl⟩
  let _ : TopologicalSpace (RayClassGroup I S) := ⊥
  have : DiscreteTopology Gal(L/H) := krullTopology_discreteTopology_of_finiteDimensional H L
  have hψ : Continuous ψ := (continuous_of_discreteTopology (f := r)).comp
    (InfiniteGalois.restrictNormalHom_continuous L)
  have hc : Continuous ((sec7b_delta I S).comp ρ) :=
    (continuous_of_discreteTopology (f := sec7b_delta I S)).comp hρ.1
  apply A.eq_symm_apply.mp
  suffices (sec7b_delta I S).comp ρ = ψ from DFunLike.congr_fun this σ
  obtain ⟨T, hT⟩ := hρ.2
  refine sec7b_eq_of_frobenius _ _ hc hψ _ (T.finite_toSet.union
    (sec7b_finite_dvd (extendedLevel H I))) ?_
  intro w hw τ hτ
  have hw' : ¬ w.asIdeal ∣ (extendedLevel H I).val := fun h ↦ hw (Or.inr h)
  let v := w.under (𝓞 F)
  have hv : ¬ v.asIdeal ∣ I.val := fun h ↦ hw' (Ideal.dvd_iff_le.mpr
    (Ideal.map_le_iff_le_comap.mpr (Ideal.le_of_dvd h)))
  have hwv : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hb := sec7b_mk0_prime_mem w hw'
  rw [MonoidHom.comp_apply, hT w (fun h ↦ hw (Or.inl h)) hb τ hτ,
    sec7b_delta_norm g v hv w hwv hb]
  obtain ⟨Q, hQ, hQw, hf⟩ := hτ
  obtain ⟨hPw, hP⟩ := sec7b_restrict_frob L w τ Q hQw hf
  let P := Q.comap (sec7b_incl L)
  obtain ⟨hu, ha⟩ := hA v hv P inferInstance (Ideal.LiesOver.trans P w.asIdeal v.asIdeal)
  have he := NumberField.restrictScalars_eq_pow_inertiaDeg ha hP
  rw [← hPw.over, ← map_pow] at he
  exact A.eq_symm_apply.mpr he.symm

end ArtinComparison

/-- Paper: Complete Lemma III.2.5.2.1, (III.2.5.2.1), pp. 269, 270. The isomorphism C_{I,S} ≃ Gal(F_{I,S}/H) identifying
the values of a realization with arithmetic Artin symbols: under it ρ_{I,S} is restriction
to F_{I,S} = H̄^{ker ρ}, and [(ā, sgn_S(a))] ↦ Art_{F_{I,S}/F}((a)) for every a ∈ F^× with
a residue at I. -/
theorem IsSignedRealization.exists_artinEquiv [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    ∃ e : SignedResidueClass I S ≃* (realizationField ρ ≃ₐ[H] realizationField ρ),
      (∀ (σ : Gal(Ω/H)) (x : realizationField ρ), ((e (ρ σ) x : realizationField ρ) : Ω) = σ x) ∧
      ∀ art : idealsPrimeToLevel I →*
          ((realizationField ρ).restrictScalars F ≃ₐ[F] (realizationField ρ).restrictScalars F),
        IsRayArtinMap I ((realizationField ρ).restrictScalars F) art →
        ∀ (a : Fˣ) (b : Resˣ) (s : Signs) (h : HasSignedResidue I S a b s)
          (x : realizationField ρ),
          ((e (QuotientGroup.mk (b, s)) x : realizationField ρ) : Ω) =
            (art ⟨_, h.mem_idealsPrimeToLevel⟩ ⟨x.val, x.2⟩ : Ω) := by
  let L := realizationField ρ
  have : FiniteDimensional H L := (sec7b_fixedField_ker ρ hρ.1).1
  have : NumberField L := NumberField.of_module_finite H L
  have : IsGalois H L := (sec7b_fixedField_ker ρ hρ.1).2.1
  have : IsGalois F L := hρ.isGalois
  obtain ⟨e, he⟩ := sec7b_restriction_equiv ρ hρ.1 hρ.surjective
  refine ⟨e, fun σ x ↦ ?_, fun art hart a b s h x ↦ ?_⟩
  · rw [he]
    exact σ.restrictNormal_commutes L x
  · obtain ⟨A, hA⟩ := sec7b_ray_reciprocity _ hρ.isSignedRayField
    have hart' : art = A.toMonoidHom.comp (RayClassGroup.mk I S) := by
      apply sec7b_prime_ext
      intro v hv
      obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
        (S := 𝓞 ((realizationField ρ).restrictScalars F)) v.asIdeal
      have : NumberField ((realizationField ρ).restrictScalars F) :=
        NumberField.of_module_finite H L
      obtain ⟨hu, hf⟩ := hA v hv P hP.isPrime hPv
      exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt (hart v hv P hP.isPrime hPv) hf
    obtain ⟨σ, hσ⟩ := hρ.surjective (QuotientGroup.mk (b, s))
    have ha := sec7b_artin_action hρ L A hA σ
    rw [hσ, sec7b_delta_apply h] at ha
    rw [← hσ, he, hart']
    exact congrArg (fun u : Gal(L/F) ↦ (u x : Ω)) ha.symm

/-- Paper: Complete Lemma III.2.5.2.1, (III.2.5.2.2), pp. 269, 270. The right square of (III.2.5.2.2) commutes: restricted to H,
the Artin automorphism of F_{I,S}/F at 𝔞 ∈ 𝓘(I) is the Artin automorphism σ_𝔞 of H/F of the
ordinary class of 𝔞. (Exactness of the upper row is Lemma 5.3; the left square is
(7.2.1).) -/
theorem IsSignedRealization.artin_restrict_ground [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (art : idealsPrimeToLevel I →*
      ((realizationField ρ).restrictScalars F ≃ₐ[F] (realizationField ρ).restrictScalars F))
    (hart : IsRayArtinMap I ((realizationField ρ).restrictScalars F) art)
    (a : idealsPrimeToLevel I) (y : H) :
    (art a ⟨algebraMap H Ω y, (realizationField ρ).algebraMap_mem y⟩ : Ω) =
      algebraMap H Ω (g.artin (ClassGroup.mk F a.val) y) := by
  let L := realizationField ρ
  have : FiniteDimensional H L := (sec7b_fixedField_ker ρ hρ.1).1
  have : NumberField L := NumberField.of_module_finite H L
  have : IsGalois F H := g.abelian.toIsGalois
  let f : idealsPrimeToLevel I →* Gal(H/F) :=
    (AlgEquiv.restrictNormalHom H : Gal(L/F) →* Gal(H/F)).comp art
  let f' := g.artin.toMonoidHom.comp ((ClassGroup.mk F).comp (idealsPrimeToLevel I).subtype)
  have heq : f = f' := by
    apply sec7b_prime_ext
    intro v hv
    obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 L) v.asIdeal
    let τ : Gal(L/F) := art (primeToLevel I v hv)
    have : P.IsPrime := hP.isPrime
    have hf : IsArithFrobAt (𝓞 F) τ P :=
      hart v hv P hP.isPrime hPv
    refine (sec7b_frob_ground g v hf).trans ?_
    exact congrArg g.artin (ClassGroup.mk_mk0 F (primeIdeal v)).symm
  have hres : (art a).restrictNormal H = g.artin (ClassGroup.mk F a.val) :=
    DFunLike.congr_fun heq a
  have h := (art a).restrictNormal_commutes H y
  rw [hres] at h
  exact congrArg (fun z : L ↦ (z : Ω)) h.symm

/-- Paper: Complete Lemma III.2.5.3.3, proof, p. 272. Formula (III.2.3.2.1) commutes with reduction from level I
to a level J ⊇ I: Θ_{J,S}(𝔟) is the reduction of Θ_{I,S}(𝔟) for 𝔟 prime to IB. -/
theorem normCharacter_reduction (g : Ground F H) {J : (Ideal (𝓞 F))⁰} (hIJ : I.val ≤ J.val)
    (b : idealsPrimeToLevel (extendedLevel H I)) :
    normCharacter J S g ⟨b.val, idealsPrimeToLevel_mono (Ideal.map_mono hIJ) b.2⟩ =
      signedResidueReduction S I J hIJ (normCharacter I S g b) := by
  obtain ⟨α, hα⟩ := fractionalNorm_isPrincipal g b.val
  have hmem := fractionalNorm_mem_idealsPrimeToLevel I g b.val b.property
  rw [hα] at hmem
  obtain ⟨x, X, d, hd0, hdu, hX, hXd⟩ := exists_residue_of_mem I α hmem
  have hI : HasSignedResidue I S α x (modulusSigns S α) := ⟨⟨X, d, hd0, hdu, hX, hXd⟩, rfl⟩
  have hJ : HasSignedResidue J S α (Units.map (Ideal.Quotient.factor hIJ).toMonoidHom x)
      (modulusSigns S α) := by
    refine ⟨⟨X, d, hd0, ?_, hX, ?_⟩, rfl⟩
    · have := hdu.map (Ideal.Quotient.factor hIJ)
      rwa [Ideal.Quotient.factor_mk] at this
    · rw [Units.coe_map, ← Ideal.Quotient.factor_mk hIJ X, hXd, map_mul,
        Ideal.Quotient.factor_mk]
      rfl
  rw [normCharacter_apply I S g b α x _ hα hI, signedResidueReduction_mk]
  exact normCharacter_apply J S g _ α _ _ hα hJ

/-- Paper: Complete Lemma III.2.5.3.3, proof, p. 272. Reducing a realization at level I to a level J ⊇ I
gives a realization at level J, since (5.2.1) commutes with the reduction. -/
theorem IsSignedRealization.reduction {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) {J : (Ideal (𝓞 F))⁰} (hIJ : I.val ≤ J.val) :
    IsSignedRealization J S g ((signedResidueReduction S I J hIJ).comp ρ) := by
  classical
  let _ : TopologicalSpace (SignedResidueClass I S) := ⊥
  have : DiscreteTopology (SignedResidueClass I S) := ⟨rfl⟩
  let _ : TopologicalSpace (SignedResidueClass J S) := ⊥
  have : DiscreteTopology (SignedResidueClass J S) := ⟨rfl⟩
  obtain ⟨T, hT⟩ := hρ.2
  refine ⟨(continuous_of_discreteTopology (f := signedResidueReduction S I J hIJ)).comp hρ.1,
    T ∪ (sec7b_finite_dvd (extendedLevel H I)).toFinset, fun w hw hwJ σ hσ ↦ ?_⟩
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
  have hwI := sec7b_mk0_prime_mem w hw.2
  rw [MonoidHom.comp_apply, hT w hw.1 hwI σ hσ, ← normCharacter_reduction g hIJ]

/-- Paper: Complete Definition III.2.5.2.2, p. 270. H_∅ = H: at unit finite modulus with no real places the
point field of a realization is H itself. (With every real place, F_{(1),S} is the narrow
Hilbert class field: its split-prime characterization is that of the narrow class group
Cl_{(1),S}(F), see `IsSignedRealization.isSignedRayField`.) -/
theorem IsSignedRealization.realizationField_eq_bot_of_empty [IsAlgClosure H Ω]
    {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass (unitLevel F) ∅}
    (hρ : IsSignedRealization (unitLevel F) ∅ g ρ) : realizationField ρ = ⊥ := by
  have : Subsingleton (𝓞 F ⧸ (unitLevel F).val) :=
    Ideal.Quotient.subsingleton_iff.mpr (unitLevel_val (F := F))
  have hsub : Subsingleton (SignedResidueClass (unitLevel F)
      (∅ : Set {τ : InfinitePlace F // τ.IsReal})) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hker : ρ.ker = ⊤ := eq_top_iff.mpr fun σ _ ↦ Subsingleton.elim (ρ σ) 1
  rw [realizationField_def, hker, InfiniteGalois.fixedField_bot]

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.4), p. 270. Gal(H_S/H) ≃ Σ_S / sgn_S(E) for the field
H_S = F_{(1),S} of a realization at unit finite modulus. -/
theorem IsSignedRealization.unitLevel_galEquiv [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass (unitLevel F) S}
    (hρ : IsSignedRealization (unitLevel F) S g ρ) :
    Nonempty ((realizationField ρ ≃ₐ[H] realizationField ρ) ≃* (Signs ⧸ (unitSignHom S).range)) := by
  obtain ⟨-, -, ⟨e⟩⟩ := sec7b_fixedField_ker ρ hρ.1
  obtain ⟨e₁, -⟩ := signedResidueClass_unitLevel_equiv (F := F) S
  rw [realizationField_def]
  exact ⟨(e.trans (QuotientGroup.quotientKerEquivOfSurjective ρ hρ.surjective)).trans e₁⟩

section KernelComparison

private theorem sec7b_unique [IsAlgClosure H Ω] {g : Ground F H}
    {ρ ρ' : Gal(Ω/H) →* SignedResidueClass I S}
    (h : IsSignedRealization I S g ρ) (h' : IsSignedRealization I S g ρ') : ρ = ρ' := by
  obtain ⟨hc, T, hT⟩ := h
  obtain ⟨hc', T', hT'⟩ := h'
  refine sec7b_eq_of_frobenius ρ ρ' hc hc' _ ((T.finite_toSet.union T'.finite_toSet).union
    (sec7b_finite_dvd (extendedLevel H I))) ?_
  intro w hw σ hσ
  have hm := sec7b_mk0_prime_mem (L := extendedLevel H I) w fun h ↦ hw (Or.inr h)
  exact (hT w (fun h ↦ hw (Or.inl (Or.inl h))) hm σ hσ).trans
    (hT' w (fun h ↦ hw (Or.inl (Or.inr h))) hm σ hσ).symm

/-- Restriction to the larger field and evaluation under ρ have the same kernel on the
absolute Galois group of the smaller field. Their images identify the relative Galois
group with the kernel of reduction. -/
private theorem sec7b_kernel_galEquiv [IsAlgClosure H Ω] {G G' : Type*} [Group G] [Group G']
    (ρ : Gal(Ω/H) →* G) (r : G →* G') (hc : @Continuous _ _ _ ⊥ ρ)
    (hc' : @Continuous _ _ _ ⊥ (r.comp ρ)) (hs : Function.Surjective ρ)
    (h : realizationField (r.comp ρ) ≤ realizationField ρ) :
    Nonempty (Gal(IntermediateField.extendScalars h/realizationField (r.comp ρ)) ≃* r.ker) := by
  let K := realizationField (r.comp ρ)
  let L := IntermediateField.extendScalars h
  have : IsGalois H L := (sec7b_fixedField_ker ρ hc).2.1
  have : IsGalois K L := IsGalois.tower_top_of_isGalois H K L
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois H K Ω
  let f : K.fixingSubgroup →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp K.fixingSubgroupEquiv.toMonoidHom
  have hf : Function.Surjective f :=
    (AlgEquiv.restrictNormalHom_surjective Ω).comp K.fixingSubgroupEquiv.surjective
  have hK : K.fixingSubgroup = (r.comp ρ).ker := sec7b_fixing_ker hc'
  let p : K.fixingSubgroup →* r.ker :=
    (ρ.comp K.fixingSubgroup.subtype).codRestrict r.ker fun σ ↦
      (hK ▸ σ.property : σ.val ∈ (r.comp ρ).ker)
  have hp : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨σ, rfl⟩ := hs y
    exact ⟨⟨σ, by rw [hK]; exact hy⟩, rfl⟩
  have hk : f.ker = p.ker := by
    apply Subgroup.ext
    intro σ
    have hpσ : σ ∈ p.ker ↔ σ.val ∈ (realizationField ρ).fixingSubgroup := by
      rw [sec7b_fixing_ker hc, MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
      rfl
    rw [hpσ, IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    have hres (x : L) : (f σ x : Ω) = σ.val x :=
      (K.fixingSubgroupEquiv σ).restrictNormal_commutes L x
    constructor
    · intro he x hx
      have hx' := hres ⟨x, hx⟩
      rw [he] at hx'
      exact hx'.symm
    · intro he
      exact AlgEquiv.ext fun x ↦ Subtype.ext ((hres x).trans (he x x.property))
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective p hp))⟩

end KernelComparison

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.5), p. 270. For realizations ρ at level I and ρ₁ at level (1),
H_S = H̄^{ker ρ₁} lies in F_{I,S} = H̄^{ker ρ}, and
Gal(F_{I,S}/H_S) ≃ U_I / {ē : e ∈ E, τ(e) > 0 for all τ ∈ S}. -/
theorem IsSignedRealization.galEquiv_over_unitLevel [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    {ρ₁ : Gal(Ω/H) →* SignedResidueClass (unitLevel F) S}
    (hρ₁ : IsSignedRealization (unitLevel F) S g ρ₁) :
    ∃ h : realizationField ρ₁ ≤ realizationField ρ,
      Nonempty ((IntermediateField.extendScalars h ≃ₐ[realizationField ρ₁]
          IntermediateField.extendScalars h) ≃* (Resˣ ⧸ positiveUnitResidues I S)) := by
  let r := signedResidueReduction S I (unitLevel F) (le_unitLevel I)
  have heq : ρ₁ = r.comp ρ := sec7b_unique hρ₁ (hρ.reduction (le_unitLevel I))
  subst ρ₁
  have hle : realizationField (r.comp ρ) ≤ realizationField ρ := by
    apply IntermediateField.fixedField_le
    intro σ hσ
    exact (congrArg r (MonoidHom.mem_ker.mp hσ)).trans (map_one r)
  obtain ⟨e, -⟩ := signedResidueReduction_unitLevel_ker_equiv I S
  obtain ⟨e'⟩ := sec7b_kernel_galEquiv ρ r hρ.1 hρ₁.1 hρ.surjective hle
  exact ⟨hle, ⟨e'.trans e⟩⟩

section RealTransport

open TauCeti.ClassFieldTheory

variable {k : Type} [Field k] [NumberField k] (f : k ≃+* F)

private theorem sec7b_model_iso [Algebra F Ω] [IsAlgClosure F Ω]
    (L : IntermediateField F Ω) (hL : IsSignedRayField I S L) :
    ∃ g : rayClassField (sec7b_mod I S f) ≃+* L,
      ∀ c, g (algebraMap k _ c) = algebraMap F L (f c) := by
  obtain ⟨K, g, hfin, hab, he⟩ := sec7b_embed (Ω := Ω) f (rayClassField (sec7b_mod I S f))
  obtain ⟨e, he'⟩ := sec7b_rayEquiv I S f
  have hK := sec7b_ray_spec K _ (sec7b_transport_reciprocity I S f g he e he')
  rw [sec7b_ray_unique hL hK]
  exact ⟨g, he⟩

private theorem sec7b_pull_injective : Function.Injective (sec7b_pullReal f) := by
  intro v w h
  have he : v.val.comap f.toRingHom = w.val.comap f.toRingHom := congrArg Subtype.val h
  have hh := congrArg (fun p ↦ InfinitePlace.comap p f.symm.toRingHom) he
  simp only [← InfinitePlace.comap_comp, RingEquiv.toRingHom_comp_symm_toRingHom,
    InfinitePlace.comap_id] at hh
  exact Subtype.ext hh

private theorem sec7b_unramified {E : Type*} [Field E] [Algebra F E]
    (g : rayClassField (sec7b_mod I S f) ≃+* E)
    (hg : ∀ c, g (algebraMap k _ c) = algebraMap F E (f c))
    (τ : {τ : InfinitePlace F // τ.IsReal}) (hτ : τ ∉ S) : τ.val.IsUnramifiedIn E := by
  let m := sec7b_mod I S f
  have hn : ∀ v ∈ m.infinitePart, v.val ≠ (sec7b_pullReal f τ).val := by
    intro v hv he
    have hv' : v ∈ sec7b_pullReal f '' S := (Set.Finite.mem_toFinset _).mp hv
    obtain ⟨w, hw, rfl⟩ := hv'
    exact hτ (sec7b_pull_injective f (Subtype.ext he) ▸ hw)
  intro w hw
  have hc : (w.comap g.toRingHom).comap (algebraMap k _) = (sec7b_pullReal f τ).val := by
    have h : g.toRingHom.comp (algebraMap k _) = (algebraMap F E).comp f.toRingHom :=
      RingHom.ext hg
    rw [← InfinitePlace.comap_comp, h, InfinitePlace.comap_comp, hw]
    rfl
  have : (w.comap g.toRingHom).LiesOver (sec7b_pullReal f τ).val :=
    InfinitePlace.liesOver_iff_comap_eq.mpr hc
  have hu := (isAdmissibleModulus_rayClassField m).isUnramified_of_forall_ne hn (w.comap g.toRingHom)
  apply InfinitePlace.isUnramified_iff.mpr
  left
  apply (InfinitePlace.isReal_comap_iff g).mp
  exact (InfinitePlace.isUnramified_iff.mp hu).resolve_right
    (InfinitePlace.not_isComplex_iff_isReal.mpr (hc.symm ▸ (sec7b_pullReal f τ).property))

end RealTransport

section RealArtin

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

/-- Clear the denominator by a positive factor congruent to one. Multiplication by
d² times a totally positive lift of d⁻² preserves both the residue and every sign. -/
private theorem sec7b_integral_sign (I : (Ideal (𝓞 F))⁰) (s : Signs) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ a - 1 ∈ I.val ∧
      ∀ ν : S, SignType.sign (InfinitePlace.embedding_of_isReal ν.val.property a) = (s ν).val := by
  obtain ⟨z, ⟨b, d, hd, hu, hb, hbd⟩, hs⟩ := exists_hasSignedResidue I S 1 s
  obtain ⟨u, hu'⟩ := (hu.pow 2).exists_right_inv
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨c, hc, hc₀, hcpos⟩ := NumberField.exists_isTotallyPositive_sub_mem
    (nonZeroDivisors.ne_zero I.property) c₀
  have hdF : (d : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd
  have hb0 : b ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp
    (hb.symm ▸ mul_ne_zero z.ne_zero hdF : (b : F) ≠ 0)
  refine ⟨b * d * c, mul_ne_zero (mul_ne_zero hb0 hd) hc, ?_, fun ν ↦ ?_⟩
  · rw [← Ideal.Quotient.eq, map_mul, map_mul, hbd, Units.val_one, one_mul,
      Ideal.Quotient.eq.mpr hc₀, map_one, ← sq]
    exact hu'
  · have hsign : SignType.sign (InfinitePlace.embedding_of_isReal ν.val.property (z : F)) =
        (s ν).val := congrArg (fun t : Signs ↦ (t ν).val) hs
    have hdc : 0 < InfinitePlace.embedding_of_isReal ν.val.property ((d : F) ^ 2 * (c : F)) :=
      isTotallyPositive_iff.mp ((isTotallyPositive_sq hdF).mul hcpos) _ ν.val.property
    have he : ((b * d * c : 𝓞 F) : F) = (z : F) * ((d : F) ^ 2 * (c : F)) := by
      have hmul (x y : 𝓞 F) : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
      simp only [hmul, hb, sq, mul_assoc]
    rw [he, map_mul, sign_mul, sign_pos hdc, mul_one, hsign]

variable {k : Type} [Field k] [NumberField k]

private theorem sec7b_local_conj {L : Type} [Field L] [NumberField L] [Algebra k L]
    [IsAbelianGalois k L] (v : InfinitePlace k) (ι : L →+* ℂ)
    (hι : InfinitePlace.mk (ι.comp (algebraMap k L)) = v)
    (σ : Gal(L/k)) (hσ : ComplexEmbedding.IsConj ι σ) :
    infiniteLocalArtinAt k L v (-1) = Group.Abelianization.of σ := by
  let w := InfinitePlace.mk ι
  have : w.LiesOver v := InfinitePlace.liesOver_iff_comap_eq.mpr hι
  rcases w.isUnramified_or_isRamified k with hu | hr
  · rw [infiniteLocalArtinAt_eq_one_of_isUnramified v w hu, hσ.isUnramified_mk_iff.mp hu, map_one]
  · have he : ComplexEmbedding.IsConj w.embedding σ := by
      rcases InfinitePlace.embedding_mk_eq ι with h | h
      · exact (h.symm ▸ hσ : ComplexEmbedding.IsConj (InfinitePlace.mk ι).embedding σ)
      · dsimp only [w]
        rw [h]
        apply RingHom.ext
        intro x
        exact (congrArg (starRingEnd ℂ) (hσ.eq x)).symm
    rw [TauCeti.NumberField.eq_complexConjugationAt k hr he]
    exact infiniteLocalArtinAt_eq_complexConjugationAt v w hr (by simp)

/-- The idèle with component −1 at w and 1 elsewhere computes complex conjugation
by local-global compatibility, including when w stays real. -/
private theorem sec7b_small_conj (m : Modulus k) [DecidableEq m.infinitePart]
    (w : m.infinitePart) (ι : rayClassField m →+* ℂ)
    (hι : InfinitePlace.mk (ι.comp (algebraMap k _)) = w.val.val)
    (σ : Gal(rayClassField m/k)) (hσ : ComplexEmbedding.IsConj ι σ) :
    rayClassArtinEquiv m (residueSignRayClass m (1, Pi.mulSingle w (-1))) = σ := by
  apply Group.Abelianization.of_injective
  rw [← rayClassQuotient_ofCompletion_neg_one, rayClassArtinEquiv_apply,
    of_rayClassArtinMap_rayClassQuotient _ (rayClassField m).val,
    IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal]
  exact sec7b_local_conj w.val.val ι hι σ hσ

end RealArtin

section SignTransport

open TauCeti.GlobalNumberFields

variable {k : Type} [Field k] [NumberField k] (f : k ≃+* F) (I S)

private def sec7b_place (τ : S) : (sec7b_mod I S f).infinitePart :=
  ⟨sec7b_pullReal f τ.val, (Set.Finite.mem_toFinset _).mpr (Set.mem_image_of_mem _ τ.property)⟩

open Classical in
private theorem sec7b_sign_data (τ : S) (a : 𝓞 F) (ha : a - 1 ∈ I.val)
    (hs : ∀ ν : S, SignType.sign (InfinitePlace.embedding_of_isReal ν.val.property a) =
      (singleSign S τ ν).val) (x : primeToSubgroup (sec7b_mod I S f))
    (hx : ((x : kˣ) : k) = (RingOfIntegers.mapRingEquiv f).symm a) :
    residueSignHom (sec7b_mod I S f) x = (1, Pi.mulSingle (sec7b_place I S f τ) (-1)) := by
  let r := RingOfIntegers.mapRingEquiv f
  let m := sec7b_mod I S f
  refine Prod.ext ?_ ?_
  · rw [residueSignHom_fst]
    apply Units.ext
    rw [coe_residueHom, Units.val_one, residue_eq x (a := r.symm a) (b := 1)
      (by rw [sub_self]; exact m.finitePart.zero_mem) (by rw [map_one, one_mul]; exact hx.symm)]
    refine (Ideal.Quotient.eq.mpr ?_).trans (map_one _)
    exact (Ideal.mem_comap.mpr (by rw [map_sub, map_one, RingEquiv.apply_symm_apply]; exact ha) :
      r.symm a - 1 ∈ I.val.comap r)
  · rw [residueSignHom_snd]
    dsimp only
    funext ν
    have hv : ν.val ∈ sec7b_pullReal f '' S := (Set.Finite.mem_toFinset _).mp ν.property
    obtain ⟨v, hv, he⟩ := hv
    let t : S := ⟨v, hv⟩
    have ht : sec7b_place I S f t = ν := Subtype.ext he
    have hx' : InfinitePlace.embedding_of_isReal (sec7b_place I S f t).val.property ((x : kˣ) : k) =
        InfinitePlace.embedding_of_isReal t.val.property a := by
      dsimp only [sec7b_place, sec7b_pullReal]
      rw [InfinitePlace.embedding_of_isReal_comap (f : k →+* F) t.val.property, hx]
      exact congrArg (fun b : 𝓞 F ↦ InfinitePlace.embedding_of_isReal t.val.property b)
        (r.apply_symm_apply a)
    rw [← ht, modulusSignHom_apply]
    have h := hs t
    by_cases hne : t = τ
    · rw [hne, singleSign_self] at h
      rw [hne] at hx' ⊢
      rw [Pi.mulSingle_eq_same, signHom_apply_eq_neg_one_iff, hx']
      exact sign_eq_neg_one_iff.mp h
    · have hn : sec7b_place I S f t ≠ sec7b_place I S f τ :=
        fun he ↦ hne (Subtype.ext (sec7b_pull_injective f (congrArg Subtype.val he)))
      rw [singleSign_of_ne S hne] at h
      rw [Pi.mulSingle_eq_of_ne hn, signHom_apply_eq_one_iff, hx']
      exact sign_eq_one_iff.mp h

open Classical in
/-- Compare the two single-sign classes via the same integral principal ideal.
The generator has residue 1, so the only nontrivial component is the sign at τ. -/
private theorem sec7b_sign_class (τ : S)
    (e : TauCeti.GlobalNumberFields.RayClassGroup (sec7b_mod I S f) ≃* Masullo.ADIII.RayClassGroup I S)
    (he : ∀ J, e (idealClass (sec7b_mod I S f) J) =
      Masullo.ADIII.RayClassGroup.mk I S (sec7b_push I S f J)) :
    e (residueSignRayClass (sec7b_mod I S f) (1, Pi.mulSingle (sec7b_place I S f τ) (-1))) =
      sec7b_delta I S (QuotientGroup.mk (1, singleSign S τ)) := by
  obtain ⟨a, ha, haI, hs⟩ := sec7b_integral_sign I (singleSign S τ)
  let J : (Ideal (𝓞 F))⁰ := ⟨Ideal.span {a}, mem_nonZeroDivisors_of_ne_zero
    (Ideal.span_singleton_eq_bot.not.mpr ha)⟩
  have hJ : IsCoprime J.val I.val := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    exact Submodule.mem_sup.mpr ⟨a, Ideal.subset_span (Set.mem_singleton _),
      -(a - 1), I.val.neg_mem haI, by ring⟩
  let P : integralIdealsPrimeTo (sec7b_mod I S f) := ⟨_, sec7b_comap_mem I S f J hJ⟩
  let r := RingOfIntegers.mapRingEquiv f
  have hp : P.val = Ideal.span {r.symm a} := by
    have hh : Ideal.map r (Ideal.span {r.symm a}) = J.val := by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.apply_symm_apply]
    exact (congrArg (Ideal.comap r) hh.symm).trans (Ideal.comap_map_of_bijective r r.bijective)
  obtain ⟨x, hx, hx'⟩ := exists_idealClass_eq_principalRayClass (J := P) hp
  let z := Units.mk0 (a : F) (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  have hz : HasSignedResidue I S z 1 (singleSign S τ) := by
    refine ⟨⟨a, 1, one_ne_zero, by rw [map_one]; exact isUnit_one, ?_, ?_⟩,
      funext fun ν ↦ Units.ext (hs ν)⟩
    · rw [RingOfIntegers.coe_eq_algebraMap (1 : 𝓞 F), map_one, mul_one]; rfl
    · rw [Units.val_one, one_mul, Ideal.Quotient.eq]; exact haI
  rw [← sec7b_sign_data I S f τ a haI hs x hx, residueSignRayClass_residueSignHom,
    ← hx', he, sec7b_delta_apply hz]
  apply congrArg (Masullo.ADIII.RayClassGroup.mk I S)
  refine Subtype.ext ((sec7b_push_comap I S f J hJ).trans (Units.ext ?_))
  rw [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal]
  exact FractionalIdeal.coeIdeal_span_singleton _

end SignTransport

section ConjugationComparison

open TauCeti.ClassFieldTheory

private theorem sec7b_delta_injective : Function.Injective (sec7b_delta I S) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  apply (QuotientGroup.eq_one_iff (N := (signedUnitHom I S).range) y).mpr
  rw [← rayDelta_ker]
  exact MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hx)

variable {k : Type} [Field k] [NumberField k] (f : k ≃+* F)
variable {E : Type*} [Field E] [Algebra F E]

private theorem sec7b_conj_reciprocity (g : rayClassField (sec7b_mod I S f) ≃+* E)
    (hg : ∀ c, g (algebraMap k _ c) = algebraMap F E (f c))
    (τ : S) (ι : E →+* ℂ) (hι : InfinitePlace.mk (ι.comp (algebraMap F E)) = τ.val.val)
    (σ : Gal(E/F)) (hσ : ∀ x, ι (σ x) = starRingEnd ℂ (ι x)) :
    ∃ A : RayClassGroup I S ≃* Gal(E/F), sec7b_reciprocity I S A ∧
      A (sec7b_delta I S (QuotientGroup.mk (1, singleSign S τ))) = σ := by
  classical
  let m := sec7b_mod I S f
  let u := RingEquiv.algAutCongr f g hg
  let j := ι.comp g.toRingHom
  have hj : InfinitePlace.mk (j.comp (algebraMap k _)) = (sec7b_place I S f τ).val.val := by
    have h : j.comp (algebraMap k _) = (ι.comp (algebraMap F E)).comp f.toRingHom :=
      RingHom.ext fun x ↦ congrArg ι (hg x)
    rw [h, ← InfinitePlace.comap_mk, hι]
    rfl
  have hc : ComplexEmbedding.IsConj j (u.symm σ) := by
    apply RingHom.ext
    intro x
    have hh := congrArg (fun t : Gal(E/F) ↦ t (g x)) (u.apply_symm_apply σ)
    dsimp only [u] at hh
    rw [RingEquiv.algAutCongr_apply, RingEquiv.symm_apply_apply] at hh
    exact ((congrArg ι hh).trans (hσ (g x))).symm
  obtain ⟨e, he⟩ := sec7b_rayEquiv I S f
  refine ⟨e.symm.trans ((rayClassArtinEquiv m).trans u),
    sec7b_transport_reciprocity I S f g hg e he, ?_⟩
  rw [← sec7b_sign_class I S f τ e he, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.trans_apply, sec7b_small_conj m _ j hj (u.symm σ) hc, MulEquiv.apply_symm_apply]

end ConjugationComparison

/-- Paper: Complete Lemma III.2.5.2.5, p. 271. Above τ ∈ S complex conjugation has class [(1, ε_τ)]: if
ι : Ω → ℂ restricts on F to the real place τ and σ ∈ Gal(H̄/H) acts as complex conjugation
through ι, then ρ_{I,S}(σ) = [(1, ε_τ)]. -/
theorem IsSignedRealization.complexConj [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]
    {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (τ : S) (ι : Ω →+* ℂ) (hι : InfinitePlace.mk (ι.comp (algebraMap F Ω)) = τ.val.val)
    (σ : Gal(Ω/H)) (hσ : ∀ x : Ω, ι (σ x) = starRingEnd ℂ (ι x)) :
    ρ σ = QuotientGroup.mk (1, singleSign S τ) := by
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  let L := realizationField ρ
  have : FiniteDimensional H L := (sec7b_fixedField_ker ρ hρ.1).1
  have : NumberField L := NumberField.of_module_finite H L
  have : IsGalois H L := (sec7b_fixedField_ker ρ hρ.1).2.1
  have : IsGalois F L := hρ.isGalois
  have : Small.{0} F := Module.Finite.small ℚ F
  let k := Shrink.{0} F
  let f : k ≃+* F := Shrink.ringEquiv F
  have : NumberField k := NumberField.of_ringEquiv F k f.symm
  obtain ⟨g', hg⟩ := sec7b_model_iso f _ hρ.isSignedRayField
  let j := ι.comp (algebraMap L Ω)
  have hj : InfinitePlace.mk (j.comp (algebraMap F L)) = τ.val.val := by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq F L Ω]
    exact hι
  let s := (σ.restrictNormal L).restrictScalars F
  have hs (x : L) : j (s x) = starRingEnd ℂ (j x) :=
    (congrArg ι (σ.restrictNormal_commutes L x)).trans (hσ x)
  obtain ⟨A, hA, h⟩ := sec7b_conj_reciprocity (I := I) (E := L) f g' hg τ j hj s hs
  exact sec7b_delta_injective (A.injective ((sec7b_artin_action hρ L A hA σ).trans h.symm))

/-- Paper: Complete Lemma III.2.5.2.5, p. 271. Every real place outside S splits in F_{I,S}: every place of
the point field above it is real. -/
theorem IsSignedRealization.isUnramifiedIn_of_not_mem [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) (τ : {τ : InfinitePlace F // τ.IsReal}) (hτ : τ ∉ S) :
    τ.val.IsUnramifiedIn ((realizationField ρ).restrictScalars F) := by
  have : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F H Ω
  have : Small.{0} F := Module.Finite.small ℚ F
  let k := Shrink.{0} F
  let f : k ≃+* F := Shrink.ringEquiv F
  have : NumberField k := NumberField.of_ringEquiv F k f.symm
  obtain ⟨g', hg⟩ := sec7b_model_iso f _ hρ.isSignedRayField
  exact sec7b_unramified f g' hg τ hτ

end Realization

section Witnesses

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {Ω : Type*} [Field Ω] [Algebra H Ω]

/-- At unit finite modulus with no real places the signed residue class group is trivial. -/
theorem signedResidueClass_unitLevel_empty_subsingleton :
    Subsingleton (SignedResidueClass (unitLevel F) (∅ : Set {τ : InfinitePlace F // τ.IsReal})) := by
  have : Subsingleton (𝓞 F ⧸ (unitLevel F).val) :=
    Ideal.Quotient.subsingleton_iff.mpr (unitLevel_val (F := F))
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Paper: Complete Definition III.2.5.1.1, p. 268. Joint non-vacuity of `IsSignedRealization` at the trivial
level: at unit finite modulus with S = ∅ the trivial character is a realization. -/
theorem isSignedRealization_unitLevel_empty (g : Ground F H) :
    IsSignedRealization (unitLevel F) ∅ g (1 : Gal(Ω/H) →* SignedResidueClass (unitLevel F) ∅) := by
  have := signedResidueClass_unitLevel_empty_subsingleton (F := F)
  refine ⟨@continuous_const _ _ _ ⊥ _, ∅, fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})

/-- Paper: ADIII Definition 7.1, Lemmas 7.2, 7.5 and 7.9, pp. 25–27. Joint non-vacuity and
nontriviality over the rational ground with I = (3) and the real place: there exist a
nontrivial realization ρ (point field ℚ(ζ₃)), a nontrivial arithmetic Artin map `art`
satisfying `IsRayArtinMap`, and an embedding ι : ℚ̄ → ℂ with complex conjugation σ satisfying
the hypotheses of `IsSignedRealization.complexConj` with ρ σ = [(1, ε_τ)] ≠ 1. -/
theorem rationalThreeRealizationWitness :
    ∃ (g : Ground ℚ ℚ) (I : (Ideal (𝓞 ℚ))⁰)
      (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* SignedResidueClass I (Set.univ : Set RealPlaces))
      (art : idealsPrimeToLevel I →*
        ((realizationField ρ).restrictScalars ℚ ≃ₐ[ℚ] (realizationField ρ).restrictScalars ℚ))
      (τ : (Set.univ : Set RealPlaces)) (ι : AlgebraicClosure ℚ →+* ℂ)
      (σ : Gal(AlgebraicClosure ℚ/ℚ)),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      IsSignedRealization I Set.univ g ρ ∧ ρ ≠ 1 ∧
      IsRayArtinMap I ((realizationField ρ).restrictScalars ℚ) art ∧ art ≠ 1 ∧
      InfinitePlace.mk (ι.comp (algebraMap ℚ (AlgebraicClosure ℚ))) = τ.val.val ∧
      (∀ x : AlgebraicClosure ℚ, ι (σ x) = starRingEnd ℂ (ι x)) ∧
      ρ σ = QuotientGroup.mk (1, singleSign (Set.univ : Set RealPlaces) τ) ∧ ρ σ ≠ 1 := by
  obtain ⟨g, _, _, I, _, _, τ, _, hI, _, _, hne, _⟩ := rationalThreeReductionAndIdelicWitness
  let ι := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  have hι : InfinitePlace.mk (ι.comp (algebraMap ℚ (AlgebraicClosure ℚ))) = τ.val.val :=
    Subsingleton.elim _ _
  have hc : ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ComplexEmbedding.IsConj ι σ := by
    by_cases hr : (InfinitePlace.mk ι).IsReal
    · exact ⟨1, ComplexEmbedding.isConj_one_iff.mpr (InfinitePlace.isReal_mk_iff.mp hr)⟩
    · apply InfinitePlace.exists_isConj_of_isRamified
      refine InfinitePlace.isRamified_iff.mpr ⟨InfinitePlace.not_isReal_iff_isComplex.mp hr, ?_⟩
      rw [InfinitePlace.comap_mk, hι]
      exact τ.val.property
  obtain ⟨σ, hσ⟩ := hc
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := AlgebraicClosure ℚ) I Set.univ g
  obtain ⟨art, hart, hsurj, _⟩ := exists_isRayArtinMap _ hρ.isSignedRayField
  have he := hρ.complexConj τ ι hι σ hσ.eq
  have hn : ρ σ ≠ 1 := he ▸ hne
  refine ⟨g, I, ρ, art, τ, ι, σ, hI, hρ, fun h ↦ hn (by rw [h]; rfl), hart, ?_,
    hι, hσ.eq, he, hn⟩
  intro h
  have : IsGalois ℚ (realizationField ρ) := (sec7b_fixedField_ker ρ hρ.1).2.1
  obtain ⟨J, hJ⟩ := hsurj ((σ.restrictNormal (realizationField ρ)).restrictScalars ℚ)
  rw [h] at hJ
  exact hn ((sec7b_restrict_eq_one hρ.1 σ).mp hJ.symm)

end Witnesses

end Masullo.ADIII
