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

/-- Paper: Complete Lemma III.2.5.1.2, p. 268. The point field L of a realization is Galois over F. -/
theorem IsSignedRealization.isGalois [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]
    {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) :
    IsGalois F ((realizationField ρ).restrictScalars F) := by
  sorry

/-- Paper: Complete Lemma III.2.5.1.3, p. 268. Two finite Galois extensions K, K' of F inside F̄ with the same
completely split primes outside a finite set T coincide. A prime splits completely in K when
it has [K : F] primes above it in 𝒪_K. -/
theorem eq_of_splitsCompletely_iff [Algebra F Ω] (K K' : IntermediateField F Ω)
    [FiniteDimensional F K] [FiniteDimensional F K'] [IsGalois F K] [IsGalois F K']
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, ((v.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K ↔
      (v.asIdeal.primesOver (𝓞 K')).ncard = Module.finrank F K')) :
    K = K' := by
  sorry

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
  sorry

/-- Paper: Complete Proposition III.2.5.1.4, p. 269. Hence L is uniquely determined over F by the splitting
characterization of the ray class field of modulus (I, S): it equals every field with that
characterization (Lemma 7.3). -/
theorem IsSignedRealization.restrictScalars_eq [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (K : IntermediateField F Ω) (hK : IsSignedRayField I S K) :
    (realizationField ρ).restrictScalars F = K := by
  sorry

variable (I S) in
/-- Paper: Complete Lemma III.2.5.2.1, p. 269. The global existence theorem over H (applied to the kernel of
Θ_{I,S} on the ray class group of H of modulus (IB, S_H), Lemma 5.10) supplies a realization
(7.1.2). Standard result: the existence theorem of global class field theory over H
(Neukirch, Algebraic Number Theory, Ch. VI, cited as [10, Ch. VI] in the paper). -/
theorem exists_isSignedRealization [IsAlgClosure H Ω] (g : Ground F H) :
    ∃ ρ : Gal(Ω/H) →* SignedResidueClass I S, IsSignedRealization I S g ρ := by
  sorry

/-- Paper: Complete Lemma III.2.5.2.1, p. 269. The kernel of a realization has fixed field the ray class field
F_{I,S}: viewed over F, the point field is finite abelian over F and its completely split
primes away from I are exactly the primes with a generator ≡ 1 mod I positive at S. -/
theorem IsSignedRealization.isSignedRayField [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    IsSignedRayField I S ((realizationField ρ).restrictScalars F) := by
  sorry

variable (I) in
/-- Paper: Complete Lemma III.2.5.2.1, (III.2.5.2.1)–(III.2.5.2.2), pp. 269, 270. The arithmetic Artin map
Art_{I,S} : 𝓘(I) → Gal(K/F) of an extension K of F, characterized on primes: for v ∤ I
the image of 𝔭_v is an arithmetic Frobenius at every prime of 𝒪_K above 𝔭_v. -/
@[expose] def IsRayArtinMap [Algebra F Ω] (K : IntermediateField F Ω)
    (art : idealsPrimeToLevel I →* (K ≃ₐ[F] K)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) (Q : Ideal (𝓞 K)), Q.IsPrime →
    Q.LiesOver v.asIdeal →
      (RingOfIntegers.mapAlgEquiv (art (primeToLevel I v hv))).toAlgHom.IsArithFrobAt Q

/-- Paper: Complete Lemma III.2.5.2.1, proof, p. 269. Standard result: the Artin reciprocity law for the ray
class field (Neukirch, Algebraic Number Theory, Ch. VI, cited as [10, Ch. VI] in the paper).
For K with the split-prime characterization of F_{I,S} there is an arithmetic Artin map
𝓘(I) → Gal(K/F); it is surjective with kernel the ray principal subgroup 𝒫^1_{I,S}, so it
induces Art_{I,S} : Cl_{I,S}(F) ≃ Gal(F_{I,S}/F). -/
theorem exists_isRayArtinMap [Algebra F Ω] [IsAlgClosure F Ω] (K : IntermediateField F Ω)
    (hK : IsSignedRayField I S K) :
    ∃ art : idealsPrimeToLevel I →* (K ≃ₐ[F] K), IsRayArtinMap I K art ∧
      Function.Surjective art ∧ art.ker = rayPrincipalSubgroup I S := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Paper: Complete Lemma III.2.5.2.5, p. 271. Above τ ∈ S complex conjugation has class [(1, ε_τ)]: if
ι : Ω → ℂ restricts on F to the real place τ and σ ∈ Gal(H̄/H) acts as complex conjugation
through ι, then ρ_{I,S}(σ) = [(1, ε_τ)]. -/
theorem IsSignedRealization.complexConj [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]
    {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (τ : S) (ι : Ω →+* ℂ) (hι : InfinitePlace.mk (ι.comp (algebraMap F Ω)) = τ.val.val)
    (σ : Gal(Ω/H)) (hσ : ∀ x : Ω, ι (σ x) = starRingEnd ℂ (ι x)) :
    ρ σ = QuotientGroup.mk (1, singleSign S τ) := by
  sorry

/-- Paper: Complete Lemma III.2.5.2.5, p. 271. Every real place outside S splits in F_{I,S}: every place of
the point field above it is real. -/
theorem IsSignedRealization.isUnramifiedIn_of_not_mem [Algebra F Ω] [IsScalarTower F H Ω]
    [IsAlgClosure H Ω] {g : Ground F H} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) (τ : {τ : InfinitePlace F // τ.IsReal}) (hτ : τ ∉ S) :
    τ.val.IsUnramifiedIn ((realizationField ρ).restrictScalars F) := by
  sorry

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
  sorry

end Witnesses

end Masullo.ADIII
