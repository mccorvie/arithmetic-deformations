module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Basic
import Masullo.PartIII.Chapter1.FormalModules.PrimeGenerators_Imports

/-! Complete, Part III, Chapter 1.

ADIII v1, §1.1–1.2. The arithmetic Artin map, chosen generators and ideal logarithm. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Definition III.1.2.1.1, p. 234. Regard a finite prime as a nonzero integral ideal. -/
@[expose] def primeIdeal (v : HeightOneSpectrum (𝓞 F)) : (Ideal (𝓞 F))⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩

/-- Paper: Complete Definition III.1.2.1.1, p. 234. An ordinary Hilbert class field with its arithmetic Artin
isomorphism. The extension is abelian, unramified at finite primes and split at real places.
On primes the Artin isomorphism induces the residue-cardinality power map. -/
structure Ground (F H : Type*) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] where
  abelian : IsAbelianGalois F H
  unramified (w : HeightOneSpectrum (𝓞 H)) : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal
  infinitePlaces : IsUnramifiedAtInfinitePlaces F H
  artin : ClassGroup (𝓞 F) ≃* Gal(H/F)
  arithmetic (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (RingOfIntegers.mapAlgEquiv (artin (ClassGroup.mk0 (primeIdeal v)))).toAlgHom.IsArithFrobAt
      w.asIdeal

/-- Paper: Complete Definition III.1.2.2.1, p. 235. The arithmetic Artin automorphism of a nonzero integral ideal.
At a prime this is the Frobenius of Definition 1.1. -/
@[expose] def Ground.sigma (g : Ground F H) (I : (Ideal (𝓞 F))⁰) : Gal(H/F) :=
  g.artin (ClassGroup.mk0 I)

/-- Paper: Complete Definition III.1.2.1.2, p. 234. Generators of the extended prime ideals, prior to imposing
the commutation law on pairs of primes. -/
structure PrimeGenerators (F H : Type*) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] where
  pi (v : HeightOneSpectrum (𝓞 F)) : 𝓞 H
  generates (v : HeightOneSpectrum (𝓞 F)) :
    Ideal.span {pi v} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))

/-- Paper: Complete Definition III.1.2.1.2, p. 234. Condition (*) for a family of prime generators.
Forward proof: Masullo.ArithmeticDeformations.III.Sec2 (existence in Proposition 2.2). -/
structure CoherentGenerators (g : Ground F H) extends PrimeGenerators F H where
  commute (v u : HeightOneSpectrum (𝓞 F)) :
    pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) (pi u) =
    pi u * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u)) (pi v)

/-- Paper: Complete Definition III.1.2.1.3, p. 234. The product of the successive conjugates of a prime
generator over one Frobenius cycle. Its descent for a coherent family is Lemma 2.3. -/
@[expose] def normParameter (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
    (b : {x : 𝓞 H // Ideal.span {x} = v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))}) : 𝓞 H :=
  let σ := g.sigma (primeIdeal v)
  ∏ j ∈ Finset.range (orderOf σ), RingOfIntegers.mapAlgEquiv (σ ^ j) b.val

variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Definition III.1.2.2.1, p. 235. Multiply prime pairs in the given order by the
semidirect product law. The first coordinate stays in the integers of the class field. -/
@[expose] def primePairProduct (vs : List (HeightOneSpectrum (𝓞 F))) : 𝓞 H × Gal(H/F) :=
  vs.foldr (fun v t ↦
    let σ := g.sigma (primeIdeal v)
    (c.pi v * RingOfIntegers.mapAlgEquiv σ t.1, σ * t.2)) (1, 1)

/-- Paper: Complete Definition III.1.2.2.1, p. 235. The first component of the product for an ideal, using a
list representing its prime-factor multiset with multiplicities. The empty product gives one. -/
@[expose] def idealPrincipalizer (I : (Ideal (𝓞 F))⁰) : 𝓞 H :=
  let vs := (normalizedFactors I.val).attach.map fun v ↦
    HeightOneSpectrum.ofPrime (prime_of_normalized_factor v.val v.property)
  (primePairProduct c vs.toList).1

section PrimePairHelpers

private theorem sigma_one (g : Ground F H) : g.sigma 1 = 1 := by
  simp only [Ground.sigma, map_one]

private theorem sigma_mul (g : Ground F H) (I J : (Ideal (𝓞 F))⁰) :
    g.sigma (I * J) = g.sigma I * g.sigma J := by
  simp only [Ground.sigma, map_mul]

private theorem sigma_comm (g : Ground F H) (I J : (Ideal (𝓞 F))⁰) :
    g.sigma I * g.sigma J = g.sigma J * g.sigma I := by
  rw [← sigma_mul, mul_comm, sigma_mul]

private theorem mapAlgEquiv_one_apply (x : 𝓞 H) :
    RingOfIntegers.mapAlgEquiv (1 : Gal(H/F)) x = x := by
  ext
  rfl

private theorem mapAlgEquiv_mul_apply (σ τ : Gal(H/F)) (x : 𝓞 H) :
    RingOfIntegers.mapAlgEquiv (σ * τ) x =
      RingOfIntegers.mapAlgEquiv σ (RingOfIntegers.mapAlgEquiv τ x) := by
  ext
  rfl

private theorem primePairProduct_nil : primePairProduct c [] = (1, 1) := rfl

private theorem primePairProduct_cons (v : HeightOneSpectrum (𝓞 F))
    (vs : List (HeightOneSpectrum (𝓞 F))) :
    primePairProduct c (v :: vs) =
      (c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) (primePairProduct c vs).1,
       g.sigma (primeIdeal v) * (primePairProduct c vs).2) := rfl

private theorem primePairProduct_snd (vs : List (HeightOneSpectrum (𝓞 F))) :
    (primePairProduct c vs).2 = g.sigma (vs.map primeIdeal).prod := by
  induction vs with
  | nil => simp only [primePairProduct_nil, List.map_nil, List.prod_nil, sigma_one]
  | cons v vs ih =>
    simp only [primePairProduct_cons, List.map_cons, List.prod_cons, ih, sigma_mul]

private theorem primePairProduct_append (vs ws : List (HeightOneSpectrum (𝓞 F))) :
    primePairProduct c (vs ++ ws) =
      ((primePairProduct c vs).1 *
          RingOfIntegers.mapAlgEquiv (primePairProduct c vs).2 (primePairProduct c ws).1,
       (primePairProduct c vs).2 * (primePairProduct c ws).2) := by
  induction vs with
  | nil =>
    simp only [List.nil_append, primePairProduct_nil, one_mul, mapAlgEquiv_one_apply]
  | cons v vs ih =>
    simp only [List.cons_append, primePairProduct_cons, ih, map_mul,
      ← mapAlgEquiv_mul_apply, mul_assoc]

private theorem primePairProduct_perm {vs ws : List (HeightOneSpectrum (𝓞 F))}
    (h : vs.Perm ws) : primePairProduct c vs = primePairProduct c ws := by
  induction h with
  | nil => rfl
  | cons v _ ih => simp only [primePairProduct_cons, ih]
  | swap u v l =>
    simp only [primePairProduct_cons, map_mul, ← mapAlgEquiv_mul_apply, ← mul_assoc]
    rw [c.commute v u, sigma_comm g (primeIdeal v) (primeIdeal u)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def primeFactorsList (I : (Ideal (𝓞 F))⁰) : List (HeightOneSpectrum (𝓞 F)) :=
  ((normalizedFactors I.val).attach.map fun v ↦
    HeightOneSpectrum.ofPrime (prime_of_normalized_factor v.val v.property)).toList

private theorem map_asIdeal_primeFactorsList (I : (Ideal (𝓞 F))⁰) :
    ((primeFactorsList I : Multiset (HeightOneSpectrum (𝓞 F))).map
      HeightOneSpectrum.asIdeal) = normalizedFactors I.val := by
  simp only [primeFactorsList, Multiset.coe_toList, Multiset.map_map, Function.comp_def,
    HeightOneSpectrum.ofPrime_asIdeal, Multiset.attach_map_val]

private theorem primeFactorsList_prod (I : (Ideal (𝓞 F))⁰) :
    ((primeFactorsList I).map primeIdeal).prod = I := by
  apply Subtype.ext
  have hval : (((primeFactorsList I).map primeIdeal).prod : Ideal (𝓞 F)) =
      ((primeFactorsList I : Multiset (HeightOneSpectrum (𝓞 F))).map
        HeightOneSpectrum.asIdeal).prod := by
    rw [Submonoid.coe_list_prod, List.map_map]
    exact (Multiset.prod_coe _).symm
  rw [hval, map_asIdeal_primeFactorsList]
  exact associated_iff_eq.mp (prod_normalizedFactors (mem_nonZeroDivisors_iff_ne_zero.mp I.property))

private theorem perm_primeFactorsList {I : (Ideal (𝓞 F))⁰}
    {vs : List (HeightOneSpectrum (𝓞 F))} (hvs : (vs.map primeIdeal).prod = I) :
    vs.Perm (primeFactorsList I) := by
  rw [← Multiset.coe_eq_coe]
  apply Multiset.map_injective (fun _ _ ↦ HeightOneSpectrum.asIdeal_inj)
  rw [map_asIdeal_primeFactorsList]
  have hprod : ((vs : Multiset (HeightOneSpectrum (𝓞 F))).map
      HeightOneSpectrum.asIdeal).prod = I.val := by
    rw [← hvs, Submonoid.coe_list_prod, List.map_map]
    exact (Multiset.prod_coe _).symm
  rw [← hprod, normalizedFactors_prod_of_prime]
  intro p hp
  rcases Multiset.mem_map.mp hp with ⟨v, -, rfl⟩
  exact v.prime

private theorem map_map_mapAlgEquiv (σ : Gal(H/F)) (K : Ideal (𝓞 F)) :
    (K.map (algebraMap (𝓞 F) (𝓞 H))).map (RingOfIntegers.mapAlgEquiv σ).toRingHom =
      K.map (algebraMap (𝓞 F) (𝓞 H)) := by
  rw [Ideal.map_map]
  congr 1
  exact (RingOfIntegers.mapAlgEquiv σ).toAlgHom.comp_algebraMap

private theorem span_primePairProduct_fst (vs : List (HeightOneSpectrum (𝓞 F))) :
    Ideal.span {(primePairProduct c vs).1} =
      ((vs.map primeIdeal).prod : Ideal (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 H)) := by
  induction vs with
  | nil =>
    simp only [primePairProduct_nil, List.map_nil, List.prod_nil, OneMemClass.coe_one,
      Ideal.span_singleton_one, Ideal.one_eq_top, Ideal.map_top]
  | cons v vs ih =>
    rw [primePairProduct_cons, ← Ideal.span_singleton_mul_span_singleton, c.generates v]
    have hmap : Ideal.span {(RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))
        (primePairProduct c vs).1)} =
        (Ideal.span {(primePairProduct c vs).1}).map
          (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [hmap, ih, map_map_mapAlgEquiv, ← Ideal.map_mul]
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, primeIdeal]

end PrimePairHelpers

/-- Paper: Complete Lemma III.1.2.2.2, p. 235. Every ordering of the prime factors gives the same pair,
including the arithmetic Artin automorphism in its second component. -/
theorem primePairProduct_eq (I : (Ideal (𝓞 F))⁰) (vs : List (HeightOneSpectrum (𝓞 F)))
    (hvs : (vs.map primeIdeal).prod = I) :
    primePairProduct c vs = (idealPrincipalizer c I, g.sigma I) := by
  apply Prod.ext
  · change (primePairProduct c vs).1 = (primePairProduct c (primeFactorsList I)).1
    exact congrArg Prod.fst (primePairProduct_perm c (perm_primeFactorsList hvs))
  · rw [primePairProduct_snd, hvs]

/-- Paper: Complete Lemma III.1.2.2.2, p. 235. The first component generates the extended ideal. -/
theorem idealPrincipalizer_generates (I : (Ideal (𝓞 F))⁰) :
    Ideal.span {idealPrincipalizer c I} = I.val.map (algebraMap (𝓞 F) (𝓞 H)) := by
  have h := span_primePairProduct_fst c (primeFactorsList I)
  rw [primeFactorsList_prod] at h
  exact h

/-- Paper: Complete Lemma III.1.2.2.2, p. 235. The generator of a nonzero extended ideal is nonzero,
so its inverse in the logarithm is a genuine field inverse. -/
theorem idealPrincipalizer_ne_zero (I : (Ideal (𝓞 F))⁰) : idealPrincipalizer c I ≠ 0 := by
  intro h0
  have hspan := idealPrincipalizer_generates c I
  rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 H)) := by
    have hcomp : Function.Injective ((algebraMap (𝓞 H) H).comp (algebraMap (𝓞 F) (𝓞 H))) := by
      rw [← IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H) H,
        IsScalarTower.algebraMap_eq (𝓞 F) F H]
      exact (FaithfulSMul.algebraMap_injective F H).comp RingOfIntegers.coe_injective
    exact Function.Injective.of_comp (f := algebraMap (𝓞 H) H) (by
      simpa only [RingHom.coe_comp] using hcomp)
  have hbot : I.val = ⊥ := (Ideal.map_eq_bot_iff_of_injective hinj).mp hspan.symm
  exact mem_nonZeroDivisors_iff_ne_zero.mp I.property hbot

/-- Paper: Complete Lemma III.1.2.2.2, p. 235. The coefficients multiply with the Artin twist of the first ideal. -/
theorem idealPrincipalizer_mul (I J : (Ideal (𝓞 F))⁰) :
    idealPrincipalizer c (I * J) = idealPrincipalizer c I *
      RingOfIntegers.mapAlgEquiv (g.sigma I) (idealPrincipalizer c J) := by
  have hI := primePairProduct_eq c I (primeFactorsList I) (primeFactorsList_prod I)
  have hJ := primePairProduct_eq c J (primeFactorsList J) (primeFactorsList_prod J)
  have hIJ_prod : ((primeFactorsList I ++ primeFactorsList J).map primeIdeal).prod = I * J := by
    rw [List.map_append, List.prod_append, primeFactorsList_prod, primeFactorsList_prod]
  have hIJ := primePairProduct_eq c (I * J) (primeFactorsList I ++ primeFactorsList J) hIJ_prod
  rw [primePairProduct_append, hI, hJ] at hIJ
  exact (congrArg Prod.fst hIJ).symm

/-- Paper: Complete Definition III.1.2.2.3, p. 235. The ideal sum with an index restriction, formed one
finite norm fibre at a time. The unrestricted and prime-to-a-given-prime sums occur in (1.2.3)
and (1.3.4) respectively. -/
@[expose] def idealSum (keep : (Ideal (𝓞 F))⁰ → Prop) : PowerSeries H := by
  classical
  exact PowerSeries.mk fun n ↦
    ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 F) n).toFinset
      with Ideal.absNorm I.val = n ∧ keep I, ((idealPrincipalizer c I : 𝓞 H) : H)⁻¹

/-- Paper: Complete Definition III.1.2.2.3, p. 235. The logarithm sums over all nonzero integral ideals,
including the unit ideal. Conjugation always acts by mapping the coefficients. -/
@[expose] def idealLog : PowerSeries H := idealSum c (fun _ ↦ True)

section IdealSumHelpers

private theorem coeff_idealSum_eq_zero (keep : (Ideal (𝓞 F))⁰ → Prop) (n : ℕ)
    (h : ∀ I : (Ideal (𝓞 F))⁰, Ideal.absNorm I.val = n → ¬ keep I) :
    PowerSeries.coeff n (idealSum c keep) = 0 := by
  classical
  rw [idealSum, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  have hmem := Finset.mem_filter.mp hI
  exact (h I hmem.2.1 hmem.2.2).elim

private theorem coeff_idealSum_eq_of_unique (keep : (Ideal (𝓞 F))⁰ → Prop) (n : ℕ)
    (I₀ : (Ideal (𝓞 F))⁰) (hnorm : Ideal.absNorm I₀.val = n) (hkeep : keep I₀)
    (huniq : ∀ I : (Ideal (𝓞 F))⁰, Ideal.absNorm I.val = n → keep I → I = I₀) :
    PowerSeries.coeff n (idealSum c keep) = ((idealPrincipalizer c I₀ : 𝓞 H) : H)⁻¹ := by
  classical
  rw [idealSum, PowerSeries.coeff_mk]
  have hfilt : (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 F) n).toFinset.filter
      (fun I ↦ Ideal.absNorm I.val = n ∧ keep I) = {I₀} := by
    ext I
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hn, hk⟩
      exact huniq I hn hk
    · rintro rfl
      exact ⟨hnorm.le, hnorm, hkeep⟩
  rw [hfilt, Finset.sum_singleton]

private theorem idealPrincipalizer_one : idealPrincipalizer c 1 = 1 := by
  have h := primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil])
  exact (congrArg Prod.fst h).symm

end IdealSumHelpers

/-- Paper: Complete Definition III.1.2.2.3, p. 235. The logarithm has zero constant coefficient. -/
theorem idealLog_constantCoeff : (idealLog c).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog]
  exact coeff_idealSum_eq_zero c (fun _ ↦ True) 0 fun I h0 _ ↦
    (Ideal.absNorm_pos_of_nonZeroDivisors I).ne' h0

/-- Paper: Complete Definition III.1.2.2.3, p. 235. The unit ideal contributes the unique linear term,
also after any coefficient conjugation. -/
theorem idealLog_coeff_one (σ : Gal(H/F)) :
    PowerSeries.coeff 1 ((idealLog c).map σ.toRingHom) = 1 := by
  rw [PowerSeries.coeff_map, idealLog,
    coeff_idealSum_eq_of_unique c (fun _ ↦ True) 1 1
      (by simp only [OneMemClass.coe_one, Ideal.one_eq_top, Ideal.absNorm_top])
      trivial
      (fun I hI _ ↦ Subtype.ext (by
        rw [Ideal.absNorm_eq_one_iff.mp hI, OneMemClass.coe_one, Ideal.one_eq_top])),
    idealPrincipalizer_one, RingOfIntegers.coe_eq_algebraMap, map_one, inv_one, map_one]

/-- Paper: Complete Definition III.1.2.2.3, p. 235. The unit ideal contributes one to the logarithm. -/
theorem idealLog_linear : PowerSeries.coeff 1 (idealLog c) = 1 := by
  have h := idealLog_coeff_one c 1
  rw [PowerSeries.coeff_map] at h
  exact h

/-- Paper: Complete Definition III.1.2.2.4, p. 235. The law in the chosen parameter is the inverse logarithm
applied to the sum of the two logarithms. -/
@[expose] def groupSeries : MvPowerSeries (Fin 2) H :=
  ((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).subst
    ((idealLog c).subst (MvPowerSeries.X 0) + (idealLog c).subst (MvPowerSeries.X 1))

/-- Paper: Complete Definition III.1.2.2.4, p. 235. Multiplication by an integer of the base field in the log
coordinate, transported back to the formal parameter. -/
@[expose] def scalarSeries (a : 𝓞 F) : PowerSeries H :=
  ((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).subst
    (algebraMap (𝓞 F) H a • idealLog c)

/-- Paper: Complete Definition III.1.2.2.4, p. 235. The coordinate ring of the disk is complete and adic
for the topology defined by powers of the parameter. -/
theorem formalDisk_isAdic (H : Type*) [Field H] [NumberField H] :
    let I := Ideal.span {PowerSeries.X (R := 𝓞 H)}
    @TauCeti.IsAdicRing (PowerSeries (𝓞 H)) _ I.adicTopology I.nonarchimedean.toIsTopologicalRing := by
  intro I
  have hI_eq : I = (⊥ : Ideal (𝓞 H)).comap PowerSeries.constantCoeff := by
    ext f
    simp only [I, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, Ideal.mem_comap,
      Ideal.mem_bot]
  have hComplete : IsAdicComplete I (PowerSeries (𝓞 H)) := by
    rw [hI_eq]
    exact PowerSeries.isAdicComplete_comap_constantCoeff (⊥ : Ideal (𝓞 H))
  let : TopologicalSpace (PowerSeries (𝓞 H)) := I.adicTopology
  let : IsTopologicalRing (PowerSeries (𝓞 H)) := I.nonarchimedean.toIsTopologicalRing
  exact ⟨I, ⟨{PowerSeries.X}, by simp only [I, Finset.coe_singleton]⟩, rfl, hComplete⟩

/-- Paper: Complete Definition III.1.2.2.4, p. 235. The underlying formal disk, as the formal spectrum
of the T-adic power series ring over the integers of H. -/
@[expose] def formalDisk (H : Type*) [Field H] [NumberField H] :
    AlgebraicGeometry.LocallyRingedSpace :=
  let I := Ideal.span {PowerSeries.X (R := 𝓞 H)}
  @TauCeti.FormalScheme.Spf (PowerSeries (𝓞 H)) _ I.adicTopology I.nonarchimedean.toIsTopologicalRing
    (formalDisk_isAdic H)

section RationalExampleHelpers

private theorem rat_isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
    Rat.ringOfIntegersEquiv.symm.surjective

private theorem rat_finrank_ringOfIntegers : Module.finrank ℤ (𝓞 ℚ) = 1 := by
  have e : 𝓞 ℚ ≃ₗ[ℤ] ℤ := AddEquiv.toIntLinearEquiv Rat.ringOfIntegersEquiv.toAddEquiv
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

private theorem rat_absNorm_span_natCast (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, rat_finrank_ringOfIntegers, pow_one]

private theorem rat_ideal_eq_span_absNorm (I : Ideal (𝓞 ℚ)) :
    I = Ideal.span {(Ideal.absNorm I : 𝓞 ℚ)} := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := rat_isPrincipalIdealRing
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal I
  set k : ℤ := Rat.ringOfIntegersEquiv x
  have hspan : Ideal.span {x} = Ideal.span {(k.natAbs : 𝓞 ℚ)} := by
    have hkx : x = (k.natAbs : 𝓞 ℚ) ∨ x = -(k.natAbs : 𝓞 ℚ) := by
      rcases Int.natAbs_eq k with h | h
      · left
        apply Rat.ringOfIntegersEquiv.injective
        rw [map_natCast]
        exact h
      · right
        apply Rat.ringOfIntegersEquiv.injective
        rw [map_neg, map_natCast]
        exact h
    rcases hkx with h | h
    · rw [h]
    · rw [h, Ideal.span_singleton_neg]
  have hI : I = Ideal.span {(k.natAbs : 𝓞 ℚ)} := by
    rw [hx]
    exact hspan
  rw [hI, rat_absNorm_span_natCast]

private theorem rat_gal_subsingleton : Subsingleton Gal(ℚ/ℚ) :=
  ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    have hσ := σ.commutes x
    have hτ := τ.commutes x
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hσ hτ
    rw [hσ, hτ]⟩

private theorem rat_classGroup_subsingleton : Subsingleton (ClassGroup (𝓞 ℚ)) := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := rat_isPrincipalIdealRing
  refine ⟨fun x y ↦ ?_⟩
  have h1 : ∀ z : ClassGroup (𝓞 ℚ), z = 1 := fun z ↦ by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective z
    exact (ClassGroup.mk0_eq_one_iff I.property).mpr (IsPrincipalIdealRing.principal I.val)
  rw [h1 x, h1 y]

private def ratGround : Ground ℚ ℚ where
  abelian :=
    have : Subsingleton Gal(ℚ/ℚ) := rat_gal_subsingleton
    { is_comm.comm := fun _ _ ↦ Subsingleton.elim _ _ }
  unramified w := by
    refine Algebra.FormallyUnramified.iff_comp_injective.mpr fun Q _ _ I _ f₁ f₂ _ ↦ ?_
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext w.asIdeal.primeCompl ?_
    ext x
    have h1 := f₁.commutes x
    have h2 := f₂.commutes x
    exact h1.trans h2.symm
  infinitePlaces := IsUnramifiedAtInfinitePlaces.id ℚ
  artin :=
    have : Subsingleton (ClassGroup (𝓞 ℚ)) := rat_classGroup_subsingleton
    have : Subsingleton Gal(ℚ/ℚ) := rat_gal_subsingleton
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  arithmetic v w _ := by
    intro x
    have hphi : (RingOfIntegers.mapAlgEquiv (1 : Gal(ℚ/ℚ))).toAlgHom x = x := rfl
    change (RingOfIntegers.mapAlgEquiv (1 : Gal(ℚ/ℚ))).toAlgHom x -
      x ^ Nat.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) ∈ w.asIdeal
    rw [hphi]
    have hunder : w.asIdeal.under (𝓞 ℚ) = w.asIdeal := Ideal.comap_id w.asIdeal
    rw [hunder]
    have : w.asIdeal.IsMaximal := w.isMaximal
    let : Field (𝓞 ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have : Finite (𝓞 ℚ ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let : Fintype (𝓞 ℚ ⧸ w.asIdeal) := Fintype.ofFinite (𝓞 ℚ ⧸ w.asIdeal)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card,
      FiniteField.pow_card, sub_self]

private def ratGenerators : CoherentGenerators ratGround where
  pi v := (v.asIdeal.absNorm : 𝓞 ℚ)
  generates v := by
    rw [← rat_ideal_eq_span_absNorm v.asIdeal]
    refine (Ideal.map_id v.asIdeal).symm.trans (congrArg (fun f ↦ Ideal.map f v.asIdeal) ?_)
    exact RingHom.ext fun _ ↦ RingOfIntegers.ext rfl
  commute v u := by
    have h1 : ratGround.sigma (primeIdeal v) = 1 := rfl
    have h2 : ratGround.sigma (primeIdeal u) = 1 := rfl
    rw [h1, h2, mapAlgEquiv_one_apply, mapAlgEquiv_one_apply, mul_comm]

private theorem rat_idealPrincipalizer_eq (I : (Ideal (𝓞 ℚ))⁰) :
    idealPrincipalizer ratGenerators I = (Ideal.absNorm I.val : 𝓞 ℚ) := by
  have hlist : ∀ vs : List (HeightOneSpectrum (𝓞 ℚ)),
      (primePairProduct ratGenerators vs).1 =
        (Ideal.absNorm ((vs.map primeIdeal).prod : Ideal (𝓞 ℚ)) : 𝓞 ℚ) := by
    intro vs
    induction vs with
    | nil =>
      simp only [primePairProduct_nil, List.map_nil, List.prod_nil, OneMemClass.coe_one,
        Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one]
    | cons v vs ih =>
      have hs : ratGround.sigma (primeIdeal v) = 1 := rfl
      rw [primePairProduct_cons, hs, mapAlgEquiv_one_apply, ih]
      simp only [ratGenerators, List.map_cons, List.prod_cons, Submonoid.coe_mul, primeIdeal,
        map_mul, Nat.cast_mul]
  have h := hlist (primeFactorsList I)
  rw [primeFactorsList_prod] at h
  exact h

private theorem rat_idealLog_coeff (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (idealLog ratGenerators) = (n : ℚ)⁻¹ := by
  have hne : Ideal.span {(n : 𝓞 ℚ)} ≠ ⊥ := by
    intro hbot
    have h0 := congrArg Ideal.absNorm hbot
    rw [rat_absNorm_span_natCast, Ideal.absNorm_bot] at h0
    exact hn.ne' h0
  let I₀ : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩
  rw [idealLog, coeff_idealSum_eq_of_unique ratGenerators (fun _ ↦ True) n I₀
    (rat_absNorm_span_natCast n) trivial
    (fun I hI _ ↦ Subtype.ext (by rw [rat_ideal_eq_span_absNorm I.val, hI]))]
  rw [rat_idealPrincipalizer_eq, rat_absNorm_span_natCast, RingOfIntegers.coe_eq_algebraMap,
    map_natCast]

private theorem rat_idealLog_eq_neg_log :
    idealLog ratGenerators = -((PowerSeries.log ℚ).subst (-PowerSeries.X : PowerSeries ℚ)) := by
  have hres : (PowerSeries.log ℚ).subst (-PowerSeries.X : PowerSeries ℚ) =
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ) := by
    rw [PowerSeries.rescale_eq_subst, neg_one_smul]
  rw [hres]
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff,
      map_neg, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
    simp only [↓reduceIte, mul_zero, neg_zero]
  | succ k =>
    rw [rat_idealLog_coeff (k + 1) (Nat.succ_pos k), map_neg, PowerSeries.coeff_rescale,
      PowerSeries.coeff_log]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply]
    rw [pow_succ (-1 : ℚ) (k + 1), mul_div_assoc', ← mul_assoc,
      ← mul_pow (-1 : ℚ) (-1 : ℚ) (k + 1)]
    norm_num
    ring

private theorem rat_groupSeries_eq :
    groupSeries ratGenerators =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  set L : PowerSeries ℚ := idealLog ratGenerators
  have hL0 : L.constantCoeff = 0 := idealLog_constantCoeff ratGenerators
  have hL_eq : L = -((PowerSeries.log ℚ).subst (-PowerSeries.X : PowerSeries ℚ)) :=
    rat_idealLog_eq_neg_log
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp only [map_neg, PowerSeries.constantCoeff_X,
      neg_zero])
  have hsubst_neg {τ : Type} {a : MvPowerSeries τ ℚ} (ha : PowerSeries.HasSubst a)
      (f : PowerSeries ℚ) : (-f).subst a = -(f.subst a) := by
    rw [← PowerSeries.coe_substAlgHom ha, map_neg]
  have hsubst_one {τ : Type} {a : MvPowerSeries τ ℚ} (ha : PowerSeries.HasSubst a) :
      (1 : PowerSeries ℚ).subst a = 1 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_one]
  set E : PowerSeries ℚ := 1 - (PowerSeries.exp ℚ).subst (-PowerSeries.X : PowerSeries ℚ)
  have hE0 : E.constantCoeff = 0 := by
    rw [map_sub, map_one, PowerSeries.constantCoeff_subst_exp (by simp), sub_self]
  have hE : PowerSeries.HasSubst E := PowerSeries.HasSubst.of_constantCoeff_zero' hE0
  have hLE : L.subst E = PowerSeries.X := by
    rw [hL_eq, hsubst_neg hE, PowerSeries.subst_comp_subst_apply hnegX hE,
      hsubst_neg hE, PowerSeries.subst_X hE]
    have hnegE : -E = (PowerSeries.exp ℚ - 1).subst (-PowerSeries.X : PowerSeries ℚ) := by
      rw [PowerSeries.subst_sub hnegX, hsubst_one hnegX]
      simp only [E, neg_sub]
    rw [hnegE, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hnegX,
      PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hnegX, neg_neg]
  have hinv : L.substInvOfIsUnit ((idealLog_linear ratGenerators) ▸ isUnit_one) = E :=
    (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X L hL0
      ((idealLog_linear ratGenerators) ▸ isUnit_one) hE hLE).symm
  have hexp_negL : (PowerSeries.exp ℚ).subst (-L) = 1 - PowerSeries.X := by
    have hnegL_eq : -L = (PowerSeries.log ℚ).subst (-PowerSeries.X : PowerSeries ℚ) := by
      rw [hL_eq, neg_neg]
    rw [hnegL_eq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hnegX,
      PowerSeries.subst_exp_log, PowerSeries.subst_add hnegX, hsubst_one hnegX,
      PowerSeries.subst_X hnegX, sub_eq_add_neg]
  have hnegL : PowerSeries.HasSubst (-L) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp only [map_neg, hL0, neg_zero])
  have hX (i : Fin 2) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X i)
  have hL_X0_zero (i : Fin 2) :
      MvPowerSeries.constantCoeff (L.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) L hL0
  have hexp_neg_LX (i : Fin 2) :
      (PowerSeries.exp ℚ).subst (-(L.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ))) =
        1 - MvPowerSeries.X i := by
    rw [← hsubst_neg (hX i), ← PowerSeries.subst_comp_subst_apply hnegL (hX i), hexp_negL,
      PowerSeries.subst_sub (hX i), hsubst_one (hX i), PowerSeries.subst_X (hX i)]
  set A : MvPowerSeries (Fin 2) ℚ := L.subst (MvPowerSeries.X 0)
  set B : MvPowerSeries (Fin 2) ℚ := L.subst (MvPowerSeries.X 1)
  have hnegA : PowerSeries.HasSubst (-A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_neg, hL_X0_zero 0, neg_zero])
  have hnegB : PowerSeries.HasSubst (-B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_neg, hL_X0_zero 1, neg_zero])
  have hAB : PowerSeries.HasSubst (A + B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_add, hL_X0_zero 0, hL_X0_zero 1, add_zero])
  rw [groupSeries]
  change (L.substInvOfIsUnit ((idealLog_linear ratGenerators) ▸ isUnit_one)).subst (A + B) = _
  rw [hinv, PowerSeries.subst_sub hAB, hsubst_one hAB,
    PowerSeries.subst_comp_subst_apply hnegX hAB, hsubst_neg hAB, PowerSeries.subst_X hAB,
    neg_add, PowerSeries.subst_exp_add hnegA hnegB, hexp_neg_LX 0, hexp_neg_LX 1]
  ring

end RationalExampleHelpers

/-- Paper: Complete Example III.1.2.2.5, p. 236. Over the rationals positive prime generators give the
series with coefficients 1/n and the binary law X + Y − XY. -/
theorem rationalExample :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g),
      (∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) ∧
      (∀ v, normParameter g v ⟨c.pi v, c.generates v⟩ = c.pi v) ∧
      (∀ I, idealPrincipalizer c I = (Ideal.absNorm I.val : 𝓞 ℚ)) ∧
      Nonempty (formalDisk ℚ).carrier ∧
      (∀ n : ℕ, 0 < n → PowerSeries.coeff n (idealLog c) = (n : ℚ)⁻¹) ∧
      groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  refine ⟨ratGround, ratGenerators, fun _ ↦ rfl, ?_, rat_idealPrincipalizer_eq, ?_,
    rat_idealLog_coeff, rat_groupSeries_eq⟩
  · intro v
    have hs : ratGround.sigma (primeIdeal v) = 1 := rfl
    simp only [normParameter, hs, orderOf_one, Finset.range_one, Finset.prod_singleton, pow_zero,
      mapAlgEquiv_one_apply]
  · let I := Ideal.span {PowerSeries.X (R := 𝓞 ℚ)}
    let : TopologicalSpace (PowerSeries (𝓞 ℚ)) := I.adicTopology
    let : IsTopologicalRing (PowerSeries (𝓞 ℚ)) := I.nonarchimedean.toIsTopologicalRing
    have : TauCeti.IsAdicRing (PowerSeries (𝓞 ℚ)) := formalDisk_isAdic ℚ
    exact (TauCeti.FormalScheme.Spf.carrier_nonempty (A := PowerSeries (𝓞 ℚ)) (I := I) rfl).to_subtype

end Masullo.ADIII
