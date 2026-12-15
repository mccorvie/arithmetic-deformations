module

public import Masullo.PartIII.Chapter2.RayCharacter.NormCharacter
import Masullo.PartIII.Chapter2.IdealAction.PrimitiveOrbits_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §6.1, p. 21. The primitive signed division orbits 𝒯 = ∐_γ 𝒯_γ of
Definition 6.1 (6.1.1), the C_{I,S}-torsor structure of each component (Lemma 6.2),
the permutation Ψ_𝔞 attached to an integral ideal prime to I (Definition 6.3, (6.1.2)),
and its well-definedness and bijectivity on unit orbits (Lemma 6.4)
(TeX lines 1937–2028). Theorem 6.5 and Lemmas 6.6–6.10 are in Sec6b; §6.3 is in Sec6.

The chosen embeddings ι_v (v ∣ I) and real lifts τ̃ (τ ∈ S) of Definition 6.1 are the
data `DivisionPlaces H I S` of Sec3c: ι_v is H → H_w → an algebraic closure of H_w for the
chosen place w above v. A representative ((P_v)_v, s) of (6.1.1), together with its label
γ, is a `PrimitiveDivisionTuple` of Sec3c. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain PowerSeries
open scoped nonZeroDivisors

section LevelPrimes

variable {F : Type*} [Field F] [NumberField F] {I : (Ideal (𝓞 F))⁰}

/-- Paper: Complete Lemma III.2.4.1.7 and Lemma III.2.4.3.3, pp. 264, 267. A finite prime 𝔭_v with v ∤ I is coprime
to I, so its permutation Ψ_{𝔭_v} is defined. -/
theorem primeIdeal_isCoprime_of_not_dvd (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) :
    IsCoprime (primeIdeal v).val I.val := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  apply hv
  rw [Ideal.dvd_iff_le]
  have hle : v.asIdeal ≤ v.asIdeal ⊔ I.val := le_sup_left
  exact (v.isMaximal.eq_of_le hne hle).symm ▸ le_sup_right

variable (I) in
/-- Paper: Complete Lemma III.2.4.1.7 and Lemma III.2.4.3.3, pp. 264, 267. The prime 𝔭_v, for v ∤ I, as an element
of the group 𝓘(I) of fractional ideals prime to I. -/
@[expose] def primeToLevel (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) :
    idealsPrimeToLevel I :=
  ⟨FractionalIdeal.mk0 F (primeIdeal v),
    Subgroup.subset_closure ⟨primeIdeal v, primeIdeal_isCoprime_of_not_dvd v hv, rfl⟩⟩

/-- Paper: Complete Lemma III.2.4.1.7, p. 264. The underlying fractional ideal of `primeToLevel` is 𝔭_v. -/
theorem primeToLevel_val (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) :
    (primeToLevel I v hv).val = FractionalIdeal.mk0 F (primeIdeal v) :=
  rfl

end LevelPrimes

section SeriesHelpers

open PowerSeries

private theorem map_subst_series {R S : Type*} [CommRing R] [CommRing S]
    (a : R →+* S) (f h : PowerSeries R) (hh : h.constantCoeff = 0) :
    PowerSeries.map a (f.subst h) = (f.map a).subst (h.map a) :=
  PowerSeries.map_subst (.of_constantCoeff_zero' hh) _

private theorem point_comp_subst {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (P : PowerSeries A →ₐ[A] L) {f : PowerSeries A} (hf : f.constantCoeff = 0)
    (x : PowerSeries A) :
    (P.comp (substAlgHom (.of_constantCoeff_zero' hf))) x = P (x.subst f) := by
  rw [AlgHom.comp_apply, coe_substAlgHom]

private theorem subst_point_eq_zero_iff {A L : Type*} [CommRing A] [Field L] [Algebra A L]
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

/-- Substituting `f` and then its compositional inverse is the identity. -/
private theorem subst_subst_inv_left {B : Type*} [CommRing B] {f : PowerSeries B}
    (hf : f.constantCoeff = 0) (hu : IsUnit (coeff 1 f)) (x : PowerSeries B) :
    PowerSeries.subst f (PowerSeries.subst (f.substInvOfIsUnit hu) x) = x := by
  rw [subst_comp_subst_apply (.substInvOfIsUnit _ _) (.of_constantCoeff_zero' hf),
    subst_substInvOfIsUnit_left _ hf hu, PowerSeries.X_subst]

/-- Substituting the compositional inverse of `f` and then `f` is the identity. -/
private theorem subst_subst_inv_right {B : Type*} [CommRing B] {f : PowerSeries B}
    (hf : f.constantCoeff = 0) (hu : IsUnit (coeff 1 f)) (x : PowerSeries B) :
    PowerSeries.subst (f.substInvOfIsUnit hu) (PowerSeries.subst f x) = x := by
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' hf) (.substInvOfIsUnit _ _),
    subst_substInvOfIsUnit_right _ hf hu, PowerSeries.X_subst]

private theorem exists_point_of_residue_pow {R L : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field L] [IsAlgClosed L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L))
    {t : PowerSeries R} {d : ℕ} (hd : 0 < d)
    (ht : t.map (IsLocalRing.residue R) = X ^ d) :
    ∃ P : PowerSeries R →ₐ[R] L, P t = 0 := by
  have htn : t.map (IsLocalRing.residue R) ≠ 0 := by
    rw [ht]
    exact pow_ne_zero _ X_ne_zero
  obtain ⟨p, u, hu⟩ := exists_isWeierstrassFactorization htn
  have hp : 0 < p.natDegree := by
    rw [hu.natDegree_eq_toNat_order_map, ht, order_X_pow, ENat.toNat_natCast]
    exact hd
  have hdegree : (p.map (algebraMap R L)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hinj, Polynomial.degree_eq_natDegree
      hu.isDistinguishedAt.monic.ne_zero]
    exact_mod_cast hp.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map (algebraMap R L)) hdegree
  have ha : Polynomial.aeval x p = 0 := by
    simpa only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hx
  let ep := Ideal.Quotient.liftₐ (Ideal.span {p}) (Polynomial.aeval x) (by
    intro a hmem
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hmem
    rw [map_mul, ha, zero_mul])
  let P := (ep.comp hu.algEquivQuotient.symm.toAlgHom).comp
    (Ideal.Quotient.mkₐ R (Ideal.span {t}))
  have hPt : P t = 0 := by
    have hm : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
    simp only [P, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hm, map_zero]
  exact ⟨P, hPt⟩

private theorem exists_point_of_subst {R L : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field L] [IsAlgClosed L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L))
    {f h : PowerSeries R} (hf : f.constantCoeff = 0) (hh : h.constantCoeff = 0)
    (hlin : coeff 1 f ≠ 0) {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (hfr : f.map (IsLocalRing.residue R) = X ^ q)
    (hhr : h.map (IsLocalRing.residue R) = X ^ d) :
    ∃ P : PowerSeries R →ₐ[R] L, P (f.subst h) = 0 ∧ P h ≠ 0 := by
  obtain ⟨g, hfg⟩ := X_dvd_iff.mpr hf
  have hg0 : g.constantCoeff ≠ 0 := by
    rwa [hfg, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at hlin
  have hgr : g.map (IsLocalRing.residue R) = X ^ (q - 1) := by
    apply mul_left_cancel₀ X_ne_zero
    rw [hfg, map_mul, map_X] at hfr
    rw [hfr, ← pow_succ', Nat.sub_add_cancel hq.le]
  have hs : HasSubst h := .of_constantCoeff_zero' hh
  let t : PowerSeries R := g.subst h
  have htr : t.map (IsLocalRing.residue R) = X ^ (d * (q - 1)) := by
    rw [show t = g.subst h by rfl, map_subst_series _ _ _ hh, hgr, hhr,
      subst_pow (.X_pow hd.ne') X, subst_X (.X_pow hd.ne'), pow_mul]
  obtain ⟨P, hPt⟩ := exists_point_of_residue_pow hinj
    (Nat.mul_pos hd (Nat.sub_pos_of_lt hq)) htr
  refine ⟨P, ?_, ?_⟩
  · rw [hfg, subst_mul hs, subst_X hs, map_mul, hPt, mul_zero]
  · intro hPh
    have hshift := congrArg (fun f : PowerSeries R ↦ f.subst h)
      (eq_X_mul_shift_add_const g)
    have he : P t = algebraMap R L g.constantCoeff := by
      rw [show t = _ from hshift]
      rw [subst_add hs, subst_mul hs, subst_X hs, subst_C, map_add, map_mul, hPh,
        zero_mul, zero_add]
      exact P.commutes _
    exact hg0 (hinj (by rw [map_zero, ← he, hPt]))

private theorem points_ext_of_weierstrass {R L : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [CommRing L] [Algebra R L]
    {f : PowerSeries R} (hf : f.map (IsLocalRing.residue R) ≠ 0)
    {P Q : PowerSeries R →ₐ[R] L} (hP : P f = 0) (hQ : Q f = 0)
    (he : P X = Q X) : P = Q := by
  obtain ⟨p, u, hu⟩ := exists_isWeierstrassFactorization hf
  let lift (T : PowerSeries R →ₐ[R] L) (hT : T f = 0) :=
    Ideal.Quotient.liftₐ (Ideal.span {f}) T (fun x hx ↦ by
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, hT, zero_mul])
  let poly := hu.algEquivQuotient.toAlgHom.comp (Ideal.Quotient.mkₐ R (Ideal.span {p}))
  have hpoly (a : Polynomial R) :
      poly a = Ideal.Quotient.mk (Ideal.span {f}) (a : PowerSeries R) := by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom,
      PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply]
    rfl
  have hlift (T : PowerSeries R →ₐ[R] L) (hT : T f = 0) (z : PowerSeries R) :
      lift T hT (Ideal.Quotient.mk (Ideal.span {f}) z) = T z := rfl
  have hl : (lift P hP).comp poly = (lift Q hQ).comp poly := by
    apply Polynomial.algHom_ext
    simpa only [AlgHom.comp_apply, hpoly, Polynomial.coe_X, hlift] using he
  have hsurj : Function.Surjective poly :=
    hu.algEquivQuotient.surjective.comp Ideal.Quotient.mk_surjective
  ext z
  obtain ⟨a, ha⟩ := hsurj (Ideal.Quotient.mk (Ideal.span {f}) z)
  have hh := DFunLike.congr_fun hl a
  simpa only [AlgHom.comp_apply, ha, hlift]
    using hh

end SeriesHelpers

section ModelHelpers

open PowerSeries

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

local notation "R" => w.adicCompletionIntegers H

private theorem idealHom_unit_series : (M.idealHom 1).toPowerSeries = X := by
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

private theorem twistedPrime_reduction (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F)) :
    let a := (algebraMap (𝓞 H) R).comp (RingOfIntegers.mapAlgEquiv γ).toRingHom
    PowerSeries.map (IsLocalRing.residue R)
      ((M.idealHom (primeIdeal v)).toPowerSeries.map a) = X ^ v.asIdeal.absNorm := by
  let e := RingOfIntegers.mapAlgEquiv γ
  let q := Ideal.comap e.toRingHom w.asIdeal
  have hq : q ≠ ⊥ := by
    intro h
    apply w.ne_bot
    rw [← Ideal.map_comap_eq_self_of_equiv e.toRingEquiv w.asIdeal]
    exact (congrArg (Ideal.map e.toRingHom) h).trans Ideal.map_bot
  let w' : HeightOneSpectrum (𝓞 H) := ⟨q, Ideal.comap_isPrime _ _, hq⟩
  have hcomm : e.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext e.commutes
  have hw' : w'.asIdeal.LiesOver v.asIdeal := by
    rw [Ideal.liesOver_iff] at hw ⊢
    exact hw.trans (by
      change Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal =
        Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) q
      rw [show q = _ from rfl, Ideal.comap_comap, hcomm])
  let b := (IsLocalRing.residue R).comp ((algebraMap (𝓞 H) R).comp e.toRingHom)
  have hb (x : 𝓞 H) (hx : x ∈ q) : b x = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (IsLocalRing.mem_maximalIdeal _).mpr
    intro hunit
    exact (w.isUnit_algebraMap_adicCompletionIntegers_iff _).mp hunit hx
  let b' := Ideal.Quotient.lift q b hb
  have he : b'.comp (Ideal.Quotient.mk w'.asIdeal) = b := rfl
  dsimp only
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, show
    (IsLocalRing.residue R).comp ((algebraMap (𝓞 H) R).comp
      (RingOfIntegers.mapAlgEquiv γ).toRingHom) = b from rfl,
    ← he, PowerSeries.map_comp, RingHom.comp_apply, M.primeHom_reduction v w' hw', map_pow,
    PowerSeries.map_X]

private theorem twistedPrimePoint (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    (k : ℕ) :
    let a := (algebraMap (𝓞 H) R).comp (RingOfIntegers.mapAlgEquiv γ).toRingHom
    let equation := fun n : ℕ ↦ (M.idealHom (primeIdeal v ^ n)).toPowerSeries.map a
    ∃ P : PowerSeries R →ₐ[R] AlgebraicClosure (w.adicCompletion H),
      P (equation (k + 1)) = 0 ∧ P (equation k) ≠ 0 := by
  let a (δ : Gal(H/F)) := (algebraMap (𝓞 H) R).comp (RingOfIntegers.mapAlgEquiv δ).toRingHom
  let eqn (δ : Gal(H/F)) (n : ℕ) := (M.idealHom (primeIdeal v ^ n)).toPowerSeries.map (a δ)
  let q := v.asIdeal.absNorm
  have hq : 1 < q := lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
    (fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  have h0 (δ : Gal(H/F)) (n : ℕ) : (eqn δ n).constantCoeff = 0 := by
    rw [show eqn δ n = _ from rfl, PowerSeries.constantCoeff_map,
      (M.idealHom _).zero_constantCoeff, map_zero]
  have hstep (δ : Gal(H/F)) (n : ℕ) :
      eqn δ (n + 1) = (eqn (δ * g.sigma (primeIdeal v ^ n)) 1).subst (eqn δ n) := by
    dsimp only [eqn]
    rw [pow_succ, M.idealHom_mul, map_subst_series _ _ _ (M.idealHom _).zero_constantCoeff,
      ← RingHom.comp_apply, ← PowerSeries.map_comp, pow_one]
    have hcomp : (a δ).comp (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v ^ n))).toRingHom =
        a (δ * g.sigma (primeIdeal v ^ n)) := RingHom.ext fun x ↦ rfl
    rw [hcomp]
  have hprime (δ : Gal(H/F)) : PowerSeries.map (IsLocalRing.residue R) (eqn δ 1) = X ^ q := by
    dsimp only [eqn]
    rw [pow_one]
    exact twistedPrime_reduction M v w hw δ
  have hmap (δ : Gal(H/F)) (n : ℕ) :
      PowerSeries.map (IsLocalRing.residue R) (eqn δ n) = X ^ (q ^ n) := by
    induction n with
    | zero =>
      dsimp only [eqn]
      rw [pow_zero, idealHom_unit_series, PowerSeries.map_X, PowerSeries.map_X, pow_zero, pow_one]
    | succ n ih =>
      rw [hstep, map_subst_series _ _ _ (h0 δ n), hprime, ih,
        subst_pow (.X_pow (pow_ne_zero _ hq.ne_zero)) X,
        subst_X (.X_pow (pow_ne_zero _ hq.ne_zero)), ← pow_mul, pow_succ]
  let δ := γ * g.sigma (primeIdeal v ^ k)
  have hlin : coeff 1 (eqn δ 1) ≠ 0 := by
    change coeff 1 ((M.idealHom (primeIdeal v ^ 1)).toPowerSeries.map (a δ)) ≠ 0
    rw [pow_one, PowerSeries.coeff_map, M.primeHom_linear]
    have hπ : c.pi v ≠ 0 := by
      intro he
      exact (primeGenerator_uniformizer c hw).ne_zero (by rw [he, map_zero])
    have hinj : Function.Injective (a δ) := (FaithfulSMul.algebraMap_injective (𝓞 H) R).comp
      (RingOfIntegers.mapAlgEquiv δ).injective
    exact fun he ↦ hπ (hinj (he.trans (map_zero (a δ)).symm))
  obtain ⟨P, hP, hP'⟩ := exists_point_of_subst (L := AlgebraicClosure (w.adicCompletion H))
    (by
      rw [IsScalarTower.algebraMap_eq R (w.adicCompletion H)]
      exact (algebraMap (w.adicCompletion H) _).injective.comp
        (FaithfulSMul.algebraMap_injective _ _)) (h0 δ 1) (h0 γ k) hlin hq
    (pow_pos (Nat.zero_lt_of_lt hq) _) (hprime δ) (hmap γ k)
  exact ⟨P, (congrArg P (hstep γ k)).trans hP, hP'⟩

private theorem idealHom_linear_all (a : (Ideal (𝓞 F))⁰) :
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

end ModelHelpers

section Orbits

universe uF uH
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

local notation "Support" => {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val}
local notation "Signs" => S → SignTypeˣ

section LocalSeries

variable (w : HeightOneSpectrum (𝓞 H))

/-- Paper: Complete Definition III.2.4.1.1, p. 262. The coefficients of the conjugate G^γ evaluated at the
chosen place w: apply γ ∈ Γ to 𝒪_H, then pass to the completed integers of H_w. This is
"evaluating coefficients via ι_v". -/
@[expose] def conjugateCoeffMap (γ : Gal(H/F)) : 𝓞 H →+* w.adicCompletionIntegers H :=
  (algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp (RingOfIntegers.mapAlgEquiv γ).toRingHom

/-- Paper: Complete Definition III.2.4.1.1, p. 262. The scalar series [x]^γ of the conjugate formal module
G^γ, for x ∈ A, with coefficients evaluated at w. -/
@[expose] def conjugateScalarSeries (γ : Gal(H/F)) (x : 𝓞 F) :
    PowerSeries (w.adicCompletionIntegers H) :=
  (M.action.act x).toPowerSeries.map (conjugateCoeffMap w γ)

/-- Paper: Complete Definition III.2.4.1.3, (III.2.4.1.2), p. 263. The conjugate isogeny Φ_𝔞^γ : G^γ → G^{γσ_𝔞}
of Theorem 1.9, with coefficients evaluated at w. -/
@[expose] def conjugateIdealSeries (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) :
    PowerSeries (w.adicCompletionIntegers H) :=
  (M.idealHom a).toPowerSeries.map (conjugateCoeffMap w γ)

/-- Paper: Complete Definition III.2.4.1.1, p. 262. The scalar series [x]^γ has no constant term, so it can
be substituted. -/
theorem conjugateScalarSeries_constantCoeff (γ : Gal(H/F)) (x : 𝓞 F) :
    (conjugateScalarSeries M w γ x).constantCoeff = 0 := by
  rw [conjugateScalarSeries, constantCoeff_map, (M.action.act x).zero_constantCoeff, map_zero]

/-- Paper: Complete Definition III.2.4.1.3, p. 263. The isogeny Φ_𝔞^γ has no constant term, so it can be
substituted. -/
theorem conjugateIdealSeries_constantCoeff (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) :
    (conjugateIdealSeries M w γ a).constantCoeff = 0 := by
  rw [conjugateIdealSeries, constantCoeff_map, (M.idealHom a).zero_constantCoeff, map_zero]

end LocalSeries

section ConjugateHelpers

open PowerSeries TauCeti

variable {w : HeightOneSpectrum (𝓞 H)}

private theorem conjugateCoeffMap_comp (γ δ : Gal(H/F)) :
    (conjugateCoeffMap w γ).comp (RingOfIntegers.mapAlgEquiv δ).toRingHom =
      conjugateCoeffMap w (γ * δ) :=
  RingHom.ext fun _ ↦ rfl

private theorem conjugateIdealSeries_mul (γ : Gal(H/F)) (a b : (Ideal (𝓞 F))⁰) :
    conjugateIdealSeries M w γ (a * b) =
      PowerSeries.subst (conjugateIdealSeries M w γ a)
        (conjugateIdealSeries M w (γ * g.sigma a) b) := by
  dsimp only [conjugateIdealSeries]
  rw [M.idealHom_mul, map_subst_series _ _ _ (M.idealHom a).zero_constantCoeff,
    ← RingHom.comp_apply, ← PowerSeries.map_comp, conjugateCoeffMap_comp]

private theorem conjugateScalarSeries_one (γ : Gal(H/F)) :
    conjugateScalarSeries M w γ 1 = X := by
  rw [conjugateScalarSeries, M.action.act_one, FormalGroupHom.id_toPowerSeries,
    PowerSeries.map_X]

private theorem conjugateScalarSeries_mul (γ : Gal(H/F)) (x y : 𝓞 F) :
    conjugateScalarSeries M w γ (x * y) =
      PowerSeries.subst (conjugateScalarSeries M w γ y) (conjugateScalarSeries M w γ x) := by
  rw [conjugateScalarSeries, M.action.act_mul_toPowerSeries,
    map_subst_series _ _ _ (M.action.act _).zero_constantCoeff]
  rfl

private theorem conjugate_scalar_ideal_comm (γ : Gal(H/F)) (x : 𝓞 F) (a : (Ideal (𝓞 F))⁰) :
    PowerSeries.subst (conjugateIdealSeries M w γ a)
        (conjugateScalarSeries M w (γ * g.sigma a) x) =
      PowerSeries.subst (conjugateScalarSeries M w γ x) (conjugateIdealSeries M w γ a) := by
  have h := (M.idealHom a).comp_act_toPowerSeries x
  rw [FormalModule.map_act, FormalGroupHom.map_toPowerSeries] at h
  have hm := congrArg (PowerSeries.map (conjugateCoeffMap w γ)) h
  rw [map_subst_series _ _ _ (M.action.act _).zero_constantCoeff,
    map_subst_series _ _ _ (M.idealHom a).zero_constantCoeff,
    ← RingHom.comp_apply, ← PowerSeries.map_comp] at hm
  exact hm.symm

private theorem conjugateScalarSeries_linear_unit {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F)) {x : 𝓞 F} (hx : x ∉ v.asIdeal) :
    IsUnit (coeff 1 (conjugateScalarSeries M w γ x)) := by
  rw [conjugateScalarSeries, coeff_map, FormalModule.coeff_one_act, conjugateCoeffMap,
    RingHom.comp_apply, w.isUnit_algebraMap_adicCompletionIntegers_iff]
  intro hmem
  apply hx
  have hover : v.asIdeal = Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal :=
    (Ideal.liesOver_iff w.asIdeal v.asIdeal).mp hw
  rw [hover, Ideal.mem_comap]
  have hc : (RingOfIntegers.mapAlgEquiv γ).toRingHom (algebraMap (𝓞 F) (𝓞 H) x) =
      algebraMap (𝓞 F) (𝓞 H) x := (RingOfIntegers.mapAlgEquiv γ).commutes x
  rwa [hc] at hmem

private theorem conjugateIdealSeries_linear_unit {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (hI : v.asIdeal ∣ I.val)
    (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    IsUnit (coeff 1 (conjugateIdealSeries M w γ a)) := by
  rw [conjugateIdealSeries, coeff_map, idealHom_linear_all, conjugateCoeffMap, RingHom.comp_apply,
    w.isUnit_algebraMap_adicCompletionIntegers_iff]
  intro hz
  have hm : (RingOfIntegers.mapAlgEquiv γ).toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) =
      algebraMap (𝓞 F) (𝓞 H) := RingHom.ext (RingOfIntegers.mapAlgEquiv γ).commutes
  have hle : a.val.map (algebraMap (𝓞 F) (𝓞 H)) ≤ w.asIdeal := by
    have h := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    rwa [← Set.image_singleton, ← Ideal.map_span, idealPrincipalizer_generates, Ideal.map_map,
      hm] at h
  have hle' : a.val ≤ v.asIdeal := by
    have hover : v.asIdeal = Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal :=
      (Ideal.liesOver_iff w.asIdeal v.asIdeal).mp hw
    rw [Ideal.map_le_iff_le_comap, ← hover] at hle
    exact hle
  have hsup := Ideal.isCoprime_iff_sup_eq.mp ha
  exact v.isPrime.ne_top (top_le_iff.mp (hsup ▸ sup_le hle' (Ideal.dvd_iff_le.mp hI)))

/-- At an untwisted place, the scalar [y] for y ∈ 𝔭_v^n is divisible by Φ_{𝔭_v^n}: both
generate the kernel ideal of Lemma 3.2 up to the scalar [ϖ^n]. -/
private theorem untwisted_division_dvd_scalar {v : HeightOneSpectrum (𝓞 F)}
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
private theorem exists_twistedCompletion (γ : Gal(H/F)) :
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
private theorem conjugate_division_dvd_scalar {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F)) (n : ℕ+) {y : 𝓞 F}
    (hy : y ∈ v.asIdeal ^ (n : ℕ)) :
    conjugateIdealSeries M w γ (primeIdeal v ^ (n : ℕ)) ∣ conjugateScalarSeries M w γ y := by
  obtain ⟨w', θ, hover, hθ⟩ := exists_twistedCompletion (w := w) γ
  have h := map_dvd (PowerSeries.map θ) (untwisted_division_dvd_scalar M (hover v hw) n hy)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, hθ] at h
  exact h


private theorem conjugateIdealSeries_pow_residue {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F)) (n : ℕ) :
    (conjugateIdealSeries M w γ (primeIdeal v ^ n)).map
        (IsLocalRing.residue (w.adicCompletionIntegers H)) =
      X ^ (v.asIdeal.absNorm ^ n) := by
  induction n generalizing γ with
  | zero =>
    rw [pow_zero (primeIdeal v), conjugateIdealSeries, idealHom_unit_series, PowerSeries.map_X,
      PowerSeries.map_X, pow_zero, pow_one]
  | succ n ih =>
    have hq : v.asIdeal.absNorm ≠ 0 :=
      (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)).ne'
    have hn := pow_ne_zero n hq
    have hprime : (conjugateIdealSeries M w (γ * g.sigma (primeIdeal v ^ n)) (primeIdeal v)).map
        (IsLocalRing.residue (w.adicCompletionIntegers H)) = X ^ v.asIdeal.absNorm :=
      twistedPrime_reduction M v w hw _
    rw [pow_succ (primeIdeal v), conjugateIdealSeries_mul,
      map_subst_series _ _ _ (conjugateIdealSeries_constantCoeff M _ _ _),
      ih, hprime, subst_pow (.X_pow hn) X, subst_X (.X_pow hn), ← pow_mul, pow_succ]

private theorem notMem_of_isUnit_mk {v : HeightOneSpectrum (𝓞 F)} {J : Ideal (𝓞 F)}
    (hv : v.asIdeal ∣ J) {x : 𝓞 F} (hx : IsUnit (Ideal.Quotient.mk J x)) : x ∉ v.asIdeal := by
  intro hmem
  have := v.isPrime
  have hu := hx.map (Ideal.Quotient.factor (Ideal.le_of_dvd hv))
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem] at hu
  exact zero_ne_one (isUnit_zero_iff.mp hu)

/-- Transport of zeros along the scalar [x] for x a unit at v. -/
private theorem scalar_point_eq_zero_iff {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F)) {x : 𝓞 F} (hx : x ∉ v.asIdeal)
    (b : (Ideal (𝓞 F))⁰)
    (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H)) :
    P (PowerSeries.subst (conjugateScalarSeries M w γ x) (conjugateIdealSeries M w γ b)) = 0 ↔
      P (conjugateIdealSeries M w γ b) = 0 := by
  rw [← conjugate_scalar_ideal_comm]
  exact subst_point_eq_zero_iff P (conjugateScalarSeries_constantCoeff M w _ _)
    (conjugateIdealSeries_constantCoeff M w _ _) (conjugateScalarSeries_linear_unit M hw _ hx)

/-- Transport of zeros along the isogeny Φ_𝔞 for 𝔞 prime to I. -/
private theorem ideal_point_eq_zero_iff {v : HeightOneSpectrum (𝓞 F)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (hI : v.asIdeal ∣ I.val)
    (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) (γ : Gal(H/F)) (b : (Ideal (𝓞 F))⁰)
    (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H)) :
    P (PowerSeries.subst (conjugateIdealSeries M w γ a)
        (conjugateIdealSeries M w (γ * g.sigma a) b)) = 0 ↔
      P (conjugateIdealSeries M w γ b) = 0 := by
  rw [← conjugateIdealSeries_mul, mul_comm a b, conjugateIdealSeries_mul]
  exact subst_point_eq_zero_iff P (conjugateIdealSeries_constantCoeff M w _ _)
    (conjugateIdealSeries_constantCoeff M w _ _)
    (conjugateIdealSeries_linear_unit M hw hI _ _ ha)

end ConjugateHelpers

section PointHelpers

open PowerSeries TauCeti

variable {w : HeightOneSpectrum (𝓞 H)} {v : HeightOneSpectrum (𝓞 F)}

/-- Two scalar translates of a point agree exactly when the translate by the difference
vanishes. -/
private theorem point_scalar_eq_iff (γ : Gal(H/F))
    (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H)) (x x' : 𝓞 F) :
    P (conjugateScalarSeries M w γ x) = P (conjugateScalarSeries M w γ x') ↔
      P (conjugateScalarSeries M w γ (x - x')) = 0 := by
  obtain ⟨u, hu, hd⟩ := M.action.exists_act_sub_act_eq_mul x x'
  have hd' : conjugateScalarSeries M w γ x - conjugateScalarSeries M w γ x' =
      conjugateScalarSeries M w γ (x - x') * u.map (conjugateCoeffMap w γ) := by
    rw [conjugateScalarSeries, conjugateScalarSeries, conjugateScalarSeries, ← map_sub, hd,
      map_mul]
  have hP : IsUnit (P (u.map (conjugateCoeffMap w γ))) := (hu.map _).map P
  rw [← sub_eq_zero, ← map_sub, hd', map_mul, mul_eq_zero, or_iff_left hP.ne_zero]

/-- On a point killed by Φ_{𝔭^n}, the translate by [x] depends only on x modulo 𝔭^n. -/
private theorem point_scalar_eq_of_sub_mem (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    (n : ℕ+) (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H))
    (hP : P (conjugateIdealSeries M w γ (primeIdeal v ^ (n : ℕ))) = 0) {x x' : 𝓞 F}
    (hxx : x - x' ∈ v.asIdeal ^ (n : ℕ)) :
    P (conjugateScalarSeries M w γ x) = P (conjugateScalarSeries M w γ x') := by
  rw [point_scalar_eq_iff]
  obtain ⟨h, hh⟩ := conjugate_division_dvd_scalar M hw γ n hxx
  rw [hh, map_mul, hP, zero_mul]

/-- At an untwisted place, for z ∉ 𝔭_v^{m+1} the scalar [z] divides Φ_{𝔭_v^m}: in the
completed base, z divides ϖ^m. -/
private theorem untwisted_scalar_dvd_division (hw : w.asIdeal.LiesOver v.asIdeal) (m : ℕ)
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
  · rw [pow_zero, pow_zero, ρ.act_one, FormalGroupHom.id_toPowerSeries, idealHom_unit_series,
      PowerSeries.map_X]
  · have h2 : M.divisionSeries s (m + 1).toPNat' ∈ M.divisionIdeal s (m + 1).toPNat' :=
      Ideal.subset_span rfl
    rw [hspan π hπ, Ideal.mem_span_singleton] at h2
    exact h2

/-- At the twisted place, for z ∉ 𝔭_v^{m+1} the scalar [z]^γ divides Φ_{𝔭_v^m}^γ. -/
private theorem conjugate_scalar_dvd_division (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    (m : ℕ) {z : 𝓞 F} (hz : z ∉ v.asIdeal ^ (m + 1)) :
    conjugateScalarSeries M w γ z ∣ conjugateIdealSeries M w γ (primeIdeal v ^ m) := by
  obtain ⟨w', θ, hover, hθ⟩ := exists_twistedCompletion (w := w) γ
  have h := map_dvd (PowerSeries.map θ) (untwisted_scalar_dvd_division M (hover v hw) m hz)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, hθ] at h
  exact h

/-- On a primitive 𝔭^n-division point, [z] vanishes only for z ∈ 𝔭^n. -/
private theorem mem_of_point_scalar_eq_zero (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    {n : ℕ} (hn : 0 < n)
    (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H))
    (hP : P (conjugateIdealSeries M w γ (primeIdeal v ^ (n - 1))) ≠ 0) {z : 𝓞 F}
    (hz : P (conjugateScalarSeries M w γ z) = 0) : z ∈ v.asIdeal ^ n := by
  by_contra h
  rw [← Nat.sub_add_cancel hn] at h
  obtain ⟨k, hk⟩ := conjugate_scalar_dvd_division M hw γ (n - 1) h
  exact hP (by rw [hk, map_mul, hz, zero_mul])

/-- At most (N v)^n points are killed by Φ_{𝔭^n}: each is determined by its value at X, a
root of the Weierstrass polynomial of degree (N v)^n. -/
private theorem finite_points_killed (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F)) (n : ℕ) :
    Finite {Q : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
        AlgebraicClosure (w.adicCompletion H) //
        Q (conjugateIdealSeries M w γ (primeIdeal v ^ n)) = 0} ∧
      Nat.card {Q : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
        AlgebraicClosure (w.adicCompletion H) //
        Q (conjugateIdealSeries M w γ (primeIdeal v ^ n)) = 0} ≤ v.asIdeal.absNorm ^ n := by
  classical
  have hf : (conjugateIdealSeries M w γ (primeIdeal v ^ n)).map
      (IsLocalRing.residue (w.adicCompletionIntegers H)) ≠ 0 := by
    rw [conjugateIdealSeries_pow_residue M hw]
    exact pow_ne_zero _ X_ne_zero
  obtain ⟨p, u, hu⟩ := exists_isWeierstrassFactorization hf
  let roots := (p.map (algebraMap (w.adicCompletionIntegers H)
    (AlgebraicClosure (w.adicCompletion H)))).roots.toFinset
  have hroot (Q : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H))
      (hQ0 : Q (conjugateIdealSeries M w γ (primeIdeal v ^ n)) = 0) : Q X ∈ roots := by
    have hQ : Q (p : PowerSeries (w.adicCompletionIntegers H)) = 0 := by
      rw [hu.eq_mul, map_mul] at hQ0
      exact (mul_eq_zero.mp hQ0).resolve_right (hu.isUnit.map Q).ne_zero
    have hpoly : Q (p : PowerSeries (w.adicCompletionIntegers H)) =
        Polynomial.aeval (Q X) p := by
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
      exact congrArg Q (Polynomial.eval₂_C_X_eq_coe (φ := p)).symm
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.map_monic_ne_zero hu.isDistinguishedAt.monic), Polynomial.IsRoot,
      Polynomial.eval_map, ← Polynomial.aeval_def, ← hpoly, hQ]
  let f (Q : {Q : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H) //
      Q (conjugateIdealSeries M w γ (primeIdeal v ^ n)) = 0}) : roots := ⟨Q.1 X, hroot Q.1 Q.2⟩
  have finj : Function.Injective f := fun Q Q' h ↦
    Subtype.ext (points_ext_of_weierstrass hf Q.2 Q'.2 (congrArg Subtype.val h))
  refine ⟨Finite.of_injective f finj, (Nat.card_le_card_of_injective f finj).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  calc roots.card ≤ (p.map (algebraMap (w.adicCompletionIntegers H)
        (AlgebraicClosure (w.adicCompletion H)))).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p.map (algebraMap (w.adicCompletionIntegers H)
        (AlgebraicClosure (w.adicCompletion H)))).natDegree := Polynomial.card_roots' _
    _ ≤ p.natDegree := Polynomial.natDegree_map_le
    _ = v.asIdeal.absNorm ^ n := by
      rw [hu.natDegree_eq_toNat_order_map, conjugateIdealSeries_pow_residue M hw, order_X_pow,
        ENat.toNat_natCast]

/-- Any two primitive 𝔭^n-division points differ by a scalar [x] with x a unit at v:
x ↦ [x]P is injective on A/𝔭^n, which has (N v)^n elements, at least as many as there
are points killed by Φ_{𝔭^n}. -/
private theorem exists_scalar_of_primitive (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    {n : ℕ} (hn : 0 < n)
    (P P' : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H))
    (hP : P (conjugateIdealSeries M w γ (primeIdeal v ^ n)) = 0)
    (hP1 : P (conjugateIdealSeries M w γ (primeIdeal v ^ (n - 1))) ≠ 0)
    (hP' : P' (conjugateIdealSeries M w γ (primeIdeal v ^ n)) = 0)
    (hP'1 : P' (conjugateIdealSeries M w γ (primeIdeal v ^ (n - 1))) ≠ 0) :
    ∃ x : 𝓞 F, x ∉ v.asIdeal ∧
      ∀ y, P' y = P (PowerSeries.subst (conjugateScalarSeries M w γ x) y) := by
  classical
  let f := conjugateIdealSeries M w γ (primeIdeal v ^ n)
  let lift (r : 𝓞 F ⧸ v.asIdeal ^ n) : 𝓞 F := (Ideal.Quotient.mk_surjective r).choose
  have hlift (r : 𝓞 F ⧸ v.asIdeal ^ n) : Ideal.Quotient.mk _ (lift r) = r :=
    (Ideal.Quotient.mk_surjective r).choose_spec
  have hkill (x : 𝓞 F) : (P.comp (substAlgHom (.of_constantCoeff_zero'
      (conjugateScalarSeries_constantCoeff M w γ x)))) f = 0 := by
    rw [point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ x),
      ← conjugate_scalar_ideal_comm]
    obtain ⟨h, hh⟩ := PowerSeries.dvd_subst_of_constantCoeff_eq_zero
      (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M w γ (primeIdeal v ^ n)))
      (conjugateScalarSeries_constantCoeff M w (γ * g.sigma (primeIdeal v ^ n)) x)
    rw [hh, map_mul, hP, zero_mul]
  let φ (r : 𝓞 F ⧸ v.asIdeal ^ n) :
      {Q : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
        AlgebraicClosure (w.adicCompletion H) // Q f = 0} :=
    ⟨_, hkill (lift r)⟩
  have hφX (r : 𝓞 F ⧸ v.asIdeal ^ n) :
      (φ r).1 X = P (conjugateScalarSeries M w γ (lift r)) := by
    change (P.comp _) X = _
    rw [point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ _),
      subst_X (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M w γ _))]
  have hinj : Function.Injective φ := by
    intro r r' h
    have hX := congrArg (fun Q ↦ Q.1 X) h
    simp only [hφX] at hX
    rw [point_scalar_eq_iff] at hX
    rw [← hlift r, ← hlift r']
    exact Ideal.Quotient.eq.mpr (mem_of_point_scalar_eq_zero M hw γ hn P hP1 hX)
  obtain ⟨hfin, hcard⟩ := finite_points_killed M hw γ n
  have hcardQ : Nat.card (𝓞 F ⧸ v.asIdeal ^ n) = v.asIdeal.absNorm ^ n := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]
  obtain ⟨r, hr⟩ := (hinj.bijective_of_nat_card_le (hcard.trans hcardQ.ge)).2 ⟨P', hP'⟩
  have hpt (y : PowerSeries (w.adicCompletionIntegers H)) :
      P' y = P (PowerSeries.subst (conjugateScalarSeries M w γ (lift r)) y) := by
    rw [← point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ (lift r))]
    exact (DFunLike.congr_fun (congrArg Subtype.val hr) y).symm
  refine ⟨lift r, fun hxv ↦ hP'1 ?_, hpt⟩
  rw [hpt, ← conjugate_scalar_ideal_comm]
  have hxv' : lift r ∈ v.asIdeal ^ ((1 : ℕ+) : ℕ) := by
    rw [PNat.one_coe, pow_one]
    exact hxv
  obtain ⟨h, hh⟩ := conjugate_division_dvd_scalar M hw
    (γ * g.sigma (primeIdeal v ^ (n - 1))) 1 hxv'
  rw [hh, PowerSeries.subst_mul (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _)),
    map_mul, PNat.one_coe, pow_one, ← conjugateIdealSeries_mul, ← pow_succ,
    Nat.sub_add_cancel hn, hP, zero_mul]

/-- On a point killed by Φ_{𝔭^n}, precomposition with [x] depends only on x modulo 𝔭^n. -/
private theorem point_subst_scalar_eq (hw : w.asIdeal.LiesOver v.asIdeal) (γ : Gal(H/F))
    (n : ℕ+) (P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
      AlgebraicClosure (w.adicCompletion H))
    (hP : P (conjugateIdealSeries M w γ (primeIdeal v ^ (n : ℕ))) = 0) {x x' : 𝓞 F}
    (hxx : x - x' ∈ v.asIdeal ^ (n : ℕ)) (y : PowerSeries (w.adicCompletionIntegers H)) :
    P (PowerSeries.subst (conjugateScalarSeries M w γ x) y) =
      P (PowerSeries.subst (conjugateScalarSeries M w γ x') y) := by
  have hkill (z : 𝓞 F) : (P.comp (substAlgHom (.of_constantCoeff_zero'
      (conjugateScalarSeries_constantCoeff M w γ z))))
        (conjugateIdealSeries M w γ (primeIdeal v ^ (n : ℕ))) = 0 := by
    rw [point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ z),
      ← conjugate_scalar_ideal_comm]
    obtain ⟨h, hh⟩ := PowerSeries.dvd_subst_of_constantCoeff_eq_zero
      (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M w γ _))
      (conjugateScalarSeries_constantCoeff M w (γ * g.sigma (primeIdeal v ^ (n : ℕ))) z)
    rw [hh, map_mul, hP, zero_mul]
  have he := points_ext_of_weierstrass (by
      rw [conjugateIdealSeries_pow_residue M hw]
      exact pow_ne_zero _ X_ne_zero) (hkill x) (hkill x') (by
    rw [point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ x),
      point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ x'),
      subst_X (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M w γ x)),
      subst_X (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M w γ x'))]
    exact point_scalar_eq_of_sub_mem M hw γ n P hP hxx)
  have h := DFunLike.congr_fun he y
  rwa [point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ x),
    point_comp_subst _ (conjugateScalarSeries_constantCoeff M w γ x')] at h

end PointHelpers

variable (places : DivisionPlaces H I S)

/-- Paper: Complete Definition III.2.4.1.1 and Lemma III.2.4.1.2, p. 262. For x ∈ A invertible modulo I, the map
P_v ↦ [x]^γ P_v sends generators of the 𝔭_v^{m_v}-division module of G^γ to generators. -/
theorem scalarTransport_exactOrder (x : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x))
    (P : PrimitiveDivisionTuple M places) (v : Support) :
    let n := multiplicity v.val.asIdeal I.val
    let equation := fun k : ℕ ↦
      conjugateIdealSeries M (places.above v) P.component (primeIdeal v.val ^ k)
    let Q := (P.point v).comp (substAlgHom (.of_constantCoeff_zero'
      (conjugateScalarSeries_constantCoeff M (places.above v) P.component x)))
    Q (equation n) = 0 ∧ Q (equation (n - 1)) ≠ 0 := by
  have hxv := notMem_of_isUnit_mk v.property hx
  have key (k : ℕ) := scalar_point_eq_zero_iff M (places.liesOver v) P.component hxv
    (primeIdeal v.val ^ k) (P.point v)
  dsimp only
  simp only [AlgHom.comp_apply, PowerSeries.coe_substAlgHom]
  exact ⟨(key _).mpr (P.exactOrder v).1, (key _).not.mpr (P.exactOrder v).2⟩

/-- Paper: Complete Definition III.2.4.1.1 and Lemma III.2.4.1.2, p. 262. From ((P_v)_v, s') with label γ, the
representative (([x]^γ P_v)_v, s · s') with the same label, for x ∈ A invertible modulo I
and a sign vector s. For x = e ∈ A^× and s = sgn_S(e) this is the action of the unit e in
(6.1.1); for general (x̄, s) it represents translation by the class of (x̄, s) in C_{I,S}. -/
@[expose] def PrimitiveDivisionTuple.scalarTransport (x : 𝓞 F)
    (hx : IsUnit (Ideal.Quotient.mk I.val x)) (s : Signs) (P : PrimitiveDivisionTuple M places) :
    PrimitiveDivisionTuple M places where
  component := P.component
  signs := s * P.signs
  point v := (P.point v).comp (substAlgHom (.of_constantCoeff_zero'
    (conjugateScalarSeries_constantCoeff M (places.above v) P.component x)))
  exactOrder v := scalarTransport_exactOrder M places x hx P v

variable (c) in
/-- Paper: Complete Definition III.2.4.1.3, p. 263. The real number τ̃(γ π_𝔞) is nonzero, because the
principalizer π_𝔞 of Definition 1.4 is nonzero. -/
theorem sign_realLift_principalizer_ne_zero (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) (τ : S) :
    SignType.sign (places.realLift τ (γ (idealPrincipalizer c a))) ≠ 0 :=
  sign_ne_zero.mpr fun h ↦ idealPrincipalizer_ne_zero c a
    (RingOfIntegers.coe_injective (K := H) (γ.injective
      (((places.realLift τ).injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)))

variable (c) in
/-- Paper: Complete Definition III.2.4.1.3, (III.2.4.1.2), p. 263. The sign vector (sgn τ̃(γ π_𝔞))_{τ ∈ S}, where
π_𝔞 is the principalizer of 𝔞 (the linear coefficient of Φ_𝔞). -/
@[expose] def idealSignVector (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) : Signs :=
  fun τ ↦ Units.mk0 (SignType.sign (places.realLift τ (γ (idealPrincipalizer c a))))
    (sign_realLift_principalizer_ne_zero c places γ a τ)

/-- Paper: Complete Definition III.2.4.1.3, p. 263. The underlying sign of `idealSignVector` at τ is
sgn τ̃(γ π_𝔞). -/
theorem idealSignVector_apply (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) (τ : S) :
    (idealSignVector c places γ a τ : SignType) =
      SignType.sign (places.realLift τ (γ (idealPrincipalizer c a))) :=
  rfl

/-- Paper: Complete Definition III.2.4.1.3 and Lemma III.2.4.1.4, p. 263. For 𝔞 prime to I, Φ_𝔞^γ sends generators
of the 𝔭_v^{m_v}-division module of G^γ to generators of that of G^{γσ_𝔞}. -/
theorem idealTransport_exactOrder (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (P : PrimitiveDivisionTuple M places) (v : Support) :
    let n := multiplicity v.val.asIdeal I.val
    let equation := fun k : ℕ ↦
      conjugateIdealSeries M (places.above v) (P.component * g.sigma a) (primeIdeal v.val ^ k)
    let Q := (P.point v).comp (substAlgHom (.of_constantCoeff_zero'
      (conjugateIdealSeries_constantCoeff M (places.above v) P.component a)))
    Q (equation n) = 0 ∧ Q (equation (n - 1)) ≠ 0 := by
  have key (k : ℕ) := ideal_point_eq_zero_iff M (places.liesOver v) v.property a ha
    P.component (primeIdeal v.val ^ k) (P.point v)
  dsimp only
  simp only [AlgHom.comp_apply, PowerSeries.coe_substAlgHom]
  exact ⟨(key _).mpr (P.exactOrder v).1, (key _).not.mpr (P.exactOrder v).2⟩

/-- Paper: Complete Definition III.2.4.1.3, (III.2.4.1.2), p. 263. On representatives, Ψ_𝔞 sends
((P_v)_{v∣I}, s) with label γ to ((Φ_𝔞^γ(P_v))_{v∣I}, s · (sgn τ̃(γπ_𝔞))_{τ∈S}) with label
γσ_𝔞, the coefficients of Φ_𝔞^γ being evaluated via ι_v. -/
@[expose] def PrimitiveDivisionTuple.idealTransport (a : (Ideal (𝓞 F))⁰)
    (ha : IsCoprime a.val I.val) (P : PrimitiveDivisionTuple M places) :
    PrimitiveDivisionTuple M places where
  component := P.component * g.sigma a
  signs := P.signs * idealSignVector c places P.component a
  point v := (P.point v).comp (substAlgHom (.of_constantCoeff_zero'
    (conjugateIdealSeries_constantCoeff M (places.above v) P.component a)))
  exactOrder v := idealTransport_exactOrder M places a ha P v

/-- Paper: Complete Definition III.2.4.1.1, (III.2.4.1.1), p. 262. Two representatives lie in the same A^×-orbit
when a single global unit e sends the first to the second by
((P_v)_v, s) ↦ (([e]^γ P_v)_v, sgn_S(e) s). -/
@[expose] def PrimitiveDivisionTuple.UnitRelated (P Q : PrimitiveDivisionTuple M places) : Prop :=
  ∃ e : (𝓞 F)ˣ, P.scalarTransport M places e (e.isUnit.map (Ideal.Quotient.mk I.val))
    (modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e)) = Q

section TupleHelpers

open PowerSeries

private theorem tuple_ext {P Q : PrimitiveDivisionTuple M places}
    (hc : P.component = Q.component) (hs : P.signs = Q.signs)
    (hp : ∀ v x, P.point v x = Q.point v x) : P = Q := by
  have hpts : P.point = Q.point := funext fun v ↦ AlgHom.ext (hp v)
  cases P
  cases Q
  cases hc
  cases hs
  cases hpts
  rfl

private theorem scalarTransport_point (x : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x))
    (s : Signs) (P : PrimitiveDivisionTuple M places) (v : Support)
    (y : PowerSeries ((places.above v).adicCompletionIntegers H)) :
    (P.scalarTransport M places x hx s).point v y =
      P.point v (PowerSeries.subst (conjugateScalarSeries M (places.above v) P.component x) y) :=
  point_comp_subst _ (conjugateScalarSeries_constantCoeff M _ _ _) y

private theorem idealTransport_point (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (P : PrimitiveDivisionTuple M places) (v : Support)
    (y : PowerSeries ((places.above v).adicCompletionIntegers H)) :
    (P.idealTransport M places a ha).point v y =
      P.point v (PowerSeries.subst (conjugateIdealSeries M (places.above v) P.component a) y) :=
  point_comp_subst _ (conjugateIdealSeries_constantCoeff M _ _ _) y

/-- The action of a global unit on representatives. -/
private def unitTransport (e : (𝓞 F)ˣ) (P : PrimitiveDivisionTuple M places) :
    PrimitiveDivisionTuple M places :=
  P.scalarTransport M places e (e.isUnit.map (Ideal.Quotient.mk I.val))
    (modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e))

private theorem unitRelated_iff (P Q : PrimitiveDivisionTuple M places) :
    P.UnitRelated M places Q ↔ ∃ e, unitTransport M places e P = Q :=
  Iff.rfl

private theorem unitTransport_one (P : PrimitiveDivisionTuple M places) :
    unitTransport M places 1 P = P := by
  refine tuple_ext M places rfl ?_ ?_
  · change modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom 1) * P.signs = P.signs
    rw [map_one, map_one, one_mul]
  · intro v y
    rw [unitTransport, scalarTransport_point, Units.val_one, conjugateScalarSeries_one,
      PowerSeries.X_subst]

private theorem unitTransport_mul (e d : (𝓞 F)ˣ) (P : PrimitiveDivisionTuple M places) :
    unitTransport M places e (unitTransport M places d P) = unitTransport M places (e * d) P := by
  refine tuple_ext M places rfl ?_ ?_
  · change modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) *
        (modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom d) * P.signs) =
      modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom (e * d)) * P.signs
    rw [map_mul, map_mul, mul_assoc]
  · intro v y
    rw [unitTransport, unitTransport, unitTransport, scalarTransport_point, scalarTransport_point,
      scalarTransport_point, Units.val_mul, conjugateScalarSeries_mul,
      subst_comp_subst_apply (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))
        (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))]
    rfl

private theorem idealTransport_unitTransport (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (e : (𝓞 F)ˣ) (P : PrimitiveDivisionTuple M places) :
    (unitTransport M places e P).idealTransport M places a ha =
      unitTransport M places e (P.idealTransport M places a ha) := by
  refine tuple_ext M places rfl ?_ ?_
  · exact mul_assoc _ _ _
  · intro v y
    rw [unitTransport, unitTransport, idealTransport_point, scalarTransport_point,
      scalarTransport_point, idealTransport_point,
      subst_comp_subst_apply (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _))
        (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _)),
      subst_comp_subst_apply (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))
        (.of_constantCoeff_zero' (conjugateIdealSeries_constantCoeff M _ _ _))]
    exact congrArg (fun z ↦ P.point v (PowerSeries.subst z y))
      (conjugate_scalar_ideal_comm M P.component (e : 𝓞 F) a).symm

private theorem idealTransport_injective (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    Function.Injective (fun P : PrimitiveDivisionTuple M places ↦ P.idealTransport M places a ha) := by
  intro P Q h
  have hc : P.component = Q.component :=
    mul_right_cancel (congrArg PrimitiveDivisionTuple.component h)
  apply tuple_ext M places hc
  · have he := congrArg PrimitiveDivisionTuple.signs h
    change P.signs * idealSignVector c places P.component a =
      Q.signs * idealSignVector c places Q.component a at he
    rw [← hc] at he
    exact mul_right_cancel he
  · intro v y
    have hu := conjugateIdealSeries_linear_unit M (places.liesOver v) v.property P.component a ha
    have he := congrArg (fun T : PrimitiveDivisionTuple M places ↦
      T.point v (PowerSeries.subst
        ((conjugateIdealSeries M (places.above v) P.component a).substInvOfIsUnit hu) y)) h
    simp only [idealTransport_point] at he
    rw [← hc, subst_subst_inv_left (conjugateIdealSeries_constantCoeff M _ _ _) hu] at he
    exact he

private theorem idealTransport_surjective (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    Function.Surjective
      (fun P : PrimitiveDivisionTuple M places ↦ P.idealTransport M places a ha) := by
  intro Q
  let γ := Q.component * (g.sigma a)⁻¹
  have hc : γ * g.sigma a = Q.component := inv_mul_cancel_right _ _
  have hu (v : Support) :=
    conjugateIdealSeries_linear_unit M (places.liesOver v) v.property γ a ha
  let inv (v : Support) := (conjugateIdealSeries M (places.above v) γ a).substInvOfIsUnit (hu v)
  have hi (v : Support) : (inv v).constantCoeff = 0 := constantCoeff_substInvOfIsUnit _ _
  let point (v : Support) := (Q.point v).comp (substAlgHom (.of_constantCoeff_zero' (hi v)))
  have hp (v : Support) (y : PowerSeries ((places.above v).adicCompletionIntegers H)) :
      point v (PowerSeries.subst (conjugateIdealSeries M (places.above v) γ a) y) = Q.point v y := by
    rw [point_comp_subst _ (hi v), subst_subst_inv_right
      (conjugateIdealSeries_constantCoeff M _ _ _) (hu v)]
  have ho (v : Support) (b : (Ideal (𝓞 F))⁰) :
      point v (conjugateIdealSeries M (places.above v) γ b) = 0 ↔
        Q.point v (conjugateIdealSeries M (places.above v) Q.component b) = 0 := by
    rw [← hc, ← hp v]
    exact (ideal_point_eq_zero_iff M (places.liesOver v) v.property a ha γ b (point v)).symm
  let P : PrimitiveDivisionTuple M places :=
    ⟨γ, Q.signs * (idealSignVector c places γ a)⁻¹, point, fun v ↦
      ⟨(ho v _).mpr (Q.exactOrder v).1, (ho v _).not.mpr (Q.exactOrder v).2⟩⟩
  refine ⟨P, tuple_ext M places hc (inv_mul_cancel_right _ _) fun v y ↦ ?_⟩
  exact (idealTransport_point M places a ha P v y).trans (hp v y)

private theorem exists_tuple_component (γ : Gal(H/F)) :
    ∃ P : PrimitiveDivisionTuple M places, P.component = γ := by
  classical
  have hpoint (v : Support) :
      let w := places.above v
      let n := multiplicity v.val.asIdeal I.val
      let a := (algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp
        (RingOfIntegers.mapAlgEquiv γ).toRingHom
      let equation := fun k : ℕ ↦ (M.idealHom (primeIdeal v.val ^ k)).toPowerSeries.map a
      ∃ P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
          AlgebraicClosure (w.adicCompletion H),
        P (equation n) = 0 ∧ P (equation (n - 1)) ≠ 0 := by
    have hn : 0 < multiplicity v.val.asIdeal I.val :=
      multiplicity_pos_of_dvd v.property (Ideal.finiteMultiplicity v.val.isPrime.ne_top
        (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
    dsimp only
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hk, Nat.succ_sub_one]
    exact twistedPrimePoint M v.val (places.above v) (places.liesOver v) γ k
  exact ⟨⟨γ, 1, fun v ↦ (hpoint v).choose, fun v ↦ (hpoint v).choose_spec⟩, rfl⟩

private theorem scalarTransport_congr {x y : 𝓞 F} (hx : IsUnit (Ideal.Quotient.mk I.val x))
    (hy : IsUnit (Ideal.Quotient.mk I.val y)) {s t : Signs} (hxy : x = y) (hst : s = t)
    (P : PrimitiveDivisionTuple M places) :
    P.scalarTransport M places x hx s = P.scalarTransport M places y hy t := by
  subst hxy hst
  rfl

private theorem scalarTransport_comp (x y : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x))
    (hy : IsUnit (Ideal.Quotient.mk I.val y)) (hxy : IsUnit (Ideal.Quotient.mk I.val (x * y)))
    (s t : Signs) (P : PrimitiveDivisionTuple M places) :
    (P.scalarTransport M places y hy t).scalarTransport M places x hx s =
      P.scalarTransport M places (x * y) hxy (s * t) := by
  refine tuple_ext M places rfl (mul_assoc _ _ _).symm fun v z ↦ ?_
  rw [scalarTransport_point, scalarTransport_point, scalarTransport_point,
    conjugateScalarSeries_mul,
    subst_comp_subst_apply (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))
      (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _))]
  rfl

private theorem unitTransport_scalarTransport (e : (𝓞 F)ˣ) (x : 𝓞 F)
    (hx : IsUnit (Ideal.Quotient.mk I.val x)) (s : Signs) (P : PrimitiveDivisionTuple M places) :
    unitTransport M places e (P.scalarTransport M places x hx s) =
      (unitTransport M places e P).scalarTransport M places x hx s := by
  have hex : IsUnit (Ideal.Quotient.mk I.val ((e : 𝓞 F) * x)) := by
    rw [map_mul]
    exact (e.isUnit.map _).mul hx
  have hxe : IsUnit (Ideal.Quotient.mk I.val (x * (e : 𝓞 F))) := by
    rw [mul_comm]
    exact hex
  rw [unitTransport, unitTransport, scalarTransport_comp M places _ _ _ _ hex,
    scalarTransport_comp M places _ _ _ _ hxe]
  exact scalarTransport_congr M places _ _ (mul_comm _ _) (mul_comm _ _) P

/-- The translate of a primitive tuple by [x] depends only on x modulo I: the difference
[x] − [x'] is a unit multiple of [x − x'], which Φ_{𝔭_v^{m_v}} divides for x − x' ∈ I. -/
private theorem scalarTransport_eq_of_sub_mem {x x' : 𝓞 F}
    (hx : IsUnit (Ideal.Quotient.mk I.val x)) (hx' : IsUnit (Ideal.Quotient.mk I.val x'))
    (hxx : x - x' ∈ I.val) (s : Signs) (P : PrimitiveDivisionTuple M places) :
    P.scalarTransport M places x hx s = P.scalarTransport M places x' hx' s := by
  refine tuple_ext M places rfl rfl fun v ↦ ?_
  let n := multiplicity v.val.asIdeal I.val
  have hn : 0 < n :=
    multiplicity_pos_of_dvd v.property (Ideal.finiteMultiplicity v.val.isPrime.ne_top
      (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
  let m : ℕ+ := ⟨n, hn⟩
  have hy : x - x' ∈ v.val.asIdeal ^ (m : ℕ) :=
    Ideal.le_of_dvd (pow_multiplicity_dvd v.val.asIdeal I.val) hxx
  have hpts : (P.scalarTransport M places x hx s).point v =
      (P.scalarTransport M places x' hx' s).point v := by
    apply points_ext_of_weierstrass (f := conjugateIdealSeries M (places.above v) P.component
      (primeIdeal v.val ^ n))
    · rw [conjugateIdealSeries_pow_residue M (places.liesOver v)]
      exact pow_ne_zero _ X_ne_zero
    · exact ((P.scalarTransport M places x hx s).exactOrder v).1
    · exact ((P.scalarTransport M places x' hx' s).exactOrder v).1
    · rw [scalarTransport_point, scalarTransport_point,
        subst_X (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _)),
        subst_X (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _)),
        ← sub_eq_zero, ← map_sub]
      obtain ⟨u, -, hu⟩ := M.action.exists_act_sub_act_eq_mul x x'
      have hd : conjugateScalarSeries M (places.above v) P.component x -
          conjugateScalarSeries M (places.above v) P.component x' =
            conjugateScalarSeries M (places.above v) P.component (x - x') *
              u.map (conjugateCoeffMap (places.above v) P.component) := by
        rw [conjugateScalarSeries, conjugateScalarSeries, conjugateScalarSeries, ← map_sub, hu,
          map_mul]
      obtain ⟨h, hh⟩ := conjugate_division_dvd_scalar M (places.liesOver v) P.component m hy
      have h0 : P.point v (conjugateIdealSeries M (places.above v) P.component
          (primeIdeal v.val ^ (m : ℕ))) = 0 := (P.exactOrder v).1
      rw [hd, hh, map_mul, map_mul, h0, zero_mul, zero_mul]
  intro z
  rw [hpts]

end TupleHelpers

/-- Paper: Complete Definition III.2.4.1.1, (III.2.4.1.1), p. 262. The unit action is a group action, so lying in
the same unit orbit is an equivalence relation. -/
theorem unitRelated_equivalence :
    Equivalence (PrimitiveDivisionTuple.UnitRelated M places) := by
  refine ⟨fun P ↦ ⟨1, unitTransport_one M places P⟩, fun {P Q} ⟨e, he⟩ ↦ ⟨e⁻¹, ?_⟩,
    fun {P Q T} ⟨e, he⟩ ⟨d, hd⟩ ↦ ⟨d * e, ?_⟩⟩
  · change unitTransport M places e⁻¹ Q = P
    have he' : unitTransport M places e P = Q := he
    rw [← he', unitTransport_mul, inv_mul_cancel, unitTransport_one]
  · change unitTransport M places (d * e) P = T
    rw [← unitTransport_mul]
    exact (congrArg (unitTransport M places d) he).trans hd

/-- Paper: Complete Definition III.2.4.1.1, (III.2.4.1.1), p. 262. The unit-orbit relation on representatives. -/
@[expose] def primitiveUnitSetoid : Setoid (PrimitiveDivisionTuple M places) where
  r := PrimitiveDivisionTuple.UnitRelated M places
  iseqv := unitRelated_equivalence M places

/-- Paper: Complete Definition III.2.4.1.1, (III.2.4.1.1), p. 262. The set 𝒯 = ∐_{γ ∈ Γ} 𝒯_γ of primitive signed
division orbits, 𝒯_γ = (∏_{v∣I} D_{v,γ} × Σ_S)/A^×. -/
@[expose] def DivisionOrbit : Type _ := Quotient (primitiveUnitSetoid M places)

/-- Paper: Complete Definition III.2.4.1.1, p. 262. The orbit [((P_v)_v, s)] of a representative. -/
@[expose] def DivisionOrbit.mk : PrimitiveDivisionTuple M places → DivisionOrbit M places :=
  Quotient.mk _

/-- Paper: Complete Definition III.2.4.1.1, p. 262. Every orbit has a representative. -/
theorem DivisionOrbit.mk_surjective : Function.Surjective (DivisionOrbit.mk M places) :=
  Quotient.mk_surjective

/-- Paper: Complete Definition III.2.4.1.1, p. 262. Two representatives have the same orbit exactly when one
global unit carries the first to the second. -/
theorem DivisionOrbit.mk_eq_mk_iff (P Q : PrimitiveDivisionTuple M places) :
    DivisionOrbit.mk M places P = DivisionOrbit.mk M places Q ↔
      P.UnitRelated M places Q :=
  Quotient.eq

variable {M places} in
/-- Paper: Complete Definition III.2.4.1.1, p. 262. The label γ ∈ Γ of the component 𝒯_γ containing an
orbit; units do not change it. -/
@[expose] def DivisionOrbit.component : DivisionOrbit M places → Gal(H/F) :=
  Quotient.lift PrimitiveDivisionTuple.component <| by
    rintro _ _ ⟨_, rfl⟩
    rfl

/-- Paper: Complete Definition III.2.4.1.1, p. 262. The label of an orbit is that of any representative. -/
theorem DivisionOrbit.component_mk (P : PrimitiveDivisionTuple M places) :
    (DivisionOrbit.mk M places P).component = P.component :=
  rfl

/-- Paper: Complete Lemma III.2.4.1.2, p. 262. Every component 𝒯_γ is nonempty (a torsor is nonempty). -/
theorem DivisionOrbit.component_surjective :
    Function.Surjective fun T : DivisionOrbit M places ↦ T.component := by
  intro γ
  obtain ⟨P, hP⟩ := exists_tuple_component M places γ
  exact ⟨DivisionOrbit.mk M places P, hP⟩

section ResidueAction

/-- A chosen lift to A of a residue class modulo I. -/
private def residueLift (u : (𝓞 F ⧸ I.val)ˣ) : 𝓞 F :=
  (Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ I.val)).choose

private theorem residueLift_spec (u : (𝓞 F ⧸ I.val)ˣ) :
    Ideal.Quotient.mk I.val (residueLift u) = u :=
  (Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ I.val)).choose_spec

private theorem residueLift_isUnit (u : (𝓞 F ⧸ I.val)ˣ) :
    IsUnit (Ideal.Quotient.mk I.val (residueLift u)) :=
  (residueLift_spec u) ▸ u.isUnit

/-- Translation of orbits by a pair (x̄, s), through a chosen lift of x̄. -/
private def orbitTranslate (p : (𝓞 F ⧸ I.val)ˣ × Signs) :
    DivisionOrbit M places → DivisionOrbit M places :=
  Quotient.map (fun P ↦ P.scalarTransport M places (residueLift p.1) (residueLift_isUnit p.1) p.2)
    fun P Q h ↦ by
      obtain ⟨e, he⟩ := (unitRelated_iff M places P Q).mp h
      refine (unitRelated_iff M places _ _).mpr ⟨e, ?_⟩
      rw [unitTransport_scalarTransport, he]

private theorem orbitTranslate_mk (p : (𝓞 F ⧸ I.val)ˣ × Signs) (x : 𝓞 F)
    (hx : IsUnit (Ideal.Quotient.mk I.val x)) (hp : Ideal.Quotient.mk I.val x = p.1)
    (P : PrimitiveDivisionTuple M places) :
    orbitTranslate M places p (DivisionOrbit.mk M places P) =
      DivisionOrbit.mk M places (P.scalarTransport M places x hx p.2) := by
  refine congrArg (DivisionOrbit.mk M places) (scalarTransport_eq_of_sub_mem M places _ _ ?_ _ P)
  rw [← Ideal.Quotient.eq, residueLift_spec, hp]

private theorem orbitTranslate_mul (p q : (𝓞 F ⧸ I.val)ˣ × Signs) (T : DivisionOrbit M places) :
    orbitTranslate M places (p * q) T = orbitTranslate M places p (orbitTranslate M places q T) := by
  induction T using Quotient.inductionOn with
  | _ P =>
  have hxy : IsUnit (Ideal.Quotient.mk I.val (residueLift p.1 * residueLift q.1)) := by
    rw [map_mul]
    exact (residueLift_isUnit p.1).mul (residueLift_isUnit q.1)
  have hm : Ideal.Quotient.mk I.val (residueLift p.1 * residueLift q.1) = (p * q).1 := by
    rw [map_mul, residueLift_spec, residueLift_spec, Prod.fst_mul, Units.val_mul]
  have h1 := orbitTranslate_mk M places (p * q) _ hxy hm P
  have h2 := orbitTranslate_mk M places q _ (residueLift_isUnit q.1) (residueLift_spec q.1) P
  have h3 := orbitTranslate_mk M places p _ (residueLift_isUnit p.1) (residueLift_spec p.1)
    (P.scalarTransport M places (residueLift q.1) (residueLift_isUnit q.1) q.2)
  change orbitTranslate M places (p * q) (DivisionOrbit.mk M places P) =
    orbitTranslate M places p (orbitTranslate M places q (DivisionOrbit.mk M places P))
  rw [h1, h2, h3, scalarTransport_comp M places _ _ _ _ hxy]
  rfl

private theorem orbitTranslate_one (T : DivisionOrbit M places) :
    orbitTranslate M places 1 T = T := by
  induction T using Quotient.inductionOn with
  | _ P =>
  have h1 : IsUnit (Ideal.Quotient.mk I.val (1 : 𝓞 F)) := isUnit_one.map _
  have h := orbitTranslate_mk M places 1 1 h1 (by rw [map_one]; rfl) P
  change orbitTranslate M places 1 (DivisionOrbit.mk M places P) = DivisionOrbit.mk M places P
  rw [h]
  have hu := unitTransport_one M places P
  rw [unitTransport] at hu
  refine congrArg (DivisionOrbit.mk M places) ((scalarTransport_congr M places _ _ ?_ ?_ P).trans hu)
  · exact Units.val_one.symm
  · change (1 : Signs) = modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom 1)
    rw [map_one, map_one]

/-- The translation action of (A/I)^× × Σ_S on 𝒯. -/
private def orbitTranslateHom :
    (𝓞 F ⧸ I.val)ˣ × Signs →* Equiv.Perm (DivisionOrbit M places) where
  toFun p :=
    { toFun := orbitTranslate M places p
      invFun := orbitTranslate M places p⁻¹
      left_inv := fun T ↦ by
        rw [← orbitTranslate_mul, inv_mul_cancel, orbitTranslate_one]
      right_inv := fun T ↦ by
        rw [← orbitTranslate_mul, mul_inv_cancel, orbitTranslate_one] }
  map_one' := Equiv.ext fun T ↦ orbitTranslate_one M places T
  map_mul' p q := Equiv.ext fun T ↦ orbitTranslate_mul M places p q T

/-- Global units act trivially on 𝒯, so the translation descends to C_{I,S}. -/
private theorem range_le_ker_orbitTranslateHom :
    (signedUnitHom I S).range ≤ (orbitTranslateHom M places).ker := by
  rintro _ ⟨e, rfl⟩
  rw [MonoidHom.mem_ker]
  refine Equiv.ext fun T ↦ ?_
  induction T using Quotient.inductionOn with
  | _ P =>
  change orbitTranslate M places (signedUnitHom I S e) (DivisionOrbit.mk M places P) =
    DivisionOrbit.mk M places P
  rw [orbitTranslate_mk M places _ (e : 𝓞 F) (e.isUnit.map _) rfl P]
  exact (Quotient.sound (s := primitiveUnitSetoid M places)
    ((unitRelated_iff M places P _).mpr ⟨e, rfl⟩)).symm

end ResidueAction

/-- Paper: Complete Lemma III.2.4.1.2, p. 262. Translation by C_{I,S}: the class of (x̄, s) sends the orbit of
((P_v)_v, s') to that of (([x]^γ P_v)_v, s s'). This prescription is well defined on both
quotients and is a homomorphism to the permutations of 𝒯. -/
theorem residueOrbitAction_existsUnique :
    ∃! ρ : SignedResidueClass I S →* Equiv.Perm (DivisionOrbit M places),
      ∀ (x : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x)) (s : Signs)
        (P : PrimitiveDivisionTuple M places),
        ρ (QuotientGroup.mk (hx.unit, s)) (DivisionOrbit.mk M places P) =
          DivisionOrbit.mk M places (P.scalarTransport M places x hx s) := by
  let ρ : SignedResidueClass I S →* Equiv.Perm (DivisionOrbit M places) :=
    QuotientGroup.lift (signedUnitHom I S).range (orbitTranslateHom M places)
      (range_le_ker_orbitTranslateHom M places)
  have hρ : ∀ (x : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x)) (s : Signs)
      (P : PrimitiveDivisionTuple M places),
      ρ (QuotientGroup.mk (hx.unit, s)) (DivisionOrbit.mk M places P) =
        DivisionOrbit.mk M places (P.scalarTransport M places x hx s) := fun x hx s P ↦
    orbitTranslate_mk M places (hx.unit, s) x hx hx.unit_spec.symm P
  refine ⟨ρ, hρ, fun ρ' hρ' ↦ ?_⟩
  refine MonoidHom.ext fun κ ↦ ?_
  obtain ⟨⟨u, s⟩, rfl⟩ := QuotientGroup.mk_surjective (s := (signedUnitHom I S).range) κ
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ I.val)
  have hxu : IsUnit (Ideal.Quotient.mk I.val x) := hx ▸ u.isUnit
  have hu : hxu.unit = u := Units.ext hx
  refine Equiv.ext fun T ↦ ?_
  induction T using Quotient.inductionOn with
  | _ P =>
  rw [← hu]
  exact (hρ' x hxu s P).trans (hρ x hxu s P).symm

/-- Paper: Complete Lemma III.2.4.1.2, p. 262. The action of C_{I,S} on 𝒯 by translation in each component. -/
@[expose] def residueOrbitAction : SignedResidueClass I S →* Equiv.Perm (DivisionOrbit M places) :=
  Classical.choose (residueOrbitAction_existsUnique M places).exists

/-- Paper: Complete Lemma III.2.4.1.2, p. 262. The class of (x̄, s) acts on representatives by
((P_v)_v, s') ↦ (([x]^γ P_v)_v, s s'). -/
theorem residueOrbitAction_mk (x : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x)) (s : Signs)
    (P : PrimitiveDivisionTuple M places) :
    residueOrbitAction M places (QuotientGroup.mk (hx.unit, s)) (DivisionOrbit.mk M places P) =
      DivisionOrbit.mk M places (P.scalarTransport M places x hx s) :=
  Classical.choose_spec (residueOrbitAction_existsUnique M places).exists x hx s P

/-- Paper: Complete Lemma III.2.4.1.2, p. 262. The translation by C_{I,S} preserves each component 𝒯_γ. -/
theorem residueOrbitAction_component (κ : SignedResidueClass I S) (T : DivisionOrbit M places) :
    (residueOrbitAction M places κ T).component = T.component := by
  obtain ⟨⟨u, s⟩, rfl⟩ := QuotientGroup.mk_surjective (s := (signedUnitHom I S).range) κ
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ I.val)
  have hxu : IsUnit (Ideal.Quotient.mk I.val x) := hx ▸ u.isUnit
  have hu : hxu.unit = u := Units.ext hx
  induction T using Quotient.inductionOn with
  | _ P =>
  rw [← hu]
  have h := congrArg DivisionOrbit.component (residueOrbitAction_mk M places x hxu s P)
  exact h

section TorsorHelpers

private theorem multiplicity_pos (v : Support) : 0 < multiplicity v.val.asIdeal I.val :=
  multiplicity_pos_of_dvd v.property (Ideal.finiteMultiplicity v.val.isPrime.ne_top
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property))

/-- An element outside every prime dividing I is a unit modulo I. -/
private theorem isUnit_mk_of_forall_notMem {x : 𝓞 F}
    (hx : ∀ v : Support, x ∉ v.val.asIdeal) : IsUnit (Ideal.Quotient.mk I.val x) := by
  by_cases htop : Ideal.span {x} ⊔ I.val = ⊤
  · have h1 : (1 : 𝓞 F) ∈ Ideal.span {x} ⊔ I.val := htop ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hax : Ideal.Quotient.mk I.val (a * x) = 1 := by
      rw [← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, ← hyz, sub_add_cancel_left]
      exact I.val.neg_mem hz
    exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val a) (by rw [← map_mul, mul_comm, hax])
  · exfalso
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
    have hI : I.val ≤ m := le_sup_right.trans hle
    have hne : m ≠ ⊥ := fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
      (le_bot_iff.mp (h ▸ hI))
    let u : HeightOneSpectrum (𝓞 F) := ⟨m, hm.isPrime, hne⟩
    exact hx ⟨u, Ideal.dvd_iff_le.mpr hI⟩
      (le_sup_left.trans hle (Ideal.mem_span_singleton_self x))

/-- An element lying in 𝔭_v^{m_v} for every v ∣ I lies in I. -/
private theorem mem_of_forall_mem_pow {z : 𝓞 F}
    (hz : ∀ v : Support, z ∈ v.val.asIdeal ^ multiplicity v.val.asIdeal I.val) : z ∈ I.val := by
  rw [← Ideal.iInf_maxPowDividing_eq
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property), Submodule.mem_iInf]
  intro v
  rw [HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity]
  by_cases hv : v.asIdeal ∣ I.val
  · exact hz ⟨v, hv⟩
  · rw [multiplicity_eq_zero_of_not_dvd hv, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

/-- Two primitive tuples with the same label differ by the translation of some (x̄, s). -/
private theorem exists_scalarTransport_eq (P P' : PrimitiveDivisionTuple M places)
    (hc : P.component = P'.component) :
    ∃ (x : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x)) (s : Signs),
      P.scalarTransport M places x hx s = P' := by
  classical
  have hloc (v : Support) : ∃ x : 𝓞 F, x ∉ v.val.asIdeal ∧ ∀ y, P'.point v y =
      P.point v (PowerSeries.subst
        (conjugateScalarSeries M (places.above v) P.component x) y) := by
    have h' := P'.exactOrder v
    rw [← hc] at h'
    exact exists_scalar_of_primitive M (places.liesOver v) P.component (multiplicity_pos v)
      (P.point v) (P'.point v) (P.exactOrder v).1 (P.exactOrder v).2 h'.1 h'.2
  choose xv hxv hpt using hloc
  have hI : I.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  let fin := (Ideal.finite_factors hI).toFinset
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := fin)
    (fun u : HeightOneSpectrum (𝓞 F) ↦ u.asIdeal)
    (fun u ↦ multiplicity u.asIdeal I.val)
    (fun u _ ↦ Ideal.prime_of_isPrime u.ne_bot u.isPrime)
    (fun u _ u' _ huu h ↦ huu (HeightOneSpectrum.ext h))
    (fun u ↦ xv ⟨u.1, (Set.Finite.mem_toFinset _).mp u.2⟩)
  have hxv' (v : Support) : x - xv v ∈ v.val.asIdeal ^ multiplicity v.val.asIdeal I.val :=
    hx v.val ((Set.Finite.mem_toFinset _).mpr v.property)
  have hxu : IsUnit (Ideal.Quotient.mk I.val x) := by
    refine isUnit_mk_of_forall_notMem fun v hmem ↦ hxv v ?_
    have h := Ideal.pow_le_self (multiplicity_pos v).ne' (hxv' v)
    simpa only [sub_sub_cancel] using v.val.asIdeal.sub_mem hmem h
  refine ⟨x, hxu, P'.signs * P.signs⁻¹,
    tuple_ext M places hc (inv_mul_cancel_right _ _) fun v y ↦ ?_⟩
  rw [scalarTransport_point, hpt]
  exact point_subst_scalar_eq M (places.liesOver v) P.component ⟨_, multiplicity_pos v⟩
    (P.point v) (P.exactOrder v).1 (hxv' v) y

/-- The stabilizer of a primitive tuple: if the translate by (x̄, s) is unit related to P,
then (x̄, s) comes from a global unit. -/
private theorem mem_range_of_unitRelated (P : PrimitiveDivisionTuple M places) (x : 𝓞 F)
    (hx : IsUnit (Ideal.Quotient.mk I.val x)) (s : Signs)
    (h : (P.scalarTransport M places x hx s).UnitRelated M places P) :
    (hx.unit, s) ∈ (signedUnitHom I S).range := by
  obtain ⟨e, he⟩ := (unitRelated_iff M places _ _).mp h
  have hex : IsUnit (Ideal.Quotient.mk I.val ((e : 𝓞 F) * x)) := by
    rw [map_mul]
    exact (e.isUnit.map _).mul hx
  rw [unitTransport, scalarTransport_comp M places _ _ _ _ hex] at he
  have hs0 : (modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) * s) * P.signs =
      P.signs := congrArg PrimitiveDivisionTuple.signs he
  have hs : modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) * s = 1 :=
    mul_eq_right.mp hs0
  have hmem : (e : 𝓞 F) * x - 1 ∈ I.val := by
    refine mem_of_forall_mem_pow fun v ↦ ?_
    have hX := DFunLike.congr_fun (congrArg (fun T : PrimitiveDivisionTuple M places ↦
      T.point v) he) PowerSeries.X
    simp only [scalarTransport_point] at hX
    rw [PowerSeries.subst_X (.of_constantCoeff_zero' (conjugateScalarSeries_constantCoeff M _ _ _)),
      ← conjugateScalarSeries_one M P.component, point_scalar_eq_iff] at hX
    exact mem_of_point_scalar_eq_zero M (places.liesOver v) P.component (multiplicity_pos v)
      (P.point v) (P.exactOrder v).2 hX
  refine ⟨e⁻¹, Prod.ext (Units.ext ?_) ?_⟩
  · change Ideal.Quotient.mk I.val ((e⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = Ideal.Quotient.mk I.val x
    rw [Ideal.Quotient.eq]
    have hrw : ((e⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - x = -(((e⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((e : 𝓞 F) * x - 1)) := by
      rw [mul_sub, ← mul_assoc, Units.inv_mul, one_mul, mul_one, neg_sub]
    rw [hrw]
    exact I.val.neg_mem (I.val.mul_mem_left _ hmem)
  · change (modulusSigns S).comp (Units.map (algebraMap (𝓞 F) F).toMonoidHom) e⁻¹ = s
    rw [map_inv, MonoidHom.comp_apply]
    exact inv_eq_of_mul_eq_one_left (by rwa [mul_comm] at hs)

/-- Only the trivial class fixes an orbit. -/
private theorem eq_one_of_residueOrbitAction_eq (κ : SignedResidueClass I S)
    (T : DivisionOrbit M places) (h : residueOrbitAction M places κ T = T) : κ = 1 := by
  obtain ⟨⟨u, s⟩, rfl⟩ := QuotientGroup.mk_surjective (s := (signedUnitHom I S).range) κ
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ I.val)
  have hxu : IsUnit (Ideal.Quotient.mk I.val x) := hx ▸ u.isUnit
  have hu : hxu.unit = u := Units.ext hx
  induction T using Quotient.inductionOn with
  | _ P =>
  have h' : DivisionOrbit.mk M places (P.scalarTransport M places x hxu s) =
      DivisionOrbit.mk M places P := by
    rw [← residueOrbitAction_mk, hu]
    exact h
  have hr := mem_range_of_unitRelated M places P x hxu s
    ((DivisionOrbit.mk_eq_mk_iff M places _ _).mp h')
  rw [hu] at hr
  exact (QuotientGroup.eq_one_iff _).mpr hr

end TorsorHelpers

/-- Paper: Complete Lemma III.2.4.1.2, p. 262. Each component 𝒯_γ is a C_{I,S}-torsor: any two orbits with
the same label differ by a unique class. This includes I = (1) and S = ∅. -/
theorem residueOrbitAction_torsor (T T' : DivisionOrbit M places)
    (h : T.component = T'.component) :
    ∃! κ : SignedResidueClass I S, residueOrbitAction M places κ T = T' := by
  induction T using Quotient.inductionOn with
  | _ P =>
  induction T' using Quotient.inductionOn with
  | _ P' =>
  obtain ⟨x, hx, s, hP⟩ := exists_scalarTransport_eq M places P P' h
  let κ : SignedResidueClass I S := QuotientGroup.mk (hx.unit, s)
  have hκ : residueOrbitAction M places κ (DivisionOrbit.mk M places P) =
      DivisionOrbit.mk M places P' := by
    rw [residueOrbitAction_mk, hP]
  refine ⟨κ, hκ, fun κ' hκ' ↦ ?_⟩
  have hκ'' : residueOrbitAction M places κ' (DivisionOrbit.mk M places P) =
      DivisionOrbit.mk M places P' := hκ'
  have hfix : residueOrbitAction M places (κ⁻¹ * κ')
      (DivisionOrbit.mk M places P) = DivisionOrbit.mk M places P := by
    rw [map_mul, Equiv.Perm.mul_apply, map_inv, hκ'', ← hκ, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact (inv_mul_eq_one.mp (eq_one_of_residueOrbitAction_eq M places _ _ hfix)).symm

/-- Paper: Complete Lemma III.2.4.1.4, p. 263. Ψ_𝔞 is well defined on unit orbits: Φ_𝔞^γ commutes with the
change P_v ↦ [e]P_v, and the sign multiplier commutes with sgn_S(e). -/
theorem idealTransport_unitRelated (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (P Q : PrimitiveDivisionTuple M places) (h : P.UnitRelated M places Q) :
    (P.idealTransport M places a ha).UnitRelated M places (Q.idealTransport M places a ha) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  change unitTransport M places e (P.idealTransport M places a ha) = Q.idealTransport M places a ha
  rw [← idealTransport_unitTransport]
  exact congrArg (fun T ↦ T.idealTransport M places a ha) he

/-- Paper: Complete Definition III.2.4.1.3 and Lemma III.2.4.1.4, (III.2.4.1.2), p. 263. The permutation Ψ_𝔞 of 𝒯 attached
to an integral ideal 𝔞 prime to I, mapping 𝒯_γ to 𝒯_{γσ_𝔞}. -/
@[expose] def orbitIdealMap (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    DivisionOrbit M places → DivisionOrbit M places :=
  Quotient.map (fun P ↦ P.idealTransport M places a ha)
    fun _ _ h ↦ idealTransport_unitRelated M places a ha _ _ h

/-- Paper: Complete Definition III.2.4.1.3, (III.2.4.1.2), p. 263. Ψ_𝔞 acts on representatives by (III.2.4.1.2). -/
theorem orbitIdealMap_mk (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (P : PrimitiveDivisionTuple M places) :
    orbitIdealMap M places a ha (DivisionOrbit.mk M places P) =
      DivisionOrbit.mk M places (P.idealTransport M places a ha) :=
  rfl

/-- Paper: Complete Definition III.2.4.1.3, p. 263. Ψ_𝔞 maps 𝒯_γ into 𝒯_{γσ_𝔞}. -/
theorem orbitIdealMap_component (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (T : DivisionOrbit M places) :
    (orbitIdealMap M places a ha T).component = T.component * g.sigma a := by
  induction T using Quotient.inductionOn with
  | _ P => rfl

section OrbitHelpers

private theorem orbitIdealMap_bijective_aux (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    Function.Bijective (orbitIdealMap M places a ha) := by
  constructor
  · intro T T' h
    induction T using Quotient.inductionOn with
    | _ P =>
    induction T' using Quotient.inductionOn with
    | _ Q =>
    obtain ⟨e, he⟩ := Quotient.exact h
    apply Quotient.sound
    refine ⟨e, idealTransport_injective M places a ha ?_⟩
    change (unitTransport M places e P).idealTransport M places a ha = Q.idealTransport M places a ha
    rw [idealTransport_unitTransport]
    exact he
  · intro T
    induction T using Quotient.inductionOn with
    | _ Q =>
    obtain ⟨P, hP⟩ := idealTransport_surjective M places a ha Q
    exact ⟨Quotient.mk _ P, congrArg (Quotient.mk _) hP⟩

end OrbitHelpers

/-- Paper: Complete Lemma III.2.4.1.4, p. 263. For 𝔞 prime to I, (III.2.4.1.2) is a bijection 𝒯_γ → 𝒯_{γσ_𝔞}. -/
theorem orbitIdealMap_bijOn (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) (γ : Gal(H/F)) :
    Set.BijOn (orbitIdealMap M places a ha) {T | T.component = γ}
      {T | T.component = γ * g.sigma a} := by
  refine ⟨fun T hT ↦ ?_, (orbitIdealMap_bijective_aux M places a ha).1.injOn, fun T hT ↦ ?_⟩
  · exact (orbitIdealMap_component M places a ha T).trans (congrArg (· * g.sigma a) hT)
  · obtain ⟨T', rfl⟩ := (orbitIdealMap_bijective_aux M places a ha).2 T
    exact ⟨T', mul_right_cancel ((orbitIdealMap_component M places a ha T').symm.trans hT), rfl⟩

/-- Paper: Complete Lemma III.2.4.1.4, p. 263. Consequently Ψ_𝔞 is a bijection of 𝒯. -/
theorem orbitIdealMap_bijective (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    Function.Bijective (orbitIdealMap M places a ha) :=
  orbitIdealMap_bijective_aux M places a ha

end Orbits

section RationalWitness

section RationalHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

private theorem divisionPlaces_exists (g : Ground F H) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : Nonempty (DivisionPlaces H I S) := by
  classical
  have finiteLift (v : HeightOneSpectrum (𝓞 F)) :
      ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal := by
    obtain ⟨q, hq, hqv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) v.asIdeal
    have hne : q ≠ ⊥ := by
      intro h
      have hle : v.asIdeal ≤ Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) q :=
        (Ideal.liesOver_iff q v.asIdeal).mp hqv |>.le
      rw [h, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)] at hle
      exact v.ne_bot (le_bot_iff.mp hle)
    exact ⟨⟨q, hq.isPrime, hne⟩, hqv⟩
  have realLift (τ : {τ : InfinitePlace F // τ.IsReal}) :
      ∃ f : H →+* ℝ, f.comp (algebraMap F H) = InfinitePlace.embedding_of_isReal τ.property := by
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := H) τ.val
    have hw' : w.comap (algebraMap F H) = τ.val := hw
    have hτ : (w.comap (algebraMap F H)).IsReal := hw' ▸ τ.property
    have hunram := g.infinitePlaces.isUnramified w
    have hreal := (InfinitePlace.isUnramified_iff.mp hunram).resolve_right
      (InfinitePlace.not_isComplex_iff_isReal.mpr hτ)
    refine ⟨InfinitePlace.embedding_of_isReal hreal, RingHom.ext fun x ↦ ?_⟩
    apply Complex.ofReal_injective
    simp only [RingHom.comp_apply, InfinitePlace.embedding_of_isReal_apply]
    exact DFunLike.congr_fun ((InfinitePlace.comap_embedding_of_isReal _ hτ).symm.trans
      (congrArg InfinitePlace.embedding hw')) x
  exact ⟨⟨fun v ↦ (finiteLift v.val).choose, fun v ↦ (finiteLift v.val).choose_spec,
    fun τ ↦ (realLift τ.val).choose, fun τ ↦ (realLift τ.val).choose_spec⟩⟩

end RationalHelpers

private theorem rat_gal_eq_one (σ : Gal(ℚ/ℚ)) : σ = 1 :=
  AlgEquiv.ext fun x ↦ σ.commutes x

private theorem rat_unit_eq_one_or_neg_one (u : (𝓞 ℚ)ˣ) : u = 1 ∨ u = -1 := by
  let e := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (e u) with h | h
  · exact Or.inl (e.injective (h.trans (map_one e).symm))
  · have he : e (-1) = -1 := Units.ext Rat.ringOfIntegersEquiv.map_neg_one
    exact Or.inr (e.injective (h.trans he.symm))

private theorem rat_three_not_isUnit : ¬ IsUnit (3 : 𝓞 ℚ) := by
  intro h
  have h' := h.map Rat.ringOfIntegersEquiv
  rw [map_ofNat] at h'
  exact absurd (Int.isUnit_iff.mp h') (by decide)

/-- Over ℚ the Artin automorphisms are trivial, so the isogeny of 𝔞 is the scalar action of
its principalizer. -/
private theorem rat_idealHom_eq_act {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (a : (Ideal (𝓞 ℚ))⁰) :
    (M.idealHom a).toPowerSeries = (M.action.act (idealPrincipalizer c a)).toPowerSeries := by
  apply PowerSeries.map_injective (algebraMap (𝓞 ℚ) ℚ) (RingOfIntegers.coe_injective (K := ℚ))
  rw [M.idealHom_map, M.action_map, isogenySeries, scalarSeries]
  have hid : (g.sigma a).toRingHom = RingHom.id ℚ := RingHom.ext fun x ↦ (g.sigma a).commutes x
  have hσ : (idealLog c).map (g.sigma a).toRingHom = idealLog c := by
    rw [hid]
    exact congrFun (show (PowerSeries.map (RingHom.id ℚ) : PowerSeries ℚ → PowerSeries ℚ) = id
      from PowerSeries.map_id) _
  have key (B : PowerSeries ℚ) (hB : B = idealLog c) (h1 : IsUnit (PowerSeries.coeff 1 B))
      (h2 : IsUnit (PowerSeries.coeff 1 (idealLog c))) :
      B.substInvOfIsUnit h1 = (idealLog c).substInvOfIsUnit h2 := by
    subst hB
    rfl
  dsimp only
  rw [key _ hσ _ ((idealLog_linear c) ▸ isUnit_one)]


/-- Paper: ADIII Definitions 6.1 and 6.3, Lemmas 6.2 and 6.4, p. 21. Non-vacuity over ℚ with
I = (3) and the real place: Γ is trivial and C_{I,S} = ((ℤ/3)^× × {±1})/⟨(−1, −1)⟩ has
order 2, so 𝒯 has two orbits; the ideal (2) acts through the nontrivial class (2̄, +)
and moves every orbit, and the C_{I,S}-translation is nontrivial. -/
theorem rationalThreeOrbitWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c) (I a : (Ideal (𝓞 ℚ))⁰)
      (places : DivisionPlaces ℚ I Set.univ) (ha : IsCoprime a.val I.val),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧ a.val = Ideal.span {(2 : 𝓞 ℚ)} ∧
      Nat.card (DivisionOrbit M places) = 2 ∧
      (∀ T, orbitIdealMap M places a ha T ≠ T) ∧ residueOrbitAction M places ≠ 1 := by
  classical
  obtain ⟨g, c, -, -, hprin, -⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨I, hI, -, -, -, -, hcard, -⟩ := signedThreeWitness
  have h2 : Ideal.span {(2 : 𝓞 ℚ)} ∈ (Ideal (𝓞 ℚ))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact two_ne_zero)
  let a : (Ideal (𝓞 ℚ))⁰ := ⟨_, h2⟩
  have ha : IsCoprime a.val I.val := by
    rw [hI]
    exact (Ideal.isCoprime_span_singleton_iff 2 3).mpr ⟨-1, 1, by ring⟩
  obtain ⟨places⟩ := divisionPlaces_exists g I (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})
  have hπ : idealPrincipalizer c a = 2 := by
    have hn : Ideal.absNorm a.val = 2 := by
      change Ideal.absNorm (Ideal.span {(2 : 𝓞 ℚ)}) = 2
      rw [Ideal.absNorm_span_singleton]
      have h : (2 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) 2 := by simp
      rw [h, Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self]
      rfl
    rw [hprin, hn]
    rfl
  have hu2 : IsUnit (Ideal.Quotient.mk I.val (2 : 𝓞 ℚ)) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val 2) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, hI,
      Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩
  let τ₀ : (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal}) :=
    ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
  have hnot (γ : Gal(ℚ/ℚ)) :
      (hu2.unit, idealSignVector c places γ a) ∉ (signedUnitHom I Set.univ).range := by
    rintro ⟨e, he⟩
    rcases rat_unit_eq_one_or_neg_one e with rfl | rfl
    · have h1 := congrArg (fun p ↦ ((p.1 : (𝓞 ℚ ⧸ I.val)ˣ) : 𝓞 ℚ ⧸ I.val)) he
      simp only [map_one, Prod.fst_one, Units.val_one, IsUnit.unit_spec] at h1
      rw [← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, hI,
        Ideal.mem_span_singleton] at h1
      obtain ⟨k, hk⟩ := h1
      exact rat_three_not_isUnit (IsUnit.of_mul_eq_one (-k) (by linear_combination hk))
    · have h1 := congrArg (fun p ↦ ((p.2 τ₀ : SignTypeˣ) : SignType)) he
      have hL : (((signedUnitHom I Set.univ (-1)).2 τ₀ : SignTypeˣ) : SignType) = -1 := by
        change SignType.sign (InfinitePlace.embedding_of_isReal τ₀.val.property
          (algebraMap (𝓞 ℚ) ℚ ((-1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ))) = -1
        rw [Units.val_neg, Units.val_one, map_neg, map_one, map_neg, map_one,
          sign_neg (by norm_num : (-1 : ℝ) < 0)]
      have hR : ((idealSignVector c places γ a τ₀ : SignTypeˣ) : SignType) = 1 := by
        rw [idealSignVector_apply, hπ]
        have hγ : γ ((2 : 𝓞 ℚ) : ℚ) = 2 := γ.commutes 2
        rw [hγ, map_ofNat, sign_pos (by norm_num)]
      simp only at h1
      rw [hL, hR] at h1
      exact absurd h1 (by decide)
  have hseries (w : HeightOneSpectrum (𝓞 ℚ)) (γ : Gal(ℚ/ℚ)) :
      conjugateIdealSeries M w γ a = conjugateScalarSeries M w γ 2 := by
    rw [conjugateIdealSeries, conjugateScalarSeries, rat_idealHom_eq_act, hπ]
  have hmap (P : PrimitiveDivisionTuple M places) :
      orbitIdealMap M places a ha (DivisionOrbit.mk M places P) =
        residueOrbitAction M places
          (QuotientGroup.mk (hu2.unit, idealSignVector c places P.component a))
          (DivisionOrbit.mk M places P) := by
    rw [orbitIdealMap_mk, residueOrbitAction_mk]
    refine congrArg (DivisionOrbit.mk M places) (tuple_ext M places ?_ (mul_comm _ _) ?_)
    · change P.component * g.sigma a = P.component
      rw [rat_gal_eq_one (g.sigma a), mul_one]
    · intro v y
      rw [idealTransport_point, scalarTransport_point, hseries]
  obtain ⟨T₀, -⟩ := DivisionOrbit.component_surjective M places 1
  have hcomp (T T' : DivisionOrbit M places) : T.component = T'.component :=
    (rat_gal_eq_one _).trans (rat_gal_eq_one _).symm
  let f (κ : SignedResidueClass I Set.univ) : DivisionOrbit M places :=
    residueOrbitAction M places κ T₀
  have hbij : Function.Bijective f := by
    refine ⟨fun κ κ' h ↦ ?_, fun T ↦ ?_⟩
    · exact (residueOrbitAction_torsor M places T₀ (f κ) (hcomp _ _)).unique rfl h.symm
    · obtain ⟨κ, hκ, -⟩ := residueOrbitAction_torsor M places T₀ T (hcomp _ _)
      exact ⟨κ, hκ⟩
  refine ⟨g, c, M, I, a, places, ha, hI, rfl,
    (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans hcard, fun T hT ↦ ?_, fun h ↦ ?_⟩
  · induction T using Quotient.inductionOn with
    | _ P =>
    have hT' := (hmap P).symm.trans hT
    exact hnot P.component ((QuotientGroup.eq_one_iff _).mp
      (eq_one_of_residueOrbitAction_eq M places _ _ hT'))
  · apply hnot 1
    refine (QuotientGroup.eq_one_iff _).mp (eq_one_of_residueOrbitAction_eq M places _ T₀ ?_)
    rw [h]
    rfl

end RationalWitness

end Masullo.ADIII
