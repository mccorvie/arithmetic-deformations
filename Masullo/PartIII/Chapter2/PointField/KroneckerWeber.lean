module

public import Masullo.PartIII.Chapter2.PointField.Interfaces
import Masullo.PartIII.Chapter2.PointField.KroneckerWeber_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §4.2, pp. 17–18. Theorem 4.3 on formal division orbits, the
integral model, and the fields of its points. The sections proving these
statements can import Sec3c, which exposes the definitions and Lemma 4.4. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

section

open PowerSeries

private theorem map_subst_series {R S : Type*} [CommRing R] [CommRing S]
    (a : R →+* S) (f h : PowerSeries R) (hh : h.constantCoeff = 0) :
    PowerSeries.map a (f.subst h) = (f.map a).subst (h.map a) :=
  PowerSeries.map_subst (.of_constantCoeff_zero' hh) _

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
  -- The roots of this factor lie at the new level since `g` has nonzero constant term.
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

end

section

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
  -- Pull the residue map back to the prime of the untwisted coefficients.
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

end

section FormalTransportProof

open PowerSeries TauCeti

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

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

private theorem idealHom_linear_all (a : (Ideal (𝓞 F))⁰) :
    coeff 1 (M.idealHom a).toPowerSeries = idealPrincipalizer c a := by
  apply RingOfIntegers.coe_injective (K := H)
  have hz : (((idealPrincipalizer c a : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
    rw [constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  rw [← coeff_map (algebraMap (𝓞 H) H), M.idealHom_map, isogenySeries,
    coeff_one_subst hz, coeff_one_substInvOfIsUnit, coeff_smul, idealLog_linear, smul_eq_mul, mul_one]
  have hu : (((idealLog_coeff_one c (g.sigma a)) ▸ isUnit_one :
      IsUnit (coeff 1 ((idealLog c).map (g.sigma a).toRingHom))).unit : Hˣ) = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec, idealLog_coeff_one, Units.val_one]
  rw [hu, inv_one, Units.val_one, map_one, one_mul]

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "R" => w.adicCompletionIntegers H

private def localTwist (γ : Gal(H/F)) : 𝓞 H →+* R :=
  (algebraMap (𝓞 H) R).comp (RingOfIntegers.mapAlgEquiv γ).toRingHom

private def localIdeal (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) : PowerSeries R :=
  (M.idealHom a).toPowerSeries.map (localTwist γ)

private theorem localIdeal_zero (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) :
    (localIdeal M (w := w) γ a).constantCoeff = 0 := by
  rw [localIdeal, constantCoeff_map, (M.idealHom a).zero_constantCoeff, map_zero]

private theorem localIdeal_mul (γ : Gal(H/F)) (a b : (Ideal (𝓞 F))⁰) :
    localIdeal M (w := w) γ (a * b) =
      (localIdeal M (w := w) (γ * g.sigma a) b).subst (localIdeal M (w := w) γ a) := by
  dsimp only [localIdeal]
  rw [M.idealHom_mul, map_subst_series _ _ _ (M.idealHom a).zero_constantCoeff,
    ← RingHom.comp_apply, ← PowerSeries.map_comp]
  rfl

private theorem localIdeal_pow_residue (hw : w.asIdeal.LiesOver v.asIdeal)
    (γ : Gal(H/F)) (n : ℕ) :
    (localIdeal M (w := w) γ (primeIdeal v ^ n)).map (IsLocalRing.residue R) =
      X ^ (v.asIdeal.absNorm ^ n) := by
  induction n generalizing γ with
  | zero =>
    rw [pow_zero (primeIdeal v), localIdeal, idealHom_unit_series, PowerSeries.map_X,
      PowerSeries.map_X, pow_zero, pow_one]
  | succ n ih =>
    have hq : v.asIdeal.absNorm ≠ 0 :=
      (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)).ne'
    have hn := pow_ne_zero n hq
    have hprime : (localIdeal M (w := w) (γ * g.sigma (primeIdeal v ^ n)) (primeIdeal v)).map
        (IsLocalRing.residue R) = X ^ v.asIdeal.absNorm :=
      twistedPrime_reduction M v w hw _
    rw [pow_succ (primeIdeal v), localIdeal_mul, map_subst_series _ _ _ (localIdeal_zero M _ _),
      ih, hprime, subst_pow (.X_pow hn) X, subst_X (.X_pow hn), ← pow_mul, pow_succ]

private theorem localIdeal_linear_unit (hw : w.asIdeal.LiesOver v.asIdeal) (hI : v.asIdeal ∣ I.val)
    (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    IsUnit (coeff 1 (localIdeal M (w := w) γ a)) := by
  rw [localIdeal, coeff_map, idealHom_linear_all, localTwist, RingHom.comp_apply,
    w.isUnit_algebraMap_adicCompletionIntegers_iff]
  intro hz
  have hm : (RingOfIntegers.mapAlgEquiv γ).toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) =
      algebraMap (𝓞 F) (𝓞 H) := RingHom.ext (RingOfIntegers.mapAlgEquiv γ).commutes
  have hle : a.val.map (algebraMap (𝓞 F) (𝓞 H)) ≤ w.asIdeal := by
    have h := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    rwa [← Set.image_singleton, ← Ideal.map_span, idealPrincipalizer_generates, Ideal.map_map, hm] at h
  have hle' : a.val ≤ v.asIdeal := by
    have hover : v.asIdeal = Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal :=
      (Ideal.liesOver_iff w.asIdeal v.asIdeal).mp hw
    rw [Ideal.map_le_iff_le_comap, ← hover] at hle
    exact hle
  have hsup := Ideal.isCoprime_iff_sup_eq.mp ha
  exact v.isPrime.ne_top (top_le_iff.mp (hsup ▸ sup_le hle' (Ideal.dvd_iff_le.mp hI)))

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

private theorem localIdeal_transport_order (hw : w.asIdeal.LiesOver v.asIdeal)
    (hI : v.asIdeal ∣ I.val) (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (γ : Gal(H/F)) (b : (Ideal (𝓞 F))⁰) (P : PowerSeries R →ₐ[R] AlgebraicClosure (w.adicCompletion H)) :
    P ((localIdeal M (w := w) (γ * g.sigma a) b).subst (localIdeal M (w := w) γ a)) = 0 ↔
      P (localIdeal M (w := w) γ b) = 0 := by
  rw [← localIdeal_mul, mul_comm a b, localIdeal_mul]
  exact subst_point_eq_zero_iff P (localIdeal_zero M _ _) (localIdeal_zero M _ _)
    (localIdeal_linear_unit M hw hI _ _ ha)

private def localScalar (γ : Gal(H/F)) (e : (𝓞 F)ˣ) : PowerSeries R :=
  (M.action.act (e : 𝓞 F)).toPowerSeries.map (localTwist γ)

private theorem localScalar_zero (γ : Gal(H/F)) (e : (𝓞 F)ˣ) :
    (localScalar M (w := w) γ e).constantCoeff = 0 := by
  rw [localScalar, constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]

private theorem localScalar_one (γ : Gal(H/F)) :
    localScalar M (w := w) γ 1 = X := by
  rw [localScalar, Units.val_one, M.action.act_one, FormalGroupHom.id_toPowerSeries, PowerSeries.map_X]

private theorem localScalar_mul (γ : Gal(H/F)) (e d : (𝓞 F)ˣ) :
    localScalar M (w := w) γ (e * d) =
      (localScalar M (w := w) γ e).subst (localScalar M (w := w) γ d) := by
  rw [localScalar, Units.val_mul, M.action.act_mul_toPowerSeries,
    map_subst_series _ _ _ (M.action.act _).zero_constantCoeff]
  rfl

private theorem localScalar_linear_unit (γ : Gal(H/F)) (e : (𝓞 F)ˣ) :
    IsUnit (coeff 1 (localScalar M (w := w) γ e)) := by
  rw [localScalar, coeff_map, FormalModule.coeff_one_act]
  exact ((e.isUnit.map (algebraMap (𝓞 F) (𝓞 H))).map (localTwist γ))

private theorem localScalar_localIdeal (γ : Gal(H/F)) (e : (𝓞 F)ˣ) (a : (Ideal (𝓞 F))⁰) :
    (localScalar M (w := w) (γ * g.sigma a) e).subst (localIdeal M (w := w) γ a) =
      (localIdeal M (w := w) γ a).subst (localScalar M (w := w) γ e) := by
  have h := congrArg FormalGroupHom.toPowerSeries ((M.idealHom a).comp_act (e : 𝓞 F))
  rw [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.comp_toPowerSeries, FormalModule.map_act,
    FormalGroupHom.map_toPowerSeries] at h
  have hm := congrArg (PowerSeries.map (localTwist (w := w) γ)) h
  rw [map_subst_series _ _ _ (M.action.act _).zero_constantCoeff,
    map_subst_series _ _ _ (M.idealHom a).zero_constantCoeff,
    ← RingHom.comp_apply, ← PowerSeries.map_comp] at hm
  exact hm.symm

private theorem point_comp_subst {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (P : PowerSeries A →ₐ[A] L) {f : PowerSeries A} (hf : f.constantCoeff = 0) (x : PowerSeries A) :
    (P.comp (substAlgHom (.of_constantCoeff_zero' hf))) x = P (x.subst f) := by
  rw [AlgHom.comp_apply, coe_substAlgHom]

variable (places : DivisionPlaces H I S)

private theorem primitiveTuple_ext {P Q : PrimitiveDivisionTuple M places}
    (hc : P.component = Q.component) (hs : P.signs = Q.signs)
    (hx : ∀ v, P.point v X = Q.point v X) : P = Q := by
  have hpts : P.point = Q.point := by
    funext v
    apply points_ext_of_weierstrass (f := localIdeal M (w := places.above v) P.component
      (primeIdeal v.val ^ multiplicity v.val.asIdeal I.val))
    · rw [localIdeal_pow_residue M (places.liesOver v)]
      exact pow_ne_zero _ X_ne_zero
    · exact (P.exactOrder v).1
    · rw [hc]
      exact (Q.exactOrder v).1
    · exact hx v
  cases P
  cases Q
  cases hc
  cases hs
  cases hpts
  rfl

private def idealSign (c : CoherentGenerators g) (γ : Gal(H/F)) (a : (Ideal (𝓞 F))⁰) : S → SignTypeˣ :=
  fun τ ↦ Units.mk0 (SignType.sign (places.realLift τ (γ (idealPrincipalizer c a))))
    (sign_ne_zero.mpr (fun h ↦ idealPrincipalizer_ne_zero c a
      (RingOfIntegers.coe_injective (K := H) (γ.injective
        (((places.realLift τ).injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)))))

private theorem idealSign_mul (γ : Gal(H/F)) (a b : (Ideal (𝓞 F))⁰) :
    idealSign places c γ (a * b) = idealSign places c γ a * idealSign places c (γ * g.sigma a) b := by
  funext τ
  apply Units.ext
  simp only [idealSign, Units.val_mk0, Pi.mul_apply, Units.val_mul, idealPrincipalizer_mul,
    map_mul, sign_mul]
  rfl

private theorem idealSign_one (γ : Gal(H/F)) : idealSign places c γ 1 = 1 := by
  have h := primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil])
  have hπ : idealPrincipalizer c 1 = 1 := (congrArg Prod.fst h).symm
  funext τ
  apply Units.ext
  simp only [idealSign, Units.val_mk0, hπ, map_one, sign_one]
  rfl

private def transportIdeal (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (P : PrimitiveDivisionTuple M places) : PrimitiveDivisionTuple M places where
  component := P.component * g.sigma a
  signs := idealSign places c P.component a * P.signs
  point v := (P.point v).comp (substAlgHom (.of_constantCoeff_zero' (localIdeal_zero M _ a)))
  exactOrder v := by
    dsimp only
    constructor
    · rw [point_comp_subst _ (localIdeal_zero M _ _)]
      exact (localIdeal_transport_order M (places.liesOver v) v.property a ha _ _ _).mpr
        (P.exactOrder v).1
    · rw [point_comp_subst _ (localIdeal_zero M _ _)]
      exact (localIdeal_transport_order M (places.liesOver v) v.property a ha _ _ _).not.mpr
        (P.exactOrder v).2

private def transportUnit (e : (𝓞 F)ˣ) (P : PrimitiveDivisionTuple M places) :
    PrimitiveDivisionTuple M places where
  component := P.component
  signs := modulusSigns S (Units.map (algebraMap (𝓞 F) F).toMonoidHom e) * P.signs
  point v := (P.point v).comp (substAlgHom (.of_constantCoeff_zero' (localScalar_zero M _ e)))
  exactOrder v := by
    dsimp only
    have hz (b : (Ideal (𝓞 F))⁰) :
        P.point v ((localIdeal M (w := places.above v) P.component b).subst
          (localScalar M (w := places.above v) P.component e)) = 0 ↔
            P.point v (localIdeal M (w := places.above v) P.component b) = 0 := by
      rw [← localScalar_localIdeal]
      exact subst_point_eq_zero_iff _ (localScalar_zero M _ _) (localIdeal_zero M _ _)
        (localScalar_linear_unit M _ _)
    constructor
    · rw [point_comp_subst _ (localScalar_zero M _ _)]
      exact (hz _).mpr (P.exactOrder v).1
    · rw [point_comp_subst _ (localScalar_zero M _ _)]
      exact (hz _).not.mpr (P.exactOrder v).2

private theorem transportIdeal_point (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (P : PrimitiveDivisionTuple M places) (v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val})
    (x : PowerSeries ((places.above v).adicCompletionIntegers H)) :
    (transportIdeal M places a ha P).point v x =
      P.point v (x.subst (localIdeal M (w := places.above v) P.component a)) :=
  point_comp_subst _ (localIdeal_zero M _ _) x

private theorem transportUnit_point (e : (𝓞 F)ˣ) (P : PrimitiveDivisionTuple M places)
    (v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val})
    (x : PowerSeries ((places.above v).adicCompletionIntegers H)) :
    (transportUnit M places e P).point v x =
      P.point v (x.subst (localScalar M (w := places.above v) P.component e)) :=
  point_comp_subst _ (localScalar_zero M _ _) x

private theorem transportIdeal_one (h : IsCoprime (1 : (Ideal (𝓞 F))⁰).val I.val)
    (P : PrimitiveDivisionTuple M places) : transportIdeal M places 1 h P = P := by
  apply primitiveTuple_ext M places
  · simp only [transportIdeal, Ground.sigma, map_one, mul_one]
  · simp only [transportIdeal, idealSign_one, one_mul]
  · intro v
    rw [transportIdeal_point, localIdeal, idealHom_unit_series, PowerSeries.map_X, PowerSeries.X_subst]

private theorem transportIdeal_mul (a b : (Ideal (𝓞 F))⁰)
    (ha : IsCoprime a.val I.val) (hb : IsCoprime b.val I.val)
    (P : PrimitiveDivisionTuple M places) :
    transportIdeal M places (a * b) (ha.mul_left hb) P =
      transportIdeal M places b hb (transportIdeal M places a ha P) := by
  apply primitiveTuple_ext M places
  · simp only [transportIdeal, Ground.sigma, map_mul, mul_assoc]
  · simp only [transportIdeal, idealSign_mul]
    ac_rfl
  · intro v
    simp only [transportIdeal_point, subst_X (.of_constantCoeff_zero' (localIdeal_zero M _ _))]
    exact congrArg (P.point v) (localIdeal_mul M _ _ _)

private theorem transportUnit_one (P : PrimitiveDivisionTuple M places) :
    transportUnit M places 1 P = P := by
  apply primitiveTuple_ext M places
  · rfl
  · simp only [transportUnit, map_one, one_mul]
  · intro v
    rw [transportUnit_point, localScalar_one, PowerSeries.X_subst]

private theorem transportUnit_mul (e d : (𝓞 F)ˣ) (P : PrimitiveDivisionTuple M places) :
    transportUnit M places (e * d) P = transportUnit M places e (transportUnit M places d P) := by
  apply primitiveTuple_ext M places
  · rfl
  · simp only [transportUnit, map_mul, mul_assoc]
  · intro v
    simp only [transportUnit_point, subst_X (.of_constantCoeff_zero' (localScalar_zero M _ _))]
    exact congrArg (P.point v) (localScalar_mul M _ _ _)

private theorem transportIdeal_unit (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (e : (𝓞 F)ˣ) (P : PrimitiveDivisionTuple M places) :
    transportIdeal M places a ha (transportUnit M places e P) =
      transportUnit M places e (transportIdeal M places a ha P) := by
  apply primitiveTuple_ext M places
  · rfl
  · simp only [transportIdeal, transportUnit]
    ac_rfl
  · intro v
    simp only [transportIdeal_point, transportUnit_point,
      subst_X (.of_constantCoeff_zero' (localIdeal_zero M _ _)),
      subst_X (.of_constantCoeff_zero' (localScalar_zero M _ _))]
    exact congrArg (P.point v) (localScalar_localIdeal M _ _ _).symm

private theorem precomp_subst_inverse {B L : Type*} [CommRing B] [CommRing L] [Algebra B L]
    (P : PowerSeries B →ₐ[B] L) {f : PowerSeries B} (hf : f.constantCoeff = 0)
    (hu : IsUnit (coeff 1 f)) (x : PowerSeries B) :
    (P.comp (substAlgHom (.of_constantCoeff_zero' (constantCoeff_substInvOfIsUnit f hu))))
      (PowerSeries.subst f x) = P x := by
  rw [point_comp_subst _ (constantCoeff_substInvOfIsUnit f hu),
    subst_comp_subst_apply (.of_constantCoeff_zero' hf) (.substInvOfIsUnit _ _),
    subst_substInvOfIsUnit_right _ hf hu, PowerSeries.X_subst]

private theorem transportIdeal_bijective (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    Function.Bijective (transportIdeal M places a ha) := by
  let Support := {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val}
  let f (v : Support) (γ : Gal(H/F)) := localIdeal M (w := places.above v) γ a
  have h₀ (v : Support) (γ : Gal(H/F)) : (f v γ).constantCoeff = 0 := localIdeal_zero M γ a
  have h₁ (v : Support) (γ : Gal(H/F)) : IsUnit (coeff 1 (f v γ)) :=
    localIdeal_linear_unit M (places.liesOver v) v.property γ a ha
  let i (v : Support) (γ : Gal(H/F)) := (f v γ).substInvOfIsUnit (h₁ v γ)
  have hi (v : Support) (γ : Gal(H/F)) : (i v γ).constantCoeff = 0 :=
    constantCoeff_substInvOfIsUnit _ _
  have hleft (v : Support) (γ : Gal(H/F)) (x : PowerSeries ((places.above v).adicCompletionIntegers H)) :
      PowerSeries.subst (f v γ) (PowerSeries.subst (i v γ) x) = x := by
    rw [subst_comp_subst_apply (.of_constantCoeff_zero' (hi v γ)) (.of_constantCoeff_zero' (h₀ v γ)),
      subst_substInvOfIsUnit_left _ (h₀ v γ) (h₁ v γ), PowerSeries.X_subst]
  constructor
  · intro P Q h
    have hc : P.component = Q.component :=
      mul_right_cancel (congrArg PrimitiveDivisionTuple.component h)
    apply primitiveTuple_ext M places hc
    · have he := congrArg PrimitiveDivisionTuple.signs h
      change idealSign places c P.component a * P.signs = idealSign places c Q.component a * Q.signs at he
      rw [← hc] at he
      exact mul_left_cancel he
    · intro v
      let z : PowerSeries ((places.above v).adicCompletionIntegers H) :=
        PowerSeries.subst (i v P.component) (X : PowerSeries ((places.above v).adicCompletionIntegers H))
      have he := congrArg (fun T : PrimitiveDivisionTuple M places ↦ T.point v z) h
      rw [transportIdeal_point, transportIdeal_point] at he
      rw [← hc] at he
      have hz : PowerSeries.subst (localIdeal M (w := places.above v) P.component a) z = X :=
        hleft v P.component X
      rwa [hz] at he
  · intro Q
    let γ := Q.component * (g.sigma a)⁻¹
    have hc : γ * g.sigma a = Q.component := inv_mul_cancel_right _ _
    let point (v : Support) :
        PowerSeries ((places.above v).adicCompletionIntegers H) →ₐ[(places.above v).adicCompletionIntegers H]
          AlgebraicClosure ((places.above v).adicCompletion H) :=
      (Q.point v).comp (substAlgHom (.of_constantCoeff_zero' (hi v γ)))
    have hp (v : Support) (x : PowerSeries ((places.above v).adicCompletionIntegers H)) :
        point v (PowerSeries.subst (f v γ) x) = Q.point v x :=
      precomp_subst_inverse (Q.point v) (h₀ v γ) (h₁ v γ) x
    have ho (v : Support) (b : (Ideal (𝓞 F))⁰) :
        point v (localIdeal M (w := places.above v) γ b) = 0 ↔
          Q.point v (localIdeal M (w := places.above v) Q.component b) = 0 := by
      rw [← hc]
      have he := localIdeal_transport_order M (places.liesOver v) v.property a ha γ b (point v)
      have hz := hp v (localIdeal M (w := places.above v) (γ * g.sigma a) b)
      exact he.symm.trans (by rw [hz])
    let P : PrimitiveDivisionTuple M places :=
      ⟨γ, (idealSign places c γ a)⁻¹ * Q.signs, point, fun v ↦
        ⟨(ho v _).mpr (Q.exactOrder v).1, (ho v _).not.mpr (Q.exactOrder v).2⟩⟩
    have hs : (transportIdeal M places a ha P).signs = Q.signs :=
      mul_inv_cancel_left (idealSign places c γ a) _
    have hx (v : Support) : (transportIdeal M places a ha P).point v X = Q.point v X :=
      (transportIdeal_point M places a ha P v X).trans (hp v X)
    exact ⟨P, primitiveTuple_ext M places hc hs hx⟩

private def divisionUnitRel : Setoid (PrimitiveDivisionTuple M places) where
  r P Q := ∃ e, transportUnit M places e P = Q
  iseqv := ⟨fun P ↦ ⟨1, transportUnit_one M places P⟩,
    fun {P Q} ⟨e, he⟩ ↦ ⟨e⁻¹, by rw [← he, ← transportUnit_mul, inv_mul_cancel, transportUnit_one]⟩,
    fun {P Q T} ⟨e, he⟩ ⟨d, hd⟩ ↦ ⟨d * e, by rw [transportUnit_mul, he, hd]⟩⟩

private def permuteDivisionOrbits (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
    Equiv.Perm (Quotient (divisionUnitRel M places)) :=
  Quotient.congr (Equiv.ofBijective _ (transportIdeal_bijective M places a ha)) (by
    intro P Q
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, (transportIdeal_unit M places a ha e P).symm.trans
        (congrArg (transportIdeal M places a ha) he)⟩
    · rintro ⟨e, he⟩
      exact ⟨e, (transportIdeal_bijective M places a ha).1
        ((transportIdeal_unit M places a ha e P).trans he)⟩)

private theorem permuteDivisionOrbits_mk (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val)
    (P : PrimitiveDivisionTuple M places) :
    permuteDivisionOrbits M places a ha (Quotient.mk _ P) =
      Quotient.mk (divisionUnitRel M places) (transportIdeal M places a ha P) := rfl

private def integralPrimeTo (I : (Ideal (𝓞 F))⁰) : Submonoid (Ideal (𝓞 F))⁰ where
  carrier := {a | IsCoprime a.val I.val}
  one_mem' := isCoprime_one_left
  mul_mem' := fun ha hb ↦ IsCoprime.mul_left ha hb

private def fractionalOfIntegral (I : (Ideal (𝓞 F))⁰) :
    integralPrimeTo I →* idealsPrimeToLevel I :=
  ((FractionalIdeal.mk0 F).comp (integralPrimeTo I).subtype).codRestrict _
    (fun a ↦ Subgroup.subset_closure ⟨a.val, a.property, rfl⟩)

private theorem fractionalOfIntegral_injective (I : (Ideal (𝓞 F))⁰) :
    Function.Injective (fractionalOfIntegral I) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  exact FractionalIdeal.coeIdeal_injective (K := F)
    (congrArg (fun x : idealsPrimeToLevel I ↦ (x.val : FractionalIdeal (𝓞 F)⁰ F)) hab)

private theorem fractionalOfIntegral_fraction (x : idealsPrimeToLevel I) :
    ∃ a b : integralPrimeTo I, x * fractionalOfIntegral I b = fractionalOfIntegral I a := by
  have hf : ∃ a b : integralPrimeTo I,
      x.val * (fractionalOfIntegral I b).val = (fractionalOfIntegral I a).val := by
    refine Subgroup.closure_induction
      (p := fun y _ ↦ ∃ a b : integralPrimeTo I,
        y * (fractionalOfIntegral I b).val = (fractionalOfIntegral I a).val)
      ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, 1, by
        rw [map_one, Subgroup.coe_one, mul_one]
        rfl⟩
    · exact ⟨1, 1, one_mul _⟩
    · rintro y z _ _ ⟨a, b, hab⟩ ⟨d, e, hde⟩
      refine ⟨a * d, b * e, ?_⟩
      simp only [map_mul, Subgroup.coe_mul]
      calc
        y * z * ((fractionalOfIntegral I b).val * (fractionalOfIntegral I e).val) =
            (y * (fractionalOfIntegral I b).val) * (z * (fractionalOfIntegral I e).val) := by ac_rfl
        _ = _ := by rw [hab, hde]
    · rintro y _ ⟨a, b, hab⟩
      exact ⟨b, a, inv_mul_eq_iff_eq_mul.mpr hab.symm⟩
  obtain ⟨a, b, h⟩ := hf
  exact ⟨a, b, Subtype.ext h⟩

private def integralOrbitAction : integralPrimeTo I →* Equiv.Perm (Quotient (divisionUnitRel M places)) where
  toFun a := permuteDivisionOrbits M places a.val a.property
  map_one' := by
    ext Q
    induction Q using Quotient.inductionOn with
    | _ P =>
      exact congrArg (Quotient.mk (divisionUnitRel M places))
        (transportIdeal_one M places isCoprime_one_left P)
  map_mul' a b := by
    ext Q
    induction Q using Quotient.inductionOn with
    | _ P =>
      exact congrArg (Quotient.mk (divisionUnitRel M places))
        ((congrArg (fun d : integralPrimeTo I ↦ transportIdeal M places d.val d.property P)
          (mul_comm a b)).trans (transportIdeal_mul M places b.val a.val b.property a.property P))

end FormalTransportProof

section FractionExtension

open scoped IsMulCommutative

private theorem extend_fraction_action {D A G : Type*} [CommMonoid D] [CommGroup A] [Group G]
    (i : D →* A) (hi : Function.Injective i) (hf : ∀ x, ∃ a b, x * i b = i a)
    (f : D →* G) : ∃ F : A →* G, ∀ a, F (i a) = f a := by
  let K := Subgroup.closure (Set.range f)
  have : IsMulCommutative K := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm])
  let : CommGroup K := inferInstance
  let loc : (⊤ : Submonoid D).LocalizationMap A :=
    ⟨i.toMulHom, ⟨fun _ ↦ Group.isUnit _, fun x ↦ by
      obtain ⟨a, b, hab⟩ := hf x
      exact ⟨(a, ⟨b, trivial⟩), hab⟩,
      fun h ↦ ⟨1, by simpa only [Submonoid.coe_one, one_mul] using hi h⟩⟩⟩
  let fk : D →* K := f.codRestrict K fun a ↦ Subgroup.subset_closure ⟨a, rfl⟩
  let FF := loc.lift (g := fk) (fun _ ↦ Group.isUnit _)
  exact ⟨K.subtype.comp FF, fun a ↦ congrArg Subtype.val (loc.lift_eq (g := fk) _ a)⟩

end FractionExtension

universe uF uH
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

section FormalAction

-- TODO(later): needs §6 for the ideal permutations and the ray-principal stabilizer.

variable (places : DivisionPlaces H I S)

/-- Paper: Complete Theorem III.2.2.2.1(1), p. 258. The choices of finite and real places
required for the isogeny action exist simultaneously.
Forward proof: Masullo.ArithmeticDeformations.III.Sec6. -/
theorem divisionPlaces_nonempty (g : Ground F H) (I : (Ideal (𝓞 F))⁰)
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

/-- Paper: Complete Theorem III.2.2.2.1(1), p. 258. The formal isogenies induce the fractional
ideal action on the signed unit orbits of all conjugates. Each component
contains a tuple with the specified residue orders.
Forward proof: Masullo.ArithmeticDeformations.III.Sec6. -/
theorem primitiveDivisionTuple_exists (γ : Gal(H/F)) :
    ∃ P : PrimitiveDivisionTuple M places, P.component = γ := by
  classical
  have hpoint (v : {v : HeightOneSpectrum (𝓞 F) // v.asIdeal ∣ I.val}) :
      let w := places.above v
      let n := multiplicity v.val.asIdeal I.val
      let a := (algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp
        (RingOfIntegers.mapAlgEquiv γ).toRingHom
      let equation := fun k : ℕ ↦ (M.idealHom (primeIdeal v.val ^ k)).toPowerSeries.map a
      ∃ P : PowerSeries (w.adicCompletionIntegers H) →ₐ[w.adicCompletionIntegers H]
          AlgebraicClosure (w.adicCompletion H), P (equation n) = 0 ∧ P (equation (n - 1)) ≠ 0 := by
    have hn : 0 < multiplicity v.val.asIdeal I.val :=
      multiplicity_pos_of_dvd v.property (Ideal.finiteMultiplicity v.val.isPrime.ne_top
        (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
    dsimp only
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hk, Nat.succ_sub_one]
    exact twistedPrimePoint M v.val (places.above v) (places.liesOver v) γ k
  exact ⟨⟨γ, 1, fun v ↦ (hpoint v).choose, fun v ↦ (hpoint v).choose_spec⟩, rfl⟩

/-- Paper: Complete Theorem III.2.2.2.1(1), p. 258. Formula (III.2.4.1.2) extends to an ideal action
on exactly these orbits.
Forward proof: Masullo.ArithmeticDeformations.III.Sec6. -/
theorem formalRayAction_nonempty : Nonempty (FormalRayAction M places) := by
  obtain ⟨action, haction⟩ := extend_fraction_action (fractionalOfIntegral I)
    (fractionalOfIntegral_injective I) fractionalOfIntegral_fraction (integralOrbitAction M places)
  refine ⟨⟨Quotient (divisionUnitRel M places), Quotient.mk _, Quotient.mk_surjective, action, ?_⟩⟩
  intro a ha P Q
  have happly : action ⟨FractionalIdeal.mk0 F a, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩
        (Quotient.mk (divisionUnitRel M places) P) =
      Quotient.mk (divisionUnitRel M places) (transportIdeal M places a ha P) :=
    DFunLike.congr_fun (haction ⟨a, ha⟩) _
  rw [happly]
  constructor
  · intro h
    obtain ⟨e, he⟩ := Quotient.exact h
    subst Q
    refine ⟨ha, rfl, e, ?_, ?_⟩
    · intro v
      rw [transportUnit_point, transportIdeal_point, PowerSeries.subst_X
        (.of_constantCoeff_zero' (localScalar_zero M _ _))]
      rfl
    · intro τ
      simp only [transportIdeal, transportUnit, Pi.mul_apply, Units.val_mul, idealSign,
        Units.val_mk0]
      ac_rfl
  · rintro ⟨_, hc, e, hf, hs⟩
    apply Quotient.sound
    refine ⟨e, primitiveTuple_ext M places hc.symm ?_ ?_⟩
    · funext τ
      apply Units.ext
      simpa only [transportIdeal, transportUnit, Pi.mul_apply, Units.val_mul, idealSign,
        Units.val_mk0, mul_left_comm, mul_assoc] using (hs τ).symm
    · intro v
      rw [transportUnit_point, transportIdeal_point, PowerSeries.subst_X
        (.of_constantCoeff_zero' (localScalar_zero M _ _))]
      simpa only [transportIdeal, ← hc, localIdeal, localScalar, localTwist] using (hf v).symm

variable {M places} (T : FormalRayAction M places)

/-- Paper: Complete Theorem III.2.2.2.1(1), p. 258. Fractional ideals act transitively on
primitive signed division orbits.
Forward proof: Masullo.ArithmeticDeformations.III.Sec6. -/
theorem FormalRayAction.transitive (P Q : T.Orbit) :
    ∃ a : idealsPrimeToLevel I, T.action a P = Q := by sorry

/-- Paper: Complete Theorem III.2.2.2.1(1), p. 258. The stabilizer of every orbit consists of
precisely the principal ideals with a ray generator. Thus it equals the
kernel, and the induced ray class action is free.
Forward proof: Masullo.ArithmeticDeformations.III.Sec6. -/
theorem FormalRayAction.fixes_iff (a : idealsPrimeToLevel I) (P : T.Orbit) :
    T.action a P = P ↔ IsRayPrincipal I S a.val := by sorry

/-- Paper: Complete Theorem III.2.2.2.1(1), p. 258. Starting at any primitive orbit, the orbit
map gives a bijection from the quotient of prime-to-level fractional ideals
by the action kernel. The preceding stabilizer formula identifies this
quotient with the signed ray ideal class group.
Forward proof: Masullo.ArithmeticDeformations.III.Sec6. -/
theorem FormalRayAction.orbitEquiv (P : T.Orbit) :
    ∃ e : (idealsPrimeToLevel I ⧸ T.action.ker) ≃ T.Orbit,
      ∀ a, e (QuotientGroup.mk a) = T.action a P := by
  let act := QuotientGroup.lift T.action.ker T.action le_rfl
  let f : (idealsPrimeToLevel I ⧸ T.action.ker) → T.Orbit := fun a ↦ act a P
  have hsurj : Function.Surjective f := by
    intro Q
    obtain ⟨a, ha⟩ := T.transitive P Q
    exact ⟨QuotientGroup.mk a, ha⟩
  have hinj : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        intro hab
        have hp : T.action a P = T.action b P := hab
        have h : T.action a = T.action b := by
          ext Q
          obtain ⟨d, rfl⟩ := T.transitive P Q
          calc
            T.action a (T.action d P) = T.action (a * d) P :=
              DFunLike.congr_fun (T.action.map_mul a d).symm P
            _ = T.action d (T.action a P) := by
              rw [mul_comm, map_mul]
              rfl
            _ = T.action d (T.action b P) := congrArg (T.action d) hp
            _ = T.action (d * b) P := DFunLike.congr_fun (T.action.map_mul d b).symm P
            _ = T.action b (T.action d P) := by
              rw [mul_comm, map_mul]
              rfl
        exact (QuotientGroup.quotientKerEquivRange T.action).injective (Subtype.ext h)
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

end FormalAction

section GlobalModel

-- TODO(later): needs §7 for Galois realization and §8 for the integral order.

/-- Paper: Complete Theorem III.2.2.2.1(2), p. 258. There is one finite flat affine B-scheme
whose generic labels and arithmetic Frobenius are as in (4.1.1). It is étale
away from the extended level, and its completion at each prime of the level
has the specified local invariant ring.
Forward proof: Masullo.ArithmeticDeformations.III.Sec8 (generic realization in §7). -/
theorem signedOrbitModel_exists (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ (X : Type uH) (_ : CommRing X) (_ : Algebra (𝓞 H) X),
      Module.Finite (𝓞 H) X ∧ Module.Flat (𝓞 H) X ∧
      Nonempty (SignedGenericFiber c I S (H ⊗[𝓞 H] X) (AlgebraicClosure H)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)),
        w.asIdeal.LiesOver v.asIdeal → ¬ v.asIdeal ∣ I.val →
        let Bq := Localization.AtPrime w.asIdeal
        Algebra.Etale Bq (Bq ⊗[𝓞 H] X)) ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
        (s : LocalGround g v w) (m : ℕ+) (J : (Ideal (𝓞 F))⁰),
        I = primeIdeal v ^ (m : ℕ) * J → ¬ v.asIdeal ∣ J.val →
        IsCompletedOrbitOrder I S M s m J X := by sorry

end GlobalModel

section Fields

-- TODO(later): needs §7 for recognition of the finite fields and §10 for the union.

variable {A : Type*} [CommRing A] [Algebra H A]
variable {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω]
variable [IsAlgClosure F Ω] [IsAlgClosure H Ω] (X : SignedGenericFiber c I S A Ω)

/-- Paper: Complete Definition III.2.2.1.1, p. 257. The split-prime
specification singles out one finite abelian ray field inside the fixed
closure, for each modulus, including I = (1).
Forward proof: Masullo.ArithmeticDeformations.III.Sec7. -/
theorem signedRayField_existsUnique (F Ω : Type*) [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃! K : IntermediateField F Ω, IsSignedRayField I S K := by sorry

/-- Paper: Complete Theorem III.2.2.2.1(3), p. 258. The generic algebra is the product over
all integral divisors J of I of their ray fields with the same signs. In
particular the factors are H-algebras with the fixed embedding over F.
Forward proof: Masullo.ArithmeticDeformations.III.Sec7. -/
theorem SignedGenericFiber.product_decomposition (X : SignedGenericFiber c I S A Ω) :
    ∃ K : {J : (Ideal (𝓞 F))⁰ // J.val ∣ I.val} → IntermediateField H Ω,
      (∀ J, IsSignedRayField J.val S ((K J).restrictScalars F)) ∧
      Nonempty (A ≃ₐ[H] ((J : {J : (Ideal (𝓞 F))⁰ // J.val ∣ I.val}) → K J)) := by sorry

/-- Paper: Complete Theorem III.2.2.2.1(3), p. 258. The compositum of the fields of all points
in the same closure is the ray field F_{I,S}.
Forward proof: Masullo.ArithmeticDeformations.III.Sec7. -/
theorem SignedGenericFiber.allPointField_eq (X : SignedGenericFiber c I S A Ω)
    (K : IntermediateField F Ω) (hK : IsSignedRayField I S K) :
    (allPointField H A Ω).restrictScalars F = K := by sorry

/-- Paper: Complete Theorem III.2.2.2.1(3), p. 258. Each individual point with a primitive
representative generates the ray field over the ordinary Hilbert class field.
Forward proof: Masullo.ArithmeticDeformations.III.Sec7. -/
theorem SignedGenericFiber.primitivePointField_eq (P : A →ₐ[H] Ω)
    (x : 𝓞 F ⧸ I.val) (s : S → SignTypeˣ) (hx : IsPrimitiveResidue I x)
    (hP : X.label P = Quotient.mk _ (x, s)) (K : IntermediateField F Ω) (hK : IsSignedRayField I S K) :
    (pointField P).restrictScalars F = K := by sorry

/-- Paper: Complete Theorem III.2.2.2.1(3), p. 258. With all real places, the set-theoretic
union of the point fields as I varies is the maximal abelian extension,
written as the union of the finite abelian subextensions of the same closure.
Forward proof: Masullo.ArithmeticDeformations.III.Sec10. -/
theorem signedPointField_union (A : (Ideal (𝓞 F))⁰ → Type*)
    [∀ J, CommRing (A J)] [∀ J, Algebra H (A J)]
    (models : ∀ J, SignedGenericFiber c J Set.univ (A J) Ω) :
    (⋃ J, (allPointField H (A J) Ω : Set Ω)) =
      ⋃ (K : IntermediateField F Ω) (_ : FiniteDimensional F K) (_ : IsAbelianGalois F K),
        (K : Set Ω) := by sorry

end Fields

section RationalWitnessProof

open PowerSeries TauCeti

private theorem rationalIdeal_span_norm (J : Ideal (𝓞 ℚ)) :
    J = Ideal.span {(J.absNorm : 𝓞 ℚ)} := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm.toRingHom Rat.ringOfIntegersEquiv.symm.surjective
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal J
  let n := (Rat.ringOfIntegersEquiv x).natAbs
  have hspan : J = Ideal.span {(n : 𝓞 ℚ)} := by
    rw [hx]
    rcases Int.natAbs_eq (Rat.ringOfIntegersEquiv x) with h | h
    · have hh : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_natCast]; exact h)
      rw [hh]
    · have hh : x = -(n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_neg, map_natCast]; exact h)
      exact (congrArg (fun a : 𝓞 ℚ ↦ Ideal.span {a}) hh).trans (Ideal.span_singleton_neg _)
  have he : 𝓞 ℚ ≃ₗ[ℤ] ℤ := Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv
  have hr : Module.finrank ℤ (𝓞 ℚ) = 1 := (LinearEquiv.finrank_eq he).trans (Module.finrank_self ℤ)
  nth_rw 2 [hspan]
  rw [Ideal.absNorm_span_natCast, hr, pow_one]
  exact hspan

private theorem rationalUnit_cases (e : (𝓞 ℚ)ˣ) : e = 1 ∨ e = -1 := by
  let f := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (f e) with h | h
  · exact Or.inl (f.injective (h.trans (map_one f).symm))
  · exact Or.inr (f.injective (h.trans (Units.ext Rat.ringOfIntegersEquiv.map_neg_one).symm))

private def twoPolynomial (B : Type*) [CommRing B] : Polynomial B :=
  Polynomial.X * (Polynomial.X - 2)

private theorem twoPolynomial_baseChange (B C : Type*) [CommRing B] [CommRing C] [Algebra B C] :
    (twoPolynomial B).map (algebraMap B C) = twoPolynomial C := by
  simp only [twoPolynomial, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]

private theorem twoPolynomial_split (L : Type*) [Field L] [CharZero L] :
    Nonempty (AdjoinRoot (twoPolynomial L) ≃ₐ[L] L × L) := by
  let I := Ideal.span {(Polynomial.X : Polynomial L)}
  let J := Ideal.span {(Polynomial.X - 2 : Polynomial L)}
  have hcop : IsCoprime I J := by
    refine Ideal.isCoprime_iff_exists.mpr
      ⟨Polynomial.C (2⁻¹ : L) * Polynomial.X, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
        -Polynomial.C (2⁻¹ : L) * (Polynomial.X - 2), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    have htwo : (2 : Polynomial L) = Polynomial.C (2 : L) := (map_ofNat Polynomial.C 2).symm
    rw [htwo]
    calc
      _ = Polynomial.C (2⁻¹ : L) * Polynomial.C (2 : L) := by ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (OfNat.ofNat_ne_zero 2), map_one]
  have hIJ : Ideal.span {twoPolynomial L} = I * J := by rw [twoPolynomial, Ideal.span_singleton_mul_span_singleton]
  let e := Ideal.quotientMulEquivQuotientProd I J hcop
  let e' : (Polynomial L ⧸ I * J) ≃ₐ[L] (Polynomial L ⧸ I) × (Polynomial L ⧸ J) :=
    AlgEquiv.ofCommutes e (fun a ↦ by
      apply Prod.ext
      · exact Ideal.quotientMulEquivQuotientProd_fst I J hcop (Ideal.Quotient.mk _ (Polynomial.C a))
      · exact Ideal.quotientMulEquivQuotientProd_snd I J hcop (Ideal.Quotient.mk _ (Polynomial.C a)))
  have h0 : Ideal.span {Polynomial.X - Polynomial.C (0 : L)} = I := by rw [Polynomial.C_0, sub_zero]
  have h2 : Ideal.span {Polynomial.X - Polynomial.C (2 : L)} = J := by rw [map_ofNat]
  exact ⟨(Ideal.quotientEquivAlgOfEq L hIJ).trans (e'.trans (AlgEquiv.prodCongr
    ((Ideal.quotientEquivAlgOfEq L h0.symm).trans (Polynomial.quotientSpanXSubCAlgEquiv 0))
    ((Ideal.quotientEquivAlgOfEq L h2.symm).trans (Polynomial.quotientSpanXSubCAlgEquiv 2))))⟩

private theorem splitPair_points {L E : Type*} [Field L] [Field E] [Algebra L E]
    (P : L × L →ₐ[L] E) :
    P = (Algebra.ofId L E).comp (AlgHom.fst L L L) ∨
      P = (Algebra.ofId L E).comp (AlgHom.snd L L L) := by
  have hsq : P (1, 0) * P (1, 0) = P (1, 0) := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul, zero_mul]
  rcases mul_eq_zero.mp (by rw [mul_sub, hsq, mul_one, sub_self] :
      P (1, 0) * (P (1, 0) - 1) = 0) with h | h
  · right
    have hsum : P (1, 0) + P (0, 1) = 1 := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact P.map_one
    have h₁ : P (0, 1) = 1 := by simpa only [h, zero_add] using hsum
    ext x
    have hx : (0, 1) * x = (0, 1) * algebraMap L (L × L) x.2 := by
      apply Prod.ext
      · simp only [Prod.fst_mul, Prod.algebraMap_apply, Algebra.algebraMap_self_apply, zero_mul]
      · simp only [Prod.snd_mul, Prod.algebraMap_apply, Algebra.algebraMap_self_apply, one_mul]
    have he := congrArg P hx
    rw [map_mul, map_mul, h₁, one_mul, one_mul, P.commutes] at he
    exact he
  · left
    have h₁ := sub_eq_zero.mp h
    ext x
    have hx : (1, 0) * x = (1, 0) * algebraMap L (L × L) x.1 := by
      apply Prod.ext
      · simp only [Prod.fst_mul, Prod.algebraMap_apply, Algebra.algebraMap_self_apply, one_mul]
      · simp only [Prod.snd_mul, Prod.algebraMap_apply, Algebra.algebraMap_self_apply, zero_mul]
    have he := congrArg P hx
    rw [map_mul, map_mul, h₁, one_mul, one_mul, P.commutes] at he
    exact he

private def splitPair_pointEquiv (L E : Type*) [Field L] [Field E] [Algebra L E] :
    Bool ≃ (L × L →ₐ[L] E) := by
  let P := (Algebra.ofId L E).comp (AlgHom.fst L L L)
  let Q := (Algebra.ofId L E).comp (AlgHom.snd L L L)
  let f (b : Bool) := if b then P else Q
  have hne : P ≠ Q := by
    intro h
    apply one_ne_zero (α := E)
    simpa only [P, Q, AlgHom.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply,
      Algebra.ofId_apply, map_one, map_zero] using DFunLike.congr_fun h (1, 0)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact (hne h.symm).elim
    · exact (hne h).elim
    · rfl
  · intro x
    rcases splitPair_points x with h | h
    · exact ⟨true, h.symm⟩
    · exact ⟨false, h.symm⟩

private def twoResidueEquiv (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(2 : 𝓞 ℚ)}) :
    (𝓞 ℚ ⧸ I.val) ≃+* ZMod 2 :=
  (Ideal.quotientEquiv I.val (Ideal.span {(2 : ℤ)}) Rat.ringOfIntegersEquiv
    (by rw [hI, Ideal.map_span, Set.image_singleton, map_ofNat])).trans
    (Int.quotientSpanNatEquivZMod 2)

private theorem twoSignedOrbitRel (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(2 : 𝓞 ℚ)})
    (x y : (𝓞 ℚ ⧸ I.val) × ((∅ : Set {τ : InfinitePlace ℚ // τ.IsReal}) → SignTypeˣ)) :
    (signedOrbitRel I ∅).r x y ↔ x.1 = y.1 := by
  have hU : Subsingleton (𝓞 ℚ ⧸ I.val)ˣ := by
    have : Subsingleton (ZMod 2)ˣ := by
      rw [← Finite.card_le_one_iff_subsingleton, Nat.card_eq_fintype_card]
      decide
    exact (Units.mapEquiv (twoResidueEquiv I hI).toMulEquiv).injective.subsingleton
  rw [signedOrbitRel_iff]
  constructor
  · rintro ⟨u, h⟩
    have he : (signedUnitHom I ∅ u).1 = (1 : (𝓞 ℚ ⧸ I.val)ˣ) := Subsingleton.elim _ _
    simpa only [he, Units.val_one, one_mul] using congrArg Prod.fst h
  · intro h
    exact ⟨1, Prod.ext (by simpa only [map_one, Prod.fst_one, Units.val_one, one_mul] using h)
      (Subsingleton.elim _ _)⟩

private theorem twoNormParameter_mod (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(2 : 𝓞 ℚ)}) (hmax : I.val.IsMaximal)
    {g : Ground ℚ ℚ} (c : CoherentGenerators g)
    (hc : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ¬ v.asIdeal ∣ I.val)
    (ξ : 𝓞 ℚ)
    (hξ : @algebraMap (𝓞 ℚ) (𝓞 ℚ) _ _ (NumberField.inst_ringOfIntegersAlgebra ℚ ℚ) ξ =
      normParameter g v ⟨c.pi v, c.generates v⟩) :
    Ideal.Quotient.mk I.val ξ = 1 := by
  have halg (a : 𝓞 ℚ) :
      @algebraMap (𝓞 ℚ) (𝓞 ℚ) _ _ (NumberField.inst_ringOfIntegersAlgebra ℚ ℚ) a = a :=
    RingOfIntegers.coe_injective (K := ℚ) rfl
  have hauto (a : 𝓞 ℚ) : RingOfIntegers.mapAlgEquiv (1 : Gal(ℚ/ℚ)) a = a :=
    RingOfIntegers.coe_injective (K := ℚ) rfl
  have hξ' : ξ = (v.asIdeal.absNorm : 𝓞 ℚ) := by
    have hσv : g.sigma (primeIdeal v) = 1 := Subsingleton.elim _ _
    simpa only [halg, normParameter, hσv, orderOf_one, Finset.range_one,
      Finset.prod_singleton, pow_zero, hauto, hc] using hξ
  have hn : ¬ (2 : ℕ) ∣ v.asIdeal.absNorm := by
    intro hn
    obtain ⟨k, hk⟩ := hn
    have hle : v.asIdeal ≤ I.val := by
      rw [rationalIdeal_span_norm v.asIdeal, hk, hI, Nat.cast_mul, Nat.cast_ofNat]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 ℚ), rfl⟩))
    exact hv (Ideal.dvd_iff_le.mpr ((v.isMaximal.eq_of_le hmax.ne_top hle).ge))
  let eV := twoResidueEquiv I hI
  apply eV.injective
  rw [hξ', map_one]
  have heq (n : ℕ) : eV (Ideal.Quotient.mk I.val (n : 𝓞 ℚ)) = (n : ZMod 2) :=
    map_natCast (eV.toRingHom.comp (Ideal.Quotient.mk I.val)) n
  rw [heq]
  have hne : (v.asIdeal.absNorm : ZMod 2) ≠ 0 := fun h ↦ hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact (by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) _ hne

private theorem splitPair_point_fixed {A E : Type*} [CommRing A] [Algebra ℚ A]
    [Field E] [Algebra ℚ E] (eA : A ≃ₐ[ℚ] ℚ × ℚ)
    (σ : Gal(E/ℚ)) (P : A →ₐ[ℚ] E) : σ.toAlgHom.comp P = P := by
    have he := splitPair_points (P.comp eA.symm.toAlgHom)
    apply AlgHom.ext
    intro b
    have hb : P b = (P.comp eA.symm.toAlgHom) (eA b) := by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rw [AlgHom.comp_apply, hb, AlgEquiv.coe_toAlgHom]
    rcases he with h | h
    · rw [h, AlgHom.comp_apply, Algebra.ofId_apply, σ.commutes]
    · rw [h, AlgHom.comp_apply, Algebra.ofId_apply, σ.commutes]


private theorem twoGenericFiber {g : Ground ℚ ℚ} (c : CoherentGenerators g)
    (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(2 : 𝓞 ℚ)})
    (hmax : I.val.IsMaximal) (hc : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) :
    Nonempty (SignedGenericFiber c I ∅ (ℚ ⊗[𝓞 ℚ] AdjoinRoot (twoPolynomial (𝓞 ℚ)))
      (AlgebraicClosure ℚ)) := by
  classical
  let E := AlgebraicClosure ℚ
  let A := ℚ ⊗[𝓞 ℚ] AdjoinRoot (twoPolynomial (𝓞 ℚ))
  obtain ⟨e⟩ := twoPolynomial_split ℚ
  let eA : A ≃ₐ[ℚ] ℚ × ℚ :=
    (AdjoinRoot.algebraTensorAlgEquiv ℚ _).trans (by
      rw [twoPolynomial_baseChange]
      exact e)
  let pair : (ℚ × ℚ) ≃ₐ[ℚ] (Bool → ℚ) :=
    { toFun := fun x b ↦ if b then x.1 else x.2
      invFun := fun f ↦ (f true, f false)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun b ↦ by cases b <;> rfl
      map_mul' := fun _ _ ↦ funext fun b ↦ by cases b <;> rfl
      map_add' := fun _ _ ↦ funext fun b ↦ by cases b <;> rfl
      map_smul' := fun _ _ ↦ funext fun b ↦ by cases b <;> rfl }
  have hEt : Algebra.Etale ℚ A := Algebra.Etale.of_equiv (eA.trans pair).symm
  have hFin : Module.Finite ℚ A := Module.Finite.of_surjective eA.symm.toLinearMap eA.symm.surjective
  let V := 𝓞 ℚ ⧸ I.val
  let eV := twoResidueEquiv I hI
  let eQ : Quotient (signedOrbitRel I ∅) ≃ V :=
    Equiv.ofBijective (Quotient.lift Prod.fst (fun x y ↦ (twoSignedOrbitRel I hI x y).mp)) ⟨by
      intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y => exact fun h ↦ Quotient.sound ((twoSignedOrbitRel I hI x y).mpr h),
      fun x ↦ ⟨Quotient.mk _ (x, 1), rfl⟩⟩
  let eB : Bool ≃ ZMod 2 := by
    let e : Bool ≃ Fin 2 := finTwoEquiv.symm
    exact e.trans (ZMod.finEquiv 2).toEquiv
  let label := ((AlgEquiv.arrowCongr eA (AlgEquiv.refl : E ≃ₐ[ℚ] E)).trans
    (splitPair_pointEquiv ℚ E).symm).trans (eB.trans (eV.symm.toEquiv.trans eQ.symm))
  refine ⟨⟨hFin, hEt, label, ?_⟩⟩
  intro v hv w hw W hW hover σ hσ ξ hξ z hz P x s hx
  rw [splitPair_point_fixed eA σ P, hx]
  apply Quotient.sound
  apply (twoSignedOrbitRel I hI _ _).mpr
  simp only [twoNormParameter_mod I hI hmax c hc v hv ξ hξ, one_mul]

private theorem rationalIdealHom_eq_scalar {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (M.idealHom (primeIdeal v)).toPowerSeries = (M.action.act (c.pi v)).toPowerSeries := by
  apply PowerSeries.map_injective _ RingOfIntegers.coe_injective
  rw [M.idealHom_map, M.action_map, isogenySeries, scalarSeries]
  have hσ : g.sigma (primeIdeal v) = 1 := Subsingleton.elim _ _
  have htwist : (idealLog c).map (g.sigma (primeIdeal v)).toRingHom = idealLog c := by
    rw [hσ]
    exact congrFun (show (PowerSeries.map (RingHom.id ℚ) : PowerSeries ℚ → PowerSeries ℚ) = id
      from PowerSeries.map_id) _
  dsimp only
  have hπ : idealPrincipalizer c (primeIdeal v) = c.pi v :=
    (RingOfIntegers.coe_injective (K := ℚ)) (by
      rw [← idealHom_linear_all M, M.primeHom_linear])
  rw [hπ]
  have hInv (f : PowerSeries ℚ) (h : f = idealLog c) (hu : IsUnit (coeff 1 f)) :
      f.substInvOfIsUnit hu = (idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one) := by
    subst f
    rfl
  rw [hInv _ htwist]

private theorem twoPolynomial_preparation {B : Type*} [CommRing B] [IsLocalRing B]
    (h : (2 : B) ∈ IsLocalRing.maximalIdeal B) :
    (2 * X - X ^ 2 : PowerSeries B).IsWeierstrassFactorization (twoPolynomial B) (-1) := by
  have hX : (Polynomial.X : Polynomial B).IsDistinguishedAt (IsLocalRing.maximalIdeal B) := by
    refine ⟨⟨?_⟩, Polynomial.monic_X⟩
    intro n hn
    rw [Polynomial.natDegree_X] at hn
    rw [show n = 0 by omega, Polynomial.coeff_X_zero]
    exact (IsLocalRing.maximalIdeal B).zero_mem
  have hsub : (Polynomial.X - Polynomial.C (2 : B)).IsDistinguishedAt (IsLocalRing.maximalIdeal B) := by
    refine ⟨⟨?_⟩, Polynomial.monic_X_sub_C _⟩
    intro n hn
    rw [Polynomial.natDegree_X_sub_C] at hn
    rw [show n = 0 by omega, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub]
    exact (IsLocalRing.maximalIdeal B).neg_mem h
  refine ⟨by simpa only [twoPolynomial, map_ofNat] using hX.mul hsub, isUnit_one.neg, ?_⟩
  have htwo : ((2 : Polynomial B) : PowerSeries B) = 2 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  simp only [twoPolynomial, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, htwo]
  ring

private theorem twoDivision_scalar_trivial {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {v : HeightOneSpectrum (𝓞 ℚ)} (M : IntegralModel c) (s : LocalGround g v v)
    (hpi : c.pi v = 2) (e : (𝓞 ℚ)ˣ) (a : PowerSeries (v.adicCompletionIntegers ℚ)) :
    let B : Type := v.adicCompletionIntegers ℚ
    let proj := Ideal.Quotient.mk (M.divisionIdeal s 1)
    let scalar := (M.action.act (e : 𝓞 ℚ)).toPowerSeries.map (algebraMap (𝓞 ℚ) B)
    proj (a.subst scalar) = proj a := by
  let B : Type := v.adicCompletionIntegers ℚ
  let D := PowerSeries B ⧸ M.divisionIdeal s 1
  let proj : PowerSeries B →ₐ[B] D := Ideal.Quotient.mkₐ _ _
  let f := algebraMap (𝓞 ℚ) B
  let φ := M.divisionSeries s 1
  have hφ : (M.action.act 2).toPowerSeries.map f = φ := by
    dsimp only [φ, IntegralModel.divisionSeries]
    rw [show (↑(1 : ℕ+) : ℕ) = 1 from rfl, pow_one, rationalIdealHom_eq_scalar, hpi]
  have hz : proj φ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton φ))
  have hr : φ.map (IsLocalRing.residue B) ≠ 0 := by
    rw [M.divisionSeries_reduction s 1]
    exact pow_ne_zero _ X_ne_zero
  rcases rationalUnit_cases e with rfl | rfl
  · dsimp only
    rw [Units.val_one, M.action.act_one, FormalGroupHom.id_toPowerSeries, PowerSeries.map_X,
      PowerSeries.X_subst]
  · let u := (M.action.act (-1 : 𝓞 ℚ)).toPowerSeries.map f
    have h₀ : u.constantCoeff = 0 := by
      rw [show u = _ from rfl, constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
    have hcomm : φ.subst u = u.subst φ := by
      have h := congrArg (PowerSeries.map f) (show
          (M.action.act (2 * -1 : 𝓞 ℚ)).toPowerSeries =
            (M.action.act (-1 * 2 : 𝓞 ℚ)).toPowerSeries by rw [mul_comm])
      rw [M.action.act_mul_toPowerSeries, M.action.act_mul_toPowerSeries,
        map_subst_series _ _ _ (M.action.act _).zero_constantCoeff,
        map_subst_series _ _ _ (M.action.act _).zero_constantCoeff, hφ] at h
      exact h
    have hkill : proj (φ.subst u) = 0 := by
      obtain ⟨b, hb⟩ := X_dvd_iff.mpr h₀
      have hφ₀ : φ.constantCoeff = 0 := by
        rw [← hφ, constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
      let hsub : HasSubst φ := .of_constantCoeff_zero' hφ₀
      rw [hcomm, hb, subst_mul hsub, subst_X hsub, map_mul, hz, zero_mul]
    have he : proj u = proj X := by
      obtain ⟨b, _, hb⟩ := M.action.exists_act_sub_act_eq_mul 1 (-1)
      rw [M.action.act_one, FormalGroupHom.id_toPowerSeries, (by ring : (1 : 𝓞 ℚ) - -1 = 2)] at hb
      have hh := congrArg (PowerSeries.map f) hb
      rw [map_sub, PowerSeries.map_X, map_mul, hφ] at hh
      have hh' := congrArg proj hh
      rw [map_sub, map_mul, hz, zero_mul, sub_eq_zero] at hh'
      exact hh'.symm
    have hmap := points_ext_of_weierstrass hr
      (P := proj.comp (substAlgHom (.of_constantCoeff_zero' h₀))) (Q := proj)
      ((point_comp_subst _ h₀ φ).trans hkill) hz
      ((point_comp_subst _ h₀ X).trans (by rw [subst_X (.of_constantCoeff_zero' h₀), he]))
    exact (point_comp_subst _ h₀ a).symm.trans (DFunLike.congr_fun hmap a)

private theorem twoCompletedOrder {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {v : HeightOneSpectrum (𝓞 ℚ)} (M : IntegralModel c) (s : LocalGround g v v)
    (hv : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)}) (hpi : c.pi v = 2)
    (hφ : M.divisionSeries s 1 = 2 * X - X ^ 2) :
    IsCompletedOrbitOrder (primeIdeal v) ∅ M s 1 1 (AdjoinRoot (twoPolynomial (𝓞 ℚ))) := by
  let B : Type := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField B
  let kbar := AlgebraicClosure k
  let : Algebra B kbar := ((algebraMap k kbar).comp (IsLocalRing.residue B)).toAlgebra
  let D := PowerSeries B ⧸ M.divisionIdeal s 1
  let A := AdjoinRoot (twoPolynomial (𝓞 ℚ))
  have htwo : (2 : B) ∈ IsLocalRing.maximalIdeal B := by
    apply (IsLocalRing.mem_maximalIdeal (2 : B)).mpr
    intro he
    have hn := (v.isUnit_algebraMap_adicCompletionIntegers_iff (2 : 𝓞 ℚ)).mp
      (by simpa only [map_ofNat] using he)
    exact hn (hv ▸ Ideal.subset_span (Set.mem_singleton (2 : 𝓞 ℚ)))
  have hW : (M.divisionSeries s 1).IsWeierstrassFactorization (twoPolynomial B) (-1) :=
    hφ.symm ▸ twoPolynomial_preparation htwo
  let eD : AdjoinRoot (twoPolynomial B) ≃ₐ[B] D := hW.algEquivQuotient
  let eA : (B ⊗[𝓞 ℚ] A) ≃ₐ[B] AdjoinRoot (twoPolynomial B) :=
    (AdjoinRoot.algebraTensorAlgEquiv B _).trans (by rw [twoPolynomial_baseChange])
  let j := ((eA.trans eD).trans (Algebra.TensorProduct.rid B B D).symm).toAlgHom
  have h₁ : ¬ v.asIdeal ∣ (1 : (Ideal (𝓞 ℚ))⁰).val := by
    intro h
    have hh : (1 : Ideal (𝓞 ℚ)) ≤ v.asIdeal := Ideal.dvd_iff_le.mp h
    exact v.isPrime.ne_top (top_le_iff.mp ((Ideal.one_eq_top (R := 𝓞 ℚ)) ▸ hh))
  have hres : Subsingleton (𝓞 ℚ ⧸ (1 : (Ideal (𝓞 ℚ))⁰).val) :=
    Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  have hpoint : Subsingleton (B →ₐ[B] kbar) := ⟨fun P Q ↦ AlgHom.ext fun x ↦
    (P.commutes x).trans (Q.commutes x).symm⟩
  let label : (B →ₐ[B] kbar) ≃ ((𝓞 ℚ ⧸ (1 : (Ideal (𝓞 ℚ))⁰).val) ×
      ((∅ : Set {τ : InfinitePlace ℚ // τ.IsReal}) → SignTypeˣ)) :=
    ⟨fun _ ↦ (0, 1), fun _ ↦ Algebra.ofId B kbar, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  refine ⟨by rw [show (↑(1 : ℕ+) : ℕ) = 1 from rfl, pow_one, mul_one], h₁,
    B, inferInstance, inferInstance, inferInstance, inferInstance, label, 1, 1, ?_, ?_, ?_, ?_⟩
  · intros
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · intros
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · intro e a b
    exact congrArg (· ⊗ₜ[B] b) (twoDivision_scalar_trivial M s hpi e a).symm
  · refine ⟨j, ((eA.trans eD).trans (Algebra.TensorProduct.rid B B D).symm).injective, fun y ↦ ?_⟩
    exact iff_of_true (((eA.trans eD).trans (Algebra.TensorProduct.rid B B D).symm).surjective y)
      (fun _ ↦ rfl)

private theorem rationalTwo_primitive_unique {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {v : HeightOneSpectrum (𝓞 ℚ)} (M : IntegralModel c) (s : LocalGround g v v)
    (hφ : M.divisionSeries s 1 = 2 * X - X ^ 2)
    (places : DivisionPlaces ℚ (primeIdeal v) ∅) :
    Subsingleton (PrimitiveDivisionTuple M places) := by
  let I := primeIdeal v
  have hbase (a : 𝓞 ℚ) : algebraMap (𝓞 ℚ) (𝓞 ℚ) a = a :=
    RingOfIntegers.coe_injective (K := ℚ) rfl
  have hr (u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ I.val}) :
      u.val = v := by
    have he : v.asIdeal ≤ u.val.asIdeal := Ideal.dvd_iff_le.mp u.property
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.val.isPrime.ne_top he).symm
  have hw (u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ I.val}) :
      places.above u = v := by
    have hover : u.val.asIdeal = Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 ℚ)) (places.above u).asIdeal :=
      (Ideal.liesOver_iff _ _).mp (places.liesOver u)
    have hf : algebraMap (𝓞 ℚ) (𝓞 ℚ) = RingHom.id _ := RingHom.ext hbase
    rw [hf, Ideal.comap_id, hr u] at hover
    exact HeightOneSpectrum.ext hover.symm
  have hm (u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ I.val}) :
      multiplicity u.val.asIdeal I.val = 1 := by
    rw [hr u]
    exact multiplicity_self (Ideal.finiteMultiplicity v.isPrime.ne_top v.ne_bot)
  have htwist {w : HeightOneSpectrum (𝓞 ℚ)} (γ : Gal(ℚ/ℚ)) :
      localTwist (w := w) γ = algebraMap (𝓞 ℚ) (w.adicCompletionIntegers ℚ) := by
    have hγ : γ = 1 := Subsingleton.elim _ _
    rw [hγ]
    apply RingHom.ext
    intro a
    exact congrArg (algebraMap (𝓞 ℚ) (w.adicCompletionIntegers ℚ))
      (RingOfIntegers.coe_injective (K := ℚ) rfl)
  have hpoly (w : HeightOneSpectrum (𝓞 ℚ)) (he : w = v) (γ : Gal(ℚ/ℚ)) :
      localIdeal M (w := w) γ (primeIdeal v) = 2 * X - X ^ 2 := by
    subst w
    rw [localIdeal, htwist]
    have h := hφ
    rw [IntegralModel.divisionSeries, show (↑(1 : ℕ+) : ℕ) = 1 from rfl, pow_one] at h
    exact h
  have hpoint (P : PrimitiveDivisionTuple M places)
      (u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ I.val}) :
      P.point u X = 2 := by
    have he : P.point u (localIdeal M (w := places.above u) P.component
        (primeIdeal u.val ^ multiplicity u.val.asIdeal I.val)) = 0 := (P.exactOrder u).1
    rw [hm u, pow_one, hr u, hpoly (places.above u) (hw u)] at he
    have he' : P.point u (localIdeal M (w := places.above u) P.component
        (primeIdeal u.val ^ (multiplicity u.val.asIdeal I.val - 1))) ≠ 0 :=
      (P.exactOrder u).2
    rw [hm u, Nat.sub_self, pow_zero, localIdeal, idealHom_unit_series, PowerSeries.map_X] at he'
    rw [map_sub, map_mul, map_ofNat, map_pow] at he
    have hp : P.point u X * (2 - P.point u X) = 0 := by linear_combination he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left he')).symm
  exact ⟨fun P Q ↦ primitiveTuple_ext M places (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (fun u ↦ (hpoint P u).trans (hpoint Q u).symm)⟩

private theorem rationalTwo_rayWitness {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {v : HeightOneSpectrum (𝓞 ℚ)} (M : IntegralModel c) (s : LocalGround g v v)
    (hv : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)})
    (hφ : M.divisionSeries s 1 = 2 * X - X ^ 2) :
    ∃ (places : DivisionPlaces ℚ (primeIdeal v) ∅) (P : PrimitiveDivisionTuple M places)
      (T : FormalRayAction M places) (a : (Ideal (𝓞 ℚ))⁰),
      Nat.card T.Orbit = 1 ∧ a.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      FractionalIdeal.mk0 ℚ a ∈ idealsPrimeToLevel (primeIdeal v) ∧
      IsRayPrincipal (primeIdeal v) ∅ (FractionalIdeal.mk0 ℚ a) ∧
      FormalOrbitTransport M places a P P := by
  obtain ⟨places⟩ := divisionPlaces_nonempty g (primeIdeal v) ∅
  obtain ⟨P, _⟩ := primitiveDivisionTuple_exists M places 1
  obtain ⟨T⟩ := formalRayAction_nonempty M places
  let a : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(3 : 𝓞 ℚ)}, mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun h ↦ (OfNat.ofNat_ne_zero 3) (Ideal.span_singleton_eq_bot.mp h))⟩
  have ha : IsCoprime a.val (primeIdeal v).val := by
    rw [show (primeIdeal v).val = v.asIdeal from rfl, hv]
    exact Ideal.isCoprime_iff_exists.mpr ⟨3, Ideal.subset_span (Set.mem_singleton _), -2,
      (Ideal.span {(2 : 𝓞 ℚ)}).neg_mem (Ideal.subset_span (Set.mem_singleton _)), by ring⟩
  have hm : FractionalIdeal.mk0 ℚ a ∈ idealsPrimeToLevel (primeIdeal v) :=
    Subgroup.subset_closure ⟨a, ha, rfl⟩
  have : Subsingleton (PrimitiveDivisionTuple M places) := rationalTwo_primitive_unique M s hφ places
  have : Subsingleton T.Orbit := T.surjective.subsingleton
  let : Unique T.Orbit := ⟨⟨T.classOf P⟩, fun _ ↦ Subsingleton.elim _ _⟩
  refine ⟨places, P, T, a, Nat.card_unique, rfl, hm, ?_,
    (T.acts a ha P P).mp (Subsingleton.elim _ _)⟩
  let z : ℚˣ := Units.mk0 3 (by decide)
  refine ⟨z, ?_, fun _ h ↦ h.elim, 3, 1, one_ne_zero, ?_, ?_, ?_⟩
  · apply Units.ext
    rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0]
    exact (FractionalIdeal.coeIdeal_span_singleton (S := (𝓞 ℚ)⁰) (P := ℚ) (3 : 𝓞 ℚ)).symm
  · rw [map_one]
    exact isUnit_one
  · rw [show ((1 : 𝓞 ℚ) : ℚ) = 1 from rfl, mul_one]
    rfl
  · rw [show (primeIdeal v).val = v.asIdeal from rfl, hv]
    exact (by ring : (3 : 𝓞 ℚ) - 1 = 2) ▸ Ideal.subset_span (Set.mem_singleton _)

end RationalWitnessProof

section ThreeWitnessProof

local notation "f3" => (Polynomial.X ^ 3 - 1 : Polynomial ℚ)

private theorem exists_cubeRoot : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ 3 := by
  have := IsAlgClosed.exists_root (Polynomial.cyclotomic 3 (AlgebraicClosure ℚ)) (by
    rw [Polynomial.degree_cyclotomic]; decide)
  obtain ⟨x, hx⟩ := this
  exact ⟨x, (Polynomial.isRoot_cyclotomic_iff).mp hx⟩

private def threeEtalePair : StandardEtalePair ℚ where
  f := f3
  monic_f := by
    have : (Polynomial.X ^ 3 - 1 : Polynomial ℚ) = Polynomial.X ^ 3 - Polynomial.C 1 := by simp
    rw [this]; exact Polynomial.monic_X_pow_sub_C 1 (by decide)
  g := 1
  cond := ⟨Polynomial.C (1/3 : ℚ) * Polynomial.X, -1, 0, by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, pow_zero]
    have h : (Polynomial.C (1/3 : ℚ)) * Polynomial.C ((3 : ℕ) : ℚ) = 1 := by
      rw [← Polynomial.C_mul]; norm_num
    have h3 : (Polynomial.C ((3 : ℕ) : ℚ)) = (3 : Polynomial ℚ) := by
      rw [map_natCast]; norm_num
    rw [h3] at h ⊢
    linear_combination (Polynomial.X ^ 3) * h⟩

private theorem threeAlgebra_etale : Algebra.Etale ℚ (Polynomial ℚ ⧸ Ideal.span {f3}) := by
  let P := threeEtalePair
  have hX : P.HasMap (AdjoinRoot.root f3) := by
    refine ⟨?_, by simp [P, threeEtalePair]⟩
    exact AdjoinRoot.aeval_eq f3 ▸ (AdjoinRoot.mk_self)
  have hroot : Polynomial.eval₂ (Algebra.ofId ℚ P.Ring : ℚ →+* P.Ring) P.X f3 = 0 :=
    P.hasMap_X.1
  let e : P.Ring ≃ₐ[ℚ] AdjoinRoot f3 := AlgEquiv.ofAlgHom (P.lift _ hX)
    (AdjoinRoot.liftAlgHom f3 (Algebra.ofId ℚ P.Ring) P.X hroot)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, StandardEtalePair.lift_X, AlgHom.id_apply]))
    (P.hom_ext (by
      rw [AlgHom.comp_apply, StandardEtalePair.lift_X, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply]))
  exact Algebra.Etale.of_equiv e

private theorem threeAlgebra_finite : Module.Finite ℚ (Polynomial ℚ ⧸ Ideal.span {f3}) :=
  (AdjoinRoot.powerBasis (f := f3) (by
    intro h; have := congrArg (Polynomial.eval 0) h; simp at this)).finite


local notation "Ω" => AlgebraicClosure ℚ
local notation "A3" => AdjoinRoot f3

private theorem cubeRoot_pow_eq {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) {a b : ℕ} :
    ζ ^ a = ζ ^ b ↔ (a : ZMod 3) = (b : ZMod 3) := by
  rw [ZMod.natCast_eq_natCast_iff]
  conv_rhs => rw [hζ.eq_orderOf]
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, hζ.pow_eq_one⟩).pow_eq_pow_iff_modEq

private def cubePoint {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (k : ZMod 3) : A3 →ₐ[ℚ] Ω :=
  AdjoinRoot.liftAlgHom f3 (Algebra.ofId ℚ Ω) (ζ ^ k.val) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, ← pow_mul, mul_comm,
      pow_mul, hζ.pow_eq_one, one_pow, sub_self])

private theorem cubePoint_root {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (k : ZMod 3) :
    cubePoint hζ k (AdjoinRoot.root f3) = ζ ^ k.val :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem cubePoint_injective {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) :
    Function.Injective (cubePoint hζ) := by
  intro k l h
  have h' := DFunLike.congr_fun h (AdjoinRoot.root f3)
  rw [cubePoint_root, cubePoint_root, cubeRoot_pow_eq hζ, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val] at h'
  exact h'

private theorem cubePoint_surjective {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) :
    Function.Surjective (cubePoint hζ) := by
  intro P
  have h3 : P (AdjoinRoot.root f3) ^ 3 = 1 := by
    have h := congrArg P (AdjoinRoot.eval₂_root f3)
    rw [map_zero, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, map_sub,
      map_pow, map_one, sub_eq_zero] at h
    exact h
  obtain ⟨i, hi, hζi⟩ := hζ.eq_pow_of_pow_eq_one h3
  refine ⟨(i : ZMod 3), AdjoinRoot.algHom_ext ?_⟩
  rw [cubePoint_root, ZMod.val_natCast_of_lt hi, hζi]

private theorem cubePoint_galois {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (σ : Ω ≃ₐ[ℚ] Ω) (N : ℕ)
    (hσ : σ ζ = ζ ^ N) (k : ZMod 3) :
    σ.toAlgHom.comp (cubePoint hζ k) = cubePoint hζ ((N : ZMod 3) * k) := by
  have hσ' : σ.toAlgHom ζ = ζ ^ N := hσ
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, cubePoint_root, cubePoint_root, map_pow, hσ', ← pow_mul, cubeRoot_pow_eq hζ, ZMod.natCast_zmod_val,
    Nat.cast_mul, ZMod.natCast_zmod_val]


private theorem cubeRoot_frobenius {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (σ : Ω ≃ₐ[ℚ] Ω)
    (W : Ideal (𝓞 Ω)) (v : HeightOneSpectrum (𝓞 ℚ))
    (hσ : (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt W)
    (hW : W.under (𝓞 ℚ) = v.asIdeal) (h3 : (3 : 𝓞 ℚ) ∉ v.asIdeal) :
    σ ζ = ζ ^ v.asIdeal.absNorm := by
  set N := v.asIdeal.absNorm with hN
  let y : 𝓞 Ω := ⟨ζ, hζ.isIntegral (by decide)⟩
  have hy3 : y ^ 3 = 1 := RingOfIntegers.coe_injective (by
    rw [map_pow, map_one]; exact hζ.pow_eq_one)
  have hsum : 1 + y + y ^ 2 = 0 := RingOfIntegers.coe_injective (by
    have h := hζ.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
    rw [map_add, map_add, map_one, map_pow, map_zero]
    exact h)
  have hσ3 : (σ ζ) ^ 3 = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, hi, hζi⟩ := hζ.eq_pow_of_pow_eq_one hσ3
  have hmapy : (RingOfIntegers.mapAlgEquiv σ).toAlgHom y = y ^ i :=
    RingOfIntegers.coe_injective (by rw [map_pow]; exact hζi.symm)
  have hcard : Nat.card (𝓞 ℚ ⧸ W.under (𝓞 ℚ)) = N := by
    rw [hW, hN, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hmem := hσ y
  rw [hmapy, hcard] at hmem
  have hpowN : y ^ N = y ^ (N % 3) := by
    conv_lhs => rw [← Nat.mod_add_div N 3, pow_add, pow_mul, hy3, one_pow, mul_one]
  rw [hpowN] at hmem
  rw [← hζi, cubeRoot_pow_eq hζ, ← Nat.mod_add_div N 3, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero]
  have hj : N % 3 < 3 := Nat.mod_lt _ (by decide)
  by_contra hne
  apply h3
  have h3W : (3 : 𝓞 Ω) ∈ W := by
    generalize N % 3 = j at hmem hj hne
    interval_cases i <;> interval_cases j
    all_goals try exact absurd rfl hne
    · exact (by linear_combination (y - 2) * hsum : (y ^ 0 - y ^ 1) * (1 - y ^ 2) = 3) ▸
        W.mul_mem_right _ hmem
    · exact (by linear_combination (y - 2) * hsum : (y ^ 0 - y ^ 2) * (1 - y) = 3) ▸
        W.mul_mem_right _ hmem
    · exact (by linear_combination (y - 2) * hsum : (y ^ 1 - y ^ 0) * (y ^ 2 - 1) = 3) ▸
        W.mul_mem_right _ hmem
    · exact (by linear_combination (y ^ 4 - 2 * y ^ 3 + 3 * y - 3) * hsum :
        (y ^ 1 - y ^ 2) * (y ^ 2 * (1 - y ^ 2)) = 3) ▸ W.mul_mem_right _ hmem
    · exact (by linear_combination (y - 2) * hsum : (y ^ 2 - y ^ 0) * (y - 1) = 3) ▸
        W.mul_mem_right _ hmem
    · exact (by linear_combination (y ^ 4 - 2 * y ^ 3 + 3 * y - 3) * hsum :
        (y ^ 2 - y ^ 1) * (-(y ^ 2 * (1 - y ^ 2))) = 3) ▸ W.mul_mem_right _ hmem
  rw [← hW, Ideal.mem_comap, map_ofNat]
  exact h3W


private def threeResidueEquiv (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    (𝓞 ℚ ⧸ I.val) ≃+* ZMod 3 :=
  (Ideal.quotientEquiv I.val (Ideal.span {(3 : ℤ)}) Rat.ringOfIntegersEquiv
    (by rw [hI, Ideal.map_span, Set.image_singleton, map_ofNat])).trans
    (Int.quotientSpanNatEquivZMod 3)

private theorem threeResidueEquiv_natCast (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)})
    (n : ℕ) : threeResidueEquiv I hI (Ideal.Quotient.mk I.val (n : 𝓞 ℚ)) = (n : ZMod 3) :=
  map_natCast ((threeResidueEquiv I hI).toRingHom.comp (Ideal.Quotient.mk I.val)) n

private def realPlaceRat : {τ : InfinitePlace ℚ // τ.IsReal} :=
  ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩

private theorem rat_embedding (τ : {τ : InfinitePlace ℚ // τ.IsReal}) (z : ℚ) :
    InfinitePlace.embedding_of_isReal τ.property z = (z : ℝ) := eq_ratCast _ z

local notation "S3" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})

private theorem univSigns_ext {s t : S3 → SignTypeˣ}
    (h : s ⟨realPlaceRat, trivial⟩ = t ⟨realPlaceRat, trivial⟩) : s = t := by
  funext τ
  rw [Subsingleton.elim τ ⟨realPlaceRat, trivial⟩]
  exact h

private def threeSign (s : S3 → SignTypeˣ) : ZMod 3 :=
  ((s ⟨realPlaceRat, trivial⟩ : SignType) : ZMod 3)

private theorem signTypeUnit_cases (u : SignTypeˣ) : u = 1 ∨ u = -1 := by
  rcases h : (u : SignType) with _ | _ | _
  · exact absurd h u.ne_zero
  · exact Or.inr (Units.ext h)
  · exact Or.inl (Units.ext h)

private theorem modulusSigns_rat (z : ℚˣ) (τ : S3) :
    ((modulusSigns S3 z τ : SignTypeˣ) : SignType) = SignType.sign ((z : ℚ) : ℝ) := by
  simp only [modulusSigns, MonoidHom.pi_apply, Units.coe_map, MonoidHom.coe_comp,
    Function.comp_apply]
  exact congrArg SignType.sign (rat_embedding τ.val z)

private theorem threeUnitHom_neg_one (I : (Ideal (𝓞 ℚ))⁰) :
    ((signedUnitHom I S3 (-1)).1 : 𝓞 ℚ ⧸ I.val) = -1 ∧ (signedUnitHom I S3 (-1)).2 = -1 := by
  refine ⟨?_, ?_⟩
  · simp only [signedUnitHom, MonoidHom.prod_apply, Units.coe_map, Units.val_neg, Units.val_one]
    show Ideal.Quotient.mk I.val (-1) = -1
    rw [map_neg, map_one]
  · funext τ
    apply Units.ext
    simp only [signedUnitHom, MonoidHom.prod_apply, MonoidHom.coe_comp, Function.comp_apply]
    rw [modulusSigns_rat]
    simp only [Units.coe_map, Units.val_neg, Units.val_one, Pi.neg_apply, Pi.one_apply]
    show SignType.sign (((algebraMap (𝓞 ℚ) ℚ (-1) : ℚ)) : ℝ) = -1
    rw [map_neg, map_one, Rat.cast_neg, Rat.cast_one, sign_neg (by norm_num : (-1 : ℝ) < 0)]


private theorem threeSign_one : threeSign (1 : S3 → SignTypeˣ) = 1 := by
  simp only [threeSign, Pi.one_apply, Units.val_one, SignType.coe_one]

private theorem threeSign_mul (s t : S3 → SignTypeˣ) :
    threeSign (s * t) = threeSign s * threeSign t := by
  simp only [threeSign, Pi.mul_apply, Units.val_mul, SignType.coe_mul]

private theorem threeSign_neg_one : threeSign (-1 : S3 → SignTypeˣ) = -1 := by
  simp only [threeSign, Pi.neg_apply, Pi.one_apply, Units.val_neg, Units.val_one,
    SignType.coe_neg, SignType.coe_one]

private theorem threeSign_cases (s : S3 → SignTypeˣ) :
    (s = 1 ∧ threeSign s = 1) ∨ (s = -1 ∧ threeSign s = -1) := by
  rcases signTypeUnit_cases (s ⟨realPlaceRat, trivial⟩) with h | h
  · have hs : s = 1 := univSigns_ext h
    exact Or.inl ⟨hs, hs ▸ threeSign_one⟩
  · have hs : s = -1 := univSigns_ext h
    exact Or.inr ⟨hs, hs ▸ threeSign_neg_one⟩

private def threeOrbitIndex (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    Quotient (signedOrbitRel I S3) → ZMod 3 :=
  Quotient.lift (fun x ↦ threeResidueEquiv I hI x.1 * threeSign x.2) (by
    intro x y hxy
    obtain ⟨e, he⟩ := (signedOrbitRel_iff I S3 x y).mp hxy
    subst he
    rcases rationalUnit_cases e with rfl | rfl
    · simp only [map_one, Prod.fst_one, Prod.snd_one, Units.val_one, one_mul]
    · obtain ⟨h1, h2⟩ := threeUnitHom_neg_one I
      show _ = threeResidueEquiv I hI (_ * x.1) * threeSign (_ * x.2)
      rw [h1, h2, threeSign_mul, threeSign_neg_one, neg_one_mul, map_neg]
      ring)

private theorem threeOrbitIndex_mk (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)})
    (x : (𝓞 ℚ ⧸ I.val) × (S3 → SignTypeˣ)) :
    threeOrbitIndex I hI (Quotient.mk _ x) = threeResidueEquiv I hI x.1 * threeSign x.2 := rfl

private theorem threeOrbitIndex_bijective (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) : Function.Bijective (threeOrbitIndex I hI) := by
  let e := threeResidueEquiv I hI
  refine ⟨fun q q' h ↦ ?_, fun k ↦ ⟨Quotient.mk _ (e.symm k, 1), ?_⟩⟩
  · induction q using Quotient.inductionOn with
    | _ x =>
    induction q' using Quotient.inductionOn with
    | _ y =>
    rw [threeOrbitIndex_mk, threeOrbitIndex_mk] at h
    apply Quotient.sound
    apply (signedOrbitRel_iff I S3 x y).mpr
    obtain ⟨h1, h2⟩ := threeUnitHom_neg_one I
    rcases threeSign_cases x.2 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
      rcases threeSign_cases y.2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
      rw [hx', hy'] at h
    · refine ⟨1, Prod.ext ?_ ?_⟩
      · simpa only [map_one, Prod.fst_one, Units.val_one, one_mul, mul_one] using
          e.injective (by simpa only [mul_one] using h)
      · simp only [map_one, Prod.snd_one, one_mul, hx, hy]
    · refine ⟨-1, Prod.ext ?_ ?_⟩
      · rw [h1]
        apply e.injective
        rw [neg_one_mul, map_neg]
        linear_combination -h
      · rw [h2, hx, hy, mul_one]
    · refine ⟨-1, Prod.ext ?_ ?_⟩
      · rw [h1]
        apply e.injective
        rw [neg_one_mul, map_neg]
        linear_combination h
      · rw [h2, hx, hy, neg_one_mul, neg_neg]
    · refine ⟨1, Prod.ext ?_ ?_⟩
      · simpa only [map_one, Prod.fst_one, Units.val_one, one_mul] using
          e.injective (by linear_combination -h)
      · simp only [map_one, Prod.snd_one, one_mul, hx, hy]
  · rw [threeOrbitIndex_mk, RingEquiv.apply_symm_apply, threeSign_one, mul_one]


private def threeLabel {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) : (A3 →ₐ[ℚ] Ω) ≃ Quotient (signedOrbitRel I S3) :=
  (Equiv.ofBijective _ ((show Function.Bijective (cubePoint hζ) from
    ⟨cubePoint_injective hζ, cubePoint_surjective hζ⟩).comp (threeOrbitIndex_bijective I hI))).symm

private theorem threeLabel_symm_apply {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) (q : Quotient (signedOrbitRel I S3)) :
    (threeLabel hζ I hI).symm q = cubePoint hζ (threeOrbitIndex I hI q) := rfl

private theorem threeLabel_apply_eq_iff {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3)
    (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) (P : A3 →ₐ[ℚ] Ω)
    (q : Quotient (signedOrbitRel I S3)) :
    threeLabel hζ I hI P = q ↔ P = cubePoint hζ (threeOrbitIndex I hI q) :=
  Equiv.symm_apply_eq _

private theorem threeGenericFiber {g : Ground ℚ ℚ} (c : CoherentGenerators g)
    (hc : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (hn : ∀ v, normParameter g v ⟨c.pi v, c.generates v⟩ = c.pi v)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    ∃ X : SignedGenericFiber c I S3 A3 Ω, X.label = threeLabel hζ I hI := by
  have halg (a : 𝓞 ℚ) :
      @algebraMap (𝓞 ℚ) (𝓞 ℚ) _ _ (NumberField.inst_ringOfIntegersAlgebra ℚ ℚ) a = a :=
    RingOfIntegers.coe_injective (K := ℚ) rfl
  refine ⟨⟨threeAlgebra_finite, threeAlgebra_etale, threeLabel hζ I hI, ?_⟩, rfl⟩
  intro v hv w hw W hW hover σ hσ ξ hξ z hz P x s hx
  have hξ' : ξ = (v.asIdeal.absNorm : 𝓞 ℚ) := by rw [halg, hn, hc] at hξ; exact hξ
  have hwv : w.asIdeal = v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).mp hw
    ext a
    rw [h, Ideal.under_def, Ideal.mem_comap]
    exact Iff.rfl
  have hWv : W.under (𝓞 ℚ) = v.asIdeal := by
    rw [← hwv]
    exact ((Ideal.liesOver_iff _ _).mp hover).symm
  have h3 : (3 : 𝓞 ℚ) ∉ v.asIdeal := by
    intro h
    apply hv
    rw [hI]
    exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  have hfrob := cubeRoot_frobenius hζ σ W v hσ hWv h3
  have hN : (0 : ℝ) < ((z : ℚ) : ℝ) := by
    rw [hz, hξ']
    have hne : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
    have : ((((v.asIdeal.absNorm : ℕ) : 𝓞 ℚ) : ℚ) : ℝ) = (v.asIdeal.absNorm : ℝ) := by
      push_cast; rfl
    rw [this]
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hzs : threeSign (modulusSigns S3 z) = 1 := by
    rw [threeSign, modulusSigns_rat, sign_pos hN, SignType.coe_one]
  rw [threeLabel_apply_eq_iff] at hx
  rw [threeLabel_apply_eq_iff, threeOrbitIndex_mk]
  rw [hx, threeOrbitIndex_mk, cubePoint_galois hζ σ _ hfrob, map_mul, hξ',
    threeResidueEquiv_natCast, threeSign_mul, hzs, one_mul, mul_assoc]


private theorem cubePoint_mk {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (k : ZMod 3) (p : Polynomial ℚ) :
    cubePoint hζ k (AdjoinRoot.mk f3 p) = Polynomial.aeval (ζ ^ k.val) p :=
  AdjoinRoot.liftAlgHom_mk _ _ _ _ _

private theorem cubePoint_pointField_le {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) (k : ZMod 3) :
    pointField (cubePoint hζ k) ≤ IntermediateField.adjoin ℚ {ζ} := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨a, rfl⟩
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    rw [cubePoint_mk]
    have hmem : ζ ^ k.val ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra :=
      pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) _
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem))
      (Polynomial.aeval_mem_adjoin_singleton ℚ (ζ ^ k.val))

private theorem cubePoint_pointField {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) :
    pointField (cubePoint hζ 1) = IntermediateField.adjoin ℚ {ζ} := by
  refine le_antisymm (cubePoint_pointField_le hζ 1) ?_
  refine IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin _ _ ?_)
  exact ⟨AdjoinRoot.root f3, (cubePoint_root hζ 1).trans (pow_one ζ)⟩

private theorem cubeAllPointField {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) :
    allPointField ℚ A3 Ω = pointField (cubePoint hζ 1) := by
  refine le_antisymm (iSup_le fun P ↦ ?_) (le_iSup (fun P : A3 →ₐ[ℚ] Ω ↦ pointField P) _)
  obtain ⟨k, rfl⟩ := cubePoint_surjective hζ P
  rw [cubePoint_pointField]
  exact cubePoint_pointField_le hζ k

private theorem cubeField_finrank {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = 2 := by
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  rw [IsCyclotomicExtension.finrank (n := 3) _
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide)),
    Nat.totient_prime Nat.prime_three]


private theorem ratPrime_under (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.under ℤ = Ideal.span {((v.asIdeal.absNorm : ℕ) : ℤ)} := by
  have hbij : Function.Bijective (algebraMap ℤ (𝓞 ℚ)) := by
    have : algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
    rw [this]
    exact Rat.ringOfIntegersEquiv.symm.bijective
  have hmap : Ideal.map (algebraMap ℤ (𝓞 ℚ)) (Ideal.span {((v.asIdeal.absNorm : ℕ) : ℤ)}) =
      Ideal.span {((v.asIdeal.absNorm : ℕ) : 𝓞 ℚ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Ideal.under_def]
  conv_lhs => rw [rationalIdeal_span_norm v.asIdeal, ← hmap]
  exact Ideal.comap_map_of_bijective _ hbij

private theorem ratPrime_absNorm_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (v.asIdeal.absNorm).Prime := by
  have hP : (v.asIdeal.under ℤ).IsPrime := inferInstance
  rw [ratPrime_under] at hP
  have hne : ((v.asIdeal.absNorm : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  exact Nat.prime_iff_prime_int.mpr ((Ideal.span_singleton_prime hne).mp hP)

private theorem ratPrime_absNorm_ne_three (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∉ v.asIdeal) : ¬ v.asIdeal.absNorm ∣ 3 := by
  intro h
  have hp3 : v.asIdeal.absNorm = 3 :=
    (Nat.prime_dvd_prime_iff_eq (ratPrime_absNorm_prime v) Nat.prime_three).mp h
  have hspan := rationalIdeal_span_norm v.asIdeal
  rw [hp3, Nat.cast_ofNat] at hspan
  exact hv (hspan ▸ Ideal.mem_span_singleton_self _)

private theorem cyclotomicThree_split (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∉ v.asIdeal) :
    (v.asIdeal.primesOver (𝓞 K)).ncard = 2 ↔ (v.asIdeal.absNorm : ZMod 3) = 1 := by
  have h3 := ratPrime_absNorm_ne_three v hv
  have hsurj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
    have : algebraMap ℤ (𝓞 ℚ) = Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
    rw [this]
    exact Rat.ringOfIntegersEquiv.symm.surjective
  have hset : v.asIdeal.primesOver (𝓞 K) =
      (Ideal.span {((v.asIdeal.absNorm : ℕ) : ℤ)}).primesOver (𝓞 K) := by
    ext P
    simp only [Ideal.primesOver, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    rw [Ideal.liesOver_iff, Ideal.liesOver_iff, ← Ideal.under_under (A := ℤ) (B := 𝓞 ℚ),
      ← ratPrime_under]
    refine ⟨fun h ↦ by rw [← h], fun h ↦ Ideal.comap_injective_of_surjective _ hsurj ?_⟩
    rw [← Ideal.under_def, ← Ideal.under_def]
    exact h
  set p := v.asIdeal.absNorm with hp
  have : Fact p.Prime := ⟨ratPrime_absNorm_prime v⟩
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp Fact.out)
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K h3,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K h3, one_mul,
    IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide)),
    Nat.totient_prime Nat.prime_three, ← hset] at hfund
  have hfund' : (v.asIdeal.primesOver (𝓞 K)).ncard * orderOf (p : ZMod 3) = 2 := hfund
  clear hfund
  have hp0 : (p : ZMod 3) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp h ▸ dvd_refl 3)
  have hcases : ∀ u : ZMod 3, u ≠ 0 → u = 1 ∨ u = 2 := by decide
  generalize (p : ZMod 3) = u at hfund' hp0 ⊢
  rcases hcases u hp0 with rfl | rfl
  · rw [orderOf_one, mul_one] at hfund'
    exact ⟨fun _ ↦ rfl, fun _ ↦ hfund'⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime (by decide : (2 : ZMod 3) ^ 2 = 1) (by decide)] at hfund'
    constructor
    · intro h; omega
    · intro h; exact absurd h (by decide)


private theorem threeRayPrincipal (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)})
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (∃ a : 𝓞 ℚ, Ideal.span {a} = v.asIdeal ∧ a - 1 ∈ I.val ∧
      ∀ τ ∈ S3, 0 < InfinitePlace.embedding_of_isReal τ.property (a : ℚ)) ↔
      (v.asIdeal.absNorm : ZMod 3) = 1 := by
  set p := v.asIdeal.absNorm with hp
  have hvspan : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := rationalIdeal_span_norm v.asIdeal
  have hpos : (0 : ℝ) < (((p : 𝓞 ℚ) : ℚ) : ℝ) := by
    have : (((p : 𝓞 ℚ) : ℚ) : ℝ) = (p : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v))
  have hmod (a : 𝓞 ℚ) : a - 1 ∈ I.val ↔ threeResidueEquiv I hI (Ideal.Quotient.mk I.val a) = 1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero,
      ← (threeResidueEquiv I hI).injective.eq_iff, map_one]
  constructor
  · rintro ⟨a, ha, h1, hτ⟩
    rw [hvspan] at ha
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp ha)
    rcases rationalUnit_cases u with rfl | rfl
    · rw [Units.val_one, mul_one] at hu
      rw [hu, hmod, threeResidueEquiv_natCast] at h1
      exact h1
    · exfalso
      have ha' : a = -(p : 𝓞 ℚ) := by
        rw [← hu, Units.val_neg, Units.val_one, mul_neg, mul_one, neg_neg]
      have h := hτ realPlaceRat trivial
      rw [rat_embedding, ha'] at h
      have hneg : (((-(p : 𝓞 ℚ) : 𝓞 ℚ) : ℚ) : ℝ) = -(((p : 𝓞 ℚ) : ℚ) : ℝ) := by push_cast; rfl
      rw [hneg] at h
      linarith
  · intro h
    refine ⟨p, hvspan.symm, (hmod _).mpr (by rw [threeResidueEquiv_natCast]; exact h), ?_⟩
    intro τ _
    rw [rat_embedding]
    exact hpos

private theorem cubeField_isSignedRayField {ζ : Ω} (hζ : IsPrimitiveRoot ζ 3)
    (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    IsSignedRayField I S3 (IntermediateField.adjoin ℚ {ζ}) := by
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.numberField {3} ℚ _
  refine ⟨IsCyclotomicExtension.finiteDimensional {3} ℚ _,
    IsCyclotomicExtension.isAbelianGalois {3} ℚ _, ?_⟩
  intro v hv
  have h3 : (3 : 𝓞 ℚ) ∉ v.asIdeal := by
    intro h
    apply hv
    rw [hI]
    exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  rw [cubeField_finrank hζ, cyclotomicThree_split _ v h3]
  exact (threeRayPrincipal I hI v).symm


private theorem threeLevel_not_fixed {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)
    (hser : ∀ v, (M.idealHom (primeIdeal v)).toPowerSeries =
      1 - (1 - PowerSeries.X) ^ v.asIdeal.absNorm)
    (hunit : (M.idealHom 1).toPowerSeries = PowerSeries.X)
    (hact : (M.action.act 1).toPowerSeries = PowerSeries.X)
    (hprinc : ∀ J, idealPrincipalizer c J = (J.val.absNorm : 𝓞 ℚ))
    (v₃ v₂ : HeightOneSpectrum (𝓞 ℚ)) (hv₃ : v₃.asIdeal.absNorm = 3)
    (hv₂ : v₂.asIdeal.absNorm = 2)
    (places : DivisionPlaces ℚ (primeIdeal v₃) S3) (P : PrimitiveDivisionTuple M places) :
    ¬ FormalOrbitTransport M places (primeIdeal v₂) P P := by
  rintro ⟨_, _, e, hpt, hsign⟩
  -- the unit is forced to be one by the sign condition
  have he : e = 1 := by
    rcases rationalUnit_cases e with rfl | rfl
    · rfl
    exfalso
    have h := hsign ⟨realPlaceRat, trivial⟩
    have h2 : ((idealPrincipalizer c (primeIdeal v₂) : 𝓞 ℚ) : ℚ) = 2 := by
      rw [hprinc]
      show (((v₂.asIdeal.absNorm : ℕ) : 𝓞 ℚ) : ℚ) = 2
      rw [hv₂]
      rfl
    rw [h2, map_ofNat, map_ofNat, sign_pos (by norm_num : (0 : ℝ) < 2), modulusSigns_rat] at h
    have hm : SignType.sign
        (((Units.map (algebraMap (𝓞 ℚ) ℚ).toMonoidHom (-1 : (𝓞 ℚ)ˣ) : ℚˣ) : ℚ) : ℝ) = -1 := by
      show SignType.sign (((algebraMap (𝓞 ℚ) ℚ (-1) : ℚ)) : ℝ) = -1
      rw [map_neg, map_one, Rat.cast_neg, Rat.cast_one, sign_neg (by norm_num : (-1 : ℝ) < 0)]
    rw [hm, one_mul] at h
    have hs := (P.signs ⟨realPlaceRat, trivial⟩).ne_zero
    rcases h' : ((P.signs ⟨realPlaceRat, trivial⟩ : SignTypeˣ) : SignType) with _ | _ | _
    · exact hs h'
    · rw [h'] at h; exact absurd h (by decide)
    · rw [h'] at h; exact absurd h (by decide)
  subst he
  let u : {u : HeightOneSpectrum (𝓞 ℚ) // u.asIdeal ∣ (primeIdeal v₃).val} := ⟨v₃, dvd_refl _⟩
  have hm : multiplicity u.val.asIdeal (primeIdeal v₃).val = 1 :=
    multiplicity_self (Ideal.finiteMultiplicity v₃.isPrime.ne_top v₃.ne_bot)
  set x := P.point u PowerSeries.X with hxdef
  have hpoly (n : ℕ) (f : 𝓞 ℚ →+* _) :
      P.point u (((1 : PowerSeries (𝓞 ℚ)) - (1 - PowerSeries.X) ^ n).map f) = 1 - (1 - x) ^ n := by
    rw [hxdef]
    simp only [map_sub, map_one, map_pow, PowerSeries.map_X]
  have h2 : x = 1 - (1 - x) ^ 2 := by
    have h := hpt u
    dsimp only at h
    rw [Units.val_one, hact, PowerSeries.map_X, PowerSeries.subst_X
      (.of_constantCoeff_zero' (by rw [PowerSeries.constantCoeff_map,
        (M.idealHom _).zero_constantCoeff, map_zero])), hser, hv₂, hpoly] at h
    exact h
  obtain ⟨h3, h0⟩ := P.exactOrder u
  dsimp only at h3 h0
  rw [hm, pow_one, hser, hv₃, hpoly] at h3
  rw [hm, Nat.sub_self, pow_zero, hunit, PowerSeries.map_X] at h0
  have hx : x * (1 - x) = 0 := by linear_combination -h2
  rcases mul_eq_zero.mp hx with hx0 | hx1
  · exact h0 hx0
  · rw [hx1] at h3
    norm_num at h3


private theorem ratLaw {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)
    (hgroup : groupSeries c = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1) :
    M.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  have hT : MvPowerSeries.map (algebraMap (𝓞 ℚ) ℚ)
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 :
        MvPowerSeries (Fin 2) (𝓞 ℚ)) =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    simp only [map_add, map_sub, map_mul, MvPowerSeries.map_X]
  ext m
  have h := congrArg (MvPowerSeries.coeff m) (M.law_map.trans (hgroup.trans hT.symm))
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h
  exact h

private theorem ratAct_natCast {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)
    (hlaw : M.law.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 -
      MvPowerSeries.X 0 * MvPowerSeries.X 1) (n : ℕ) :
    (M.action.act ((n + 1 : ℕ) : 𝓞 ℚ)).toPowerSeries = 1 - (1 - PowerSeries.X) ^ (n + 1) := by
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries]
    ring
  | succ n ih =>
    have hcast : ((n + 1 + 1 : ℕ) : 𝓞 ℚ) = ((n + 1 : ℕ) : 𝓞 ℚ) + 1 := by push_cast; ring
    have hA : PowerSeries.HasSubst (M.action.act ((n + 1 : ℕ) : 𝓞 ℚ)).toPowerSeries :=
      .of_constantCoeff_zero' (M.action.act _).zero_constantCoeff
    have hf := MvPowerSeries.hasSubst_finTwo hA PowerSeries.HasSubst.X'
    rw [hcast, M.action.act_add, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries, hlaw]
    rw [MvPowerSeries.subst_sub hf, MvPowerSeries.subst_add hf, MvPowerSeries.subst_mul hf,
      MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ih]
    ring


private theorem exists_ratPrime (p : ℕ) (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal.absNorm = p ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  have habs : (Ideal.span {(p : 𝓞 ℚ)}).absNorm = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hprime : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [habs]; exact hp)
  have hne : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊥ := fun h ↦ hp.ne_zero (by rw [← habs, h, Ideal.absNorm_bot])
  exact ⟨⟨_, hprime, hne⟩, habs, rfl⟩

private theorem threeRay_not (I a : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)})
    (ha : a.val = Ideal.span {(2 : 𝓞 ℚ)}) : ¬ IsRayPrincipal I S3 (FractionalIdeal.mk0 ℚ a) := by
  rintro ⟨z, hz, hpos, b, d, _, hdu, hb, hbd⟩
  have hz' := congrArg Units.val hz
  rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, ha,
    FractionalIdeal.coeIdeal_span_singleton] at hz'
  obtain ⟨u, hu⟩ := (FractionalIdeal.spanSingleton_eq_spanSingleton).mp hz'
  have hz2 : (z : ℚ) = 2 := by
    rcases rationalUnit_cases u with rfl | rfl
    · rw [one_smul] at hu
      rw [hu, map_ofNat]
    · exfalso
      rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
        neg_eq_iff_eq_neg] at hu
      have h := hpos realPlaceRat trivial
      rw [rat_embedding, hu, map_ofNat, Rat.cast_neg, Rat.cast_ofNat] at h
      linarith
  have hb' : (b : ℚ) = 2 * (d : ℚ) := by rw [hb, hz2]
  have hb2 : b = 2 * d := RingOfIntegers.coe_injective (K := ℚ) (by
    rw [map_mul, map_ofNat]; exact hb')
  have hd : d ∈ I.val := by
    have : b - d = d := by rw [hb2]; ring
    rw [← this]
    exact hbd
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hd] at hdu
  have h1 : (1 : 𝓞 ℚ) ∈ I.val := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact (isUnit_zero_iff.mp hdu).symm
  have h3 : (1 : 𝓞 ℚ) ∈ Ideal.span {(3 : 𝓞 ℚ)} := hI ▸ h1
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp h3
  have hk' := congrArg Rat.ringOfIntegersEquiv hk
  rw [map_mul, map_ofNat, map_one] at hk'
  omega

end ThreeWitnessProof

section Witness

/-- Paper: Complete Theorem III.2.2.2.1, p. 258. Joint specialization
over ℚ at (2), with empty sign set and positive generators. The integral
quadratic model has the signed generic labels and the required completed
order. Its unique primitive orbit is fixed by the coprime ideal (3). -/
theorem twoOrbitModelWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v),
      (∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧ v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} ∧
      let I := primeIdeal v
      let S : Set {τ : InfinitePlace ℚ // τ.IsReal} := ∅
      let X := Polynomial (𝓞 ℚ) ⧸ Ideal.span {(Polynomial.X * (Polynomial.X - 2) : Polynomial (𝓞 ℚ))}
      Nonempty (SignedGenericFiber c I S (ℚ ⊗[𝓞 ℚ] X) (AlgebraicClosure ℚ)) ∧
      IsCompletedOrbitOrder I S M s 1 1 X ∧
      ∃ (places : DivisionPlaces ℚ I S) (P : PrimitiveDivisionTuple M places)
        (T : FormalRayAction M places) (a : (Ideal (𝓞 ℚ))⁰),
        Nat.card T.Orbit = 1 ∧ a.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
        FractionalIdeal.mk0 ℚ a ∈ idealsPrimeToLevel I ∧
        IsRayPrincipal I S (FractionalIdeal.mk0 ℚ a) ∧ FormalOrbitTransport M places a P P := by
  obtain ⟨g, c, v, s, M, hc, hv, _, hφ, _⟩ := rationalDivisionWitness
  have hI : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    have he := rationalIdeal_span_norm v.asIdeal
    rwa [hv, Nat.cast_ofNat] at he
  have hπ : c.pi v = 2 := by rw [hc, hv, Nat.cast_ofNat]
  exact ⟨g, c, M, v, s, hc, hI, twoGenericFiber c (primeIdeal v) hI v.isMaximal hc,
    twoCompletedOrder M s hI hπ hφ, rationalTwo_rayWitness M s hI hφ⟩

/-- Paper: Complete Theorem III.2.2.2.1(1)–(3), p. 258. With the real place at level three
over ℚ, (2) actually moves a primitive orbit. On μ₃ a point evaluating the
coordinate at a primitive cube root generates the proper quadratic point field. -/
theorem threeOrbitFieldWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (I a : (Ideal (𝓞 ℚ))⁰), (∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ)) ∧
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧ a.val = Ideal.span {(2 : 𝓞 ℚ)} ∧
      let S : Set {τ : InfinitePlace ℚ // τ.IsReal} := Set.univ
      let f : Polynomial ℚ := Polynomial.X ^ 3 - 1
      let A := Polynomial ℚ ⧸ Ideal.span {f}
      ∃ (places : DivisionPlaces ℚ I S) (P Q : PrimitiveDivisionTuple M places)
        (T : FormalRayAction M places) (X : SignedGenericFiber c I S A (AlgebraicClosure ℚ))
        (U : A →ₐ[ℚ] AlgebraicClosure ℚ),
        T.classOf P ≠ T.classOf Q ∧ FormalOrbitTransport M places a P Q ∧
        ¬ IsRayPrincipal I S (FractionalIdeal.mk0 ℚ a) ∧
        X.label U = Quotient.mk _ (1, 1) ∧ IsPrimitiveResidue I 1 ∧
        IsPrimitiveRoot (U (Ideal.Quotient.mk (Ideal.span {f}) Polynomial.X)) 3 ∧
        IsSignedRayField I S (pointField U) ∧ Module.finrank ℚ (pointField U) = 2 ∧
        allPointField ℚ A (AlgebraicClosure ℚ) = pointField U := by
  obtain ⟨g, c, hpi, hnorm, hprinc, _, _, hgroup⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨v₂, hv₂, hv₂span⟩ := exists_ratPrime 2 Nat.prime_two
  obtain ⟨v₃, hv₃, hv₃span⟩ := exists_ratPrime 3 Nat.prime_three
  obtain ⟨ζ, hζ⟩ := exists_cubeRoot
  let I := primeIdeal v₃
  let a := primeIdeal v₂
  have hI : I.val = Ideal.span {(3 : 𝓞 ℚ)} := by
    rw [show I.val = v₃.asIdeal from rfl, hv₃span, Nat.cast_ofNat]
  have ha2 : a.val = Ideal.span {(2 : 𝓞 ℚ)} := by
    rw [show a.val = v₂.asIdeal from rfl, hv₂span, Nat.cast_ofNat]
  have hlaw := ratLaw M hgroup
  have hser (v : HeightOneSpectrum (𝓞 ℚ)) : (M.idealHom (primeIdeal v)).toPowerSeries =
      1 - (1 - PowerSeries.X) ^ v.asIdeal.absNorm := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v))
    have hn' : v.asIdeal.absNorm = n + 1 := hn
    rw [rationalIdealHom_eq_scalar M v, hpi, hn']
    exact ratAct_natCast M hlaw n
  have hact : (M.action.act 1).toPowerSeries = PowerSeries.X := by
    rw [M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries]
  have ha : IsCoprime a.val I.val := by
    rw [ha2, hI]
    exact Ideal.isCoprime_iff_exists.mpr ⟨-2, (Ideal.span {(2 : 𝓞 ℚ)}).neg_mem
      (Ideal.subset_span (Set.mem_singleton _)), 3, Ideal.subset_span (Set.mem_singleton _),
      by ring⟩
  obtain ⟨places⟩ := divisionPlaces_nonempty g I Set.univ
  obtain ⟨P, _⟩ := primitiveDivisionTuple_exists M places 1
  obtain ⟨T⟩ := formalRayAction_nonempty M places
  obtain ⟨Q, hQ⟩ := T.surjective
    (T.action ⟨FractionalIdeal.mk0 ℚ a, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩ (T.classOf P))
  have hPQ : FormalOrbitTransport M places a P Q := (T.acts a ha P Q).mp hQ.symm
  have hne : T.classOf P ≠ T.classOf Q := fun h ↦
    threeLevel_not_fixed M hser (idealHom_unit_series M) hact hprinc v₃ v₂ hv₃ hv₂ places P
      ((T.acts a ha P P).mp (hQ.symm.trans h.symm))
  obtain ⟨X, hX⟩ := threeGenericFiber c hpi hnorm hζ I hI
  have hlabel : threeLabel hζ I hI (cubePoint hζ 1) = Quotient.mk _ (1, 1) := by
    rw [threeLabel_apply_eq_iff, threeOrbitIndex_mk, map_one, threeSign_one, mul_one]
  have hray : IsSignedRayField I Set.univ (pointField (cubePoint hζ 1)) := by
    rw [cubePoint_pointField]
    exact cubeField_isSignedRayField hζ I hI
  have hrank : Module.finrank ℚ (pointField (cubePoint hζ 1)) = 2 := by
    rw [cubePoint_pointField]
    exact cubeField_finrank hζ
  refine ⟨g, c, M, I, a, hpi, hI, ha2, places, P, Q, T, X, cubePoint hζ 1, hne, hPQ,
    threeRay_not I a hI ha2, ?_, (isPrimitiveResidue_iff I 1).mpr isUnit_one, ?_, ?_, ?_,
    cubeAllPointField hζ⟩
  · rw [hX]
    exact hlabel
  · show IsPrimitiveRoot (cubePoint hζ 1 (AdjoinRoot.root _)) 3
    rw [cubePoint_root, show (1 : ZMod 3).val = 1 from rfl, pow_one]
    exact hζ
  · exact hray
  · exact hrank

end Witness

end Masullo.ADIII
