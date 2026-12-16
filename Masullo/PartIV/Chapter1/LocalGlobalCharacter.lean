module

public import Masullo.PartIV.Chapter1.LocalGlobalMaps
public import Masullo.PartIV.Chapter1.ScalarGlobalCFT
public import Masullo.PartIII.Chapter1.Principalizers.Coherence
public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField
import Masullo.PartIV.Chapter1.LocalGlobalCharacter_Imports

/-! Complete §IV.1.7 (2026-12-13), local reciprocity and Proposition IV.1.7.2.1, pp. 395–396. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalGlobalComparison

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped CategoryTheory.PreGaloisCategory TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)
local notation "Ehat" => ScalarGlobalCFT.Hat Eˣ

open ScalarGlobalCFT

local notation "Zhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))
local notation "intZ" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))

section Norm

variable (c D)

/-- Paper: Complete (IV.1.7.2.1) (iv:recallxi), p. 395. Take the
descended Frobenius product of Part III, (III.1.3.1.2). -/
def xiInteger : 𝓞 F := (normParameter_descends c D.v).choose

/-- Paper: Complete (IV.1.7.2.1), p. 395. The chosen generator descends to this integer. -/
theorem xiInteger_spec :
    algebraMap (𝓞 F) (𝓞 H) (xiInteger c D) =
      normParameter g D.v ⟨c.pi D.v, c.generates D.v⟩ :=
  (normParameter_descends c D.v).choose_spec.1

/-- Paper: Complete (IV.1.7.2.1), p. 395. The principal ideal downstairs.
Here localDegree is the order of the class of v in Part III. -/
theorem xi_ideal : Ideal.span {xiInteger c D} = D.v.asIdeal ^ localDegree D.v := by
  rw [localDegree_eq_orderOf_sigma g]
  exact (normParameter_descends c D.v).choose_spec.2

/-- The descended product represents a nonzero global scalar. -/
theorem xi_ne_zero : (xiInteger c D : F) ≠ 0 := by
  intro h
  have hzero : xiInteger c D = 0 := RingOfIntegers.coe_injective h
  have hpow := xi_ideal c D
  rw [hzero, Ideal.span_singleton_zero] at hpow
  exact (pow_ne_zero _ D.v.ne_bot) hpow.symm

/-- Paper: Complete (IV.1.7.2.1), p. 395. ξ_v as an element of D = Fˣ. -/
@[expose] def xi : Fˣ := Units.mk0 (xiInteger c D : F) (xi_ne_zero c D)

/-- Paper: Complete (IV.1.7.2.1), p. 395. The same scalar in Eˣ. -/
@[expose] def localXi : Eˣ := Units.map (algebraMap F E).toMonoidHom (xi c D)

section

private theorem compatible_completion_continuous [Algebra E K]
    (h : IsCompatibleCompletion D.v D.w.w D.loc) : Continuous (algebraMap E K) := by
  apply continuous_of_continuousAt_zero (algebraMap E K)
  have hopen : IsOpen ((D.v.adicCompletionIntegers F).toSubring : Set E) :=
    Valued.isOpen_valuationSubring E
  have hn : Filter.map (fun b : O ↦ (b : E)) (nhds 0) = nhds (0 : E) :=
    hopen.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : O)
  rw [ContinuousAt, ← hn, Filter.tendsto_map'_iff]
  have hcomp : (algebraMap E K) ∘ (fun b : O ↦ (b : E)) =
      (fun b : V ↦ (b : K)) ∘ D.loc.intMap := funext h
  rw [hcomp]
  simpa only [Function.comp_apply, ZeroMemClass.coe_zero, map_zero] using
    (continuous_subtypeVal.comp D.loc.intMap_continuous).tendsto (0 : O)

private theorem compatible_completion_extends [Algebra E K]
    (h : IsCompatibleCompletion D.v D.w.w D.loc) (x : F) :
    algebraMap E K (algebraMap F E x) = algebraMap H K (algebraMap F H x) := by
  have hext : (algebraMap E K).comp (algebraMap F E) =
      (algebraMap H K).comp (algebraMap F H) := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 F)
    intro b
    simp only [RingHom.comp_apply]
    have hF : algebraMap F E (algebraMap (𝓞 F) F b) =
        (algebraMap (𝓞 F) O b : E) := rfl
    have hH (a : 𝓞 H) : (algebraMap (𝓞 H) V a : K) = algebraMap H K (algebraMap (𝓞 H) H a) := rfl
    rw [hF, h, D.loc.intMap_extends, hH,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H,
      IsScalarTower.algebraMap_apply (𝓞 F) F H]
  exact RingHom.congr_fun hext x

end

/-- Paper: Complete (IV.1.7.2.1), p. 395. The compatible local inclusion
has positive finite degree r_v, the exponent in the principal ideal. -/
theorem localDegree_spec [Algebra E K] (h : IsCompatibleCompletion D.v D.w.w D.loc) :
    FiniteDimensional E K ∧ 0 < localDegree D.v ∧ Module.finrank E K = localDegree D.v := by
  have hdeg := localDegree_eq_finrank D.loc (algebraMap E K)
    (compatible_completion_continuous D h) (compatible_completion_extends D h)
  rw [toAlgebra_algebraMap] at hdeg
  have hpos : 0 < localDegree D.v := by
    rw [localDegree_eq_orderOf_sigma g]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  exact ⟨Module.finite_of_finrank_pos (hdeg.symm ▸ hpos), hpos, hdeg⟩

/-- Paper: Complete (IV.1.7.2.1), p. 395. The norm uses the principalizer
of the extended prime, distinct in role from the local choice D.π. -/
theorem localXi_norm [Algebra E K] (h : IsCompatibleCompletion D.v D.w.w D.loc) :
    (localXi c D : E) = Algebra.norm E (algebraMap H K (c.pi D.v : H)) := by
  obtain ⟨ι, hι, hext, _, hnorm⟩ :=
    normParameter_localNorm c D.v D.w.w D.loc.liesOver _ (xiInteger_spec c D)
  have heq : ι = algebraMap E K := RingHom.ext (congrFun
    ((D.v.denseRange_algebraMap F).equalizer hι (compatible_completion_continuous D h)
      (funext fun x ↦ (hext x).trans (compatible_completion_extends D h x).symm)))
  rw [heq, toAlgebra_algebraMap] at hnorm
  exact hnorm.symm

section

open scoped nonZeroDivisors in
private theorem xi_principalizer :
    idealPrincipalizer c (primeIdeal D.v ^ localDegree D.v) =
      algebraMap (𝓞 F) (𝓞 H) (xiInteger c D) := by
  have hprime : idealPrincipalizer c (primeIdeal D.v) = c.pi D.v := by
    have hp := congrArg Prod.fst (primePairProduct_eq c (primeIdeal D.v) [D.v] (by simp))
    simpa only [primePairProduct, List.foldr_cons, List.foldr_nil, map_one, mul_one] using hp.symm
  have hpow (n : ℕ) : idealPrincipalizer c (primeIdeal D.v ^ n) =
      ∏ j ∈ Finset.range n, RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal D.v) ^ j) (c.pi D.v) := by
    induction n with
    | zero =>
        have hp := congrArg Prod.fst (primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil]))
        simpa only [pow_zero, Finset.range_zero, Finset.prod_empty] using
          (show idealPrincipalizer c 1 = 1 from hp.symm)
    | succ n ih =>
        rw [pow_succ, idealPrincipalizer_mul, ih, hprime, Finset.prod_range_succ,
          show g.sigma (primeIdeal D.v ^ n) = g.sigma (primeIdeal D.v) ^ n from
            by simp only [Ground.sigma, map_pow]]
  rw [xiInteger_spec, localDegree_eq_orderOf_sigma g, hpow]
  rfl

private theorem inverse_series_congr {R : Type} [CommRing R] {f g : PowerSeries R}
    {hf : IsUnit (PowerSeries.coeff 1 f)} {hg : IsUnit (PowerSeries.coeff 1 g)} (h : f = g) :
    f.substInvOfIsUnit hf = g.substInvOfIsUnit hg := by
  subst g
  rfl

end

/-- Paper: Complete IV.1.7.2, p. 396. The reduction of the scalar on
the original formal module is the cardinality power Frobenius. -/
theorem xi_reduction (M : IntegralModel c) :
    (M.action.act (xiInteger c D)).toPowerSeries.map
      ((IsLocalRing.residue V).comp (algebraMap (𝓞 H) V)) = PowerSeries.X ^ Nat.card k := by
  let n : ℕ+ := ⟨localDegree D.v, by
    rw [localDegree_eq_orderOf_sigma g]
    exact (isOfFinOrder_of_finite _).orderOf_pos⟩
  have hσ : g.sigma (primeIdeal D.v ^ localDegree D.v) = 1 := by
    rw [localDegree_eq_orderOf_sigma g]
    exact (map_pow (g.artin.toMonoidHom.comp ClassGroup.mk0) _ _).trans (pow_orderOf_eq_one _)
  have hs : (M.action.act (xiInteger c D)).toPowerSeries =
      (M.idealHom (primeIdeal D.v ^ localDegree D.v)).toPowerSeries := by
    apply PowerSeries.map_injective _ (RingOfIntegers.coe_injective («K» := H))
    rw [M.action_map, M.idealHom_map, isogenySeries, scalarSeries]
    have hone : (1 : Gal(H/F)).toRingHom = RingHom.id H := rfl
    simp only [xi_principalizer, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H]
    apply congrArg (PowerSeries.subst _)
    apply inverse_series_congr
    rw [hσ, hone, PowerSeries.map_id, id_eq]
  have hcard : D.v.asIdeal.absNorm ^ localDegree D.v = Nat.card k := by
    let := D.loc.liesOver
    let := g.unramified D.w.w
    have : IsGalois F H := g.abelian.toIsGalois
    have hf : IsArithFrobAt (𝓞 F) (g.sigma (primeIdeal D.v)) D.w.w.asIdeal :=
      g.arithmetic D.v D.w.w D.loc.liesOver
    rw [localDegree_eq_orderOf_sigma g, Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt _ hf,
      Ideal.absNorm_pow_inertiaDeg, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (D.w.w.residueFieldEquivAdicCompletionIntegers («K» := H)).toEquiv
  rw [hs, PowerSeries.map_comp, ← hcard]
  exact M.divisionSeries_reduction D.loc n

/-- Paper: Complete (IV.1.7.2.2), p. 395. Profinite exponentiation of ξ_v
is uniquely determined on the dense copy of ℤ. -/
theorem existsUnique_xiPowers :
    ∃! f : Zhat →ₜ* Ehat, ∀ n : ℤ,
      f (intZ (Multiplicative.ofAdd n)) = eta Eˣ (localXi c D ^ n) := by
  let φ := (eta Eˣ).comp (zpowersHom Eˣ (localXi c D))
  let f := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (Multiplicative ℤ) Ehat).symm φ
  have hf (n : ℤ) : f (intZ (Multiplicative.ofAdd n)) = eta Eˣ (localXi c D ^ n) :=
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ φ
      (Multiplicative.ofAdd n)
  refine ⟨f, hf, fun other hother ↦ ?_⟩
  apply TauCeti.ProfiniteCompletion.continuousMonoidHom_ext
  intro n
  exact (hother n.toAdd).trans (hf n.toAdd).symm

/-- Paper: Complete (IV.1.7.2.2), p. 395. Continuous powers of the completed norm parameter. -/
def xiPowers : Zhat →ₜ* Ehat := (existsUnique_xiPowers c D).exists.choose

/-- Evaluation at an ordinary integer, including negative exponents. -/
theorem xiPowers_apply (n : ℤ) :
    xiPowers c D (intZ (Multiplicative.ofAdd n)) = eta Eˣ (localXi c D ^ n) :=
  (existsUnique_xiPowers c D).exists.choose_spec n

section

open TauCeti ValuativeRel

variable {B : Type} [Field B] [NumberField B] (v : HeightOneSpectrum (𝓞 B))

local notation "Kv" => v.adicCompletion B
local notation "Ov" => v.adicCompletionIntegers B
local notation "GalKv" => Gal(AlgebraicClosure Kv / Kv)

private theorem isLocalIntegral_coe_iff {L : IntermediateField Kv (AlgebraicClosure Kv)}
    [ValuativeRel L] [ValuativeExtension Kv L] (z : L) :
    IsLocalIntegral v (z : AlgebraicClosure Kv) ↔ valuation L z ≤ 1 := by
  let f := (algebraMap Kv L).comp (v.adicCompletionIntegers B).subtype
  let : Algebra Ov L := f.toAlgebra
  let : IsScalarTower Ov Kv L := IsScalarTower.of_algebraMap_eq' rfl
  exact (RingHom.IsIntegralElem.map_iff L.val.injective).trans
    ((v.valuation_integers_adicCompletionIntegers («K» := B)).isIntegral_iff_valuation_le_one z)

private theorem residueFrobeniusPower_of_artinFrobenius (σ : GalKv) (hσ : IsArithFrobeniusLift Kv σ) :
    IsResidueFrobeniusPower v σ 1 := by
  intro y hy
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one]
  let P := minpoly Kv y
  let L := IntermediateField.adjoin Kv (P.rootSet (AlgebraicClosure Kv))
  have hL : Polynomial.IsSplittingField Kv L P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional Kv L := Polynomial.IsSplittingField.finiteDimensional L P
  have : Normal Kv L := Normal.of_isSplittingField (hFEp := hL)
  let := finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) L
  let := finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) L
  have := finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) L
  let yL : L := ⟨y, IntermediateField.subset_adjoin _ _
    ((minpoly.monic (Algebra.IsIntegral.isIntegral y)).mem_rootSet.mpr (minpoly.aeval _ _))⟩
  let t : 𝒪[L] := ⟨yL, (isLocalIntegral_coe_iff v yL).mp hy⟩
  let b : 𝒪[L] := (σ.restrictNormal L) • t - t ^ v.asIdeal.absNorm
  have hb : IsLocalRing.residue 𝒪[L] b = 0 := by
    simp only [b, map_sub, map_pow, IsLocalRing.ResidueField.residue_smul,
      hσ.restrictNormal_smul_residueField_eq_pow L, v.natCard_residueField_adicCompletion_eq_absNorm,
      sub_self]
  let j : 𝒪[L] →+* AlgebraicClosure Kv :=
    L.val.toRingHom.comp (valuation L).integer.subtype
  have hcoe : j b = σ y - y ^ v.asIdeal.absNorm := by
    simp only [b, map_sub, map_pow]
    have hact : j ((σ.restrictNormal L) • t) = σ y := by
      show ((↑((σ.restrictNormal L) • t) : L) : AlgebraicClosure Kv) = σ y
      rw [AlgEquiv.coe_smul_integerRing, AlgEquiv.restrictNormal_apply]
    rw [hact]
    rfl
  rw [← hcoe]
  refine ⟨(isLocalIntegral_coe_iff v (b : L)).mpr b.property, fun z hz hzi ↦ ?_⟩
  have hz' : z = L.val.toRingHom (b : L)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left hz
  have hint : IsLocalIntegral v (L.val.toRingHom (b : L)⁻¹) := by
    rw [← hz']
    exact hzi
  let bi : 𝒪[L] := ⟨(b : L)⁻¹, (isLocalIntegral_coe_iff v _).mp hint⟩
  have hbi : j bi = z := hz'.symm
  have hj : Function.Injective j := L.val.injective.comp Subtype.val_injective
  have hmul : bi * b = 1 := by
    apply hj
    rw [map_mul, map_one, hbi]
    exact hz
  have hres := congrArg (IsLocalRing.residue 𝒪[L]) hmul
  simp only [map_mul, map_one, hb, mul_zero, zero_ne_one] at hres

private theorem residueFrobeniusPower_of_uniformizer_artin (x : Kvˣ) (hx : adicOrd v x = 1)
    (σ : GalKv) (hσ : ab σ = ClassFieldTheory.artinMap Kv x) :
    IsResidueFrobeniusPower v σ 1 := by
  apply residueFrobeniusPower_of_artinFrobenius v σ
  apply ClassFieldTheory.isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer Kv _ σ hσ
  apply v.isUniformizer_iff_valued_eq_exp_neg_one.mpr
  rw [adicOrd, neg_eq_iff_eq_neg] at hx
  rw [← hx, WithZero.exp_log ((Valued.v.ne_zero_iff).mpr x.ne_zero)]

end

/-- Paper: Complete IV.1.7.2, p. 395. Arithmetic normalization of rec_E.
Every lift of the image of a uniformizer acts by arithmetic Frobenius. -/
theorem reciprocity_uniformizer (x : Eˣ) (hx : adicOrd D.v x = 1)
    (σ : GE) (hσ : ab σ = localReciprocity F D.v (eta Eˣ x)) :
    IsResidueFrobeniusPower D.v σ 1 := by
  rw [localReciprocity_apply] at hσ
  exact residueFrobeniusPower_of_uniformizer_artin D.v x hx σ hσ

end Norm

variable {A : ClosureData D} {p : Points M A} (e : Pinned p)

/-- Paper: Complete Proposition IV.1.7.2.1 (iv:character), (IV.1.7.2.2)
(iv:explicit), p. 395. Character in division-tower coordinates. Inversion
in the multiplicative model of ℤ̂ is negation of the degree. -/
theorem scalar_character (σ : GE) (s : Gk) :
    theta p (e.overV.symm (σ, s)) = (localReciprocity F D.v).symm (ab σ) *
      xiPowers c D ((degree D s)⁻¹) := by sorry

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. Arithmetic generic
restriction replaces s by the residue of the coefficient automorphism. -/
theorem scalar_arithmetic (σ : GE) (τ : GK) :
    theta p (p.fromη (e.overK.symm (σ, τ))) = (localReciprocity F D.v).symm (ab σ) *
      xiPowers c D ((degree D (res A τ))⁻¹) := by
  have h := e.toCoordinates.toIntegral (e.overK.symm (σ, τ))
  rw [e.overK.apply_symm_apply] at h
  have he := e.overV.symm_apply_eq.mpr h.symm
  exact he ▸ scalar_character e σ (res A τ)

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. The geometric generic
fibre keeps only the Artin factor. -/
theorem scalar_geometric_generic (σ : GE) :
    thetaC p (e.overC.symm σ) = (localReciprocity F D.v).symm (ab σ) := by
  have h := e.toCoordinates.toGeneric (e.overC.symm σ)
  rw [e.overC.apply_symm_apply] at h
  have he := e.overK.symm_apply_eq.mpr h.symm
  simpa only [thetaC, ContinuousMonoidHom.coe_comp, Function.comp_apply, ← he,
    map_one, inv_one, mul_one] using scalar_arithmetic e σ 1

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. On the geometric closed
fibre the same formula holds, along the actual closed immersion. -/
theorem scalar_geometric_closed (σ : GE) :
    theta p (p.fromS (p.fromBar (e.toCoordinates.overBar.symm σ))) =
      (localReciprocity F D.v).symm (ab σ) := by
  let γ := e.toCoordinates.overBar.symm σ
  have h := e.toCoordinates.horizontal γ
  have hspecial : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  have he : e.overV (p.fromS (p.fromBar γ)) = (σ, 1) := by
    rw [← hspecial]
    simpa only [Coordinates.overSpecial, ContinuousMulEquiv.trans_apply,
      γ, ContinuousMulEquiv.apply_symm_apply] using h
  rw [← e.overV.symm_apply_eq.mpr he.symm]
  simpa only [map_one, inv_one, mul_one] using scalar_character e σ 1

section

open TauCeti

private theorem scalar_eval_hom (W : IntegralLocalTest M D.w.w)
    (x : W.test.carrier) (hx : IsTopologicallyNilpotent x) :
    ∃ ψ : PowerSeries V →+* W.test.carrier, ∀ b : O,
      HasSum (fun i : ℕ ↦ W.toV (PowerSeries.coeff i (series D M b)) * x ^ i)
        (ψ (series D M b)) := by
  have : IsUniformAddGroup W.test.plus := W.test.isUniformAddGroup_plus
  have : CompleteSpace W.test.plus := W.test.completeSpace_plus
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  let f := W.toV.codRestrict W.test.plus W.map_plus
  have hf : Continuous f := W.continuous_toV.subtype_mk W.map_plus
  let t : W.test.plus := ⟨x, W.test.mem_plus_of_isTopologicallyNilpotent hx⟩
  have ht : PowerSeries.HasEval t := W.test.isTopologicallyNilpotent_plus hx
  refine ⟨W.test.plus.subtype.comp (PowerSeries.eval₂Hom hf ht), fun b ↦ ?_⟩
  rw [RingHom.comp_apply, PowerSeries.coe_eval₂Hom]
  have h := (PowerSeries.hasSum_eval₂ hf ht (series D M b)).map W.test.plus.subtype
    continuous_subtypeVal
  convert h using 1
  funext i
  rw [Function.comp_apply, map_mul, map_pow]
  rfl

-- After clearing denominators, [b] - [d'] is [b - d'] times a unit.
-- A nonzero difference scalar has some unit coordinate on the punctured tower.
private theorem translate_integral_injective (W : IntegralLocalTest M D.w.w)
    [Nontrivial W.test.carrier] (a t : Eˣ) (d : O) (hd : (d : E) = t)
    (he : (translate D a W).pt = (translate D t W).pt) :
    a = t := by
  by_contra ha
  let y := (a : E) - (t : E)
  have hy : y ≠ 0 := sub_ne_zero.mpr (fun h ↦ ha (Units.ext h))
  obtain ⟨m, b, hb⟩ := clear_denominator D a
  let d' := d * (D.w.p : O) ^ m
  have hd' : (d' : E) = (t : E) * (D.w.p : E) ^ m := by
    exact (map_mul (D.v.adicCompletionIntegers F).subtype _ _).trans (by
      rw [map_pow, map_natCast]; exact congrArg (· * _) hd)
  let u := Units.mk0 y hy
  have hu : ((b - d' : O) : E) = (u : E) * (D.w.p : E) ^ m :=
    (map_sub (D.v.adicCompletionIntegers F).subtype b d').trans
      ((congrArg₂ (· - ·) hb hd').trans (sub_mul _ _ _).symm)
  obtain ⟨n, hn⟩ := (translate D u W).pt.exists_isUnit
  obtain ⟨ψ, hψ⟩ := scalar_eval_hom (D := D) W
    (W.pt.coord (n * ⟨D.w.p ^ m, pow_pos D.w.prime.pos m⟩)) (W.pt.isTopologicallyNilpotent _)
  have hbd : ψ (series D M b) = ψ (series D M d') := by
    rw [(hψ b).unique (translate_spec D a W m b hb n),
      (hψ d').unique (translate_spec D t W m d' hd' n), he]
  have hunit : IsUnit (ψ (series D M (b - d'))) :=
    ((hψ _).unique (translate_spec D u W m _ hu n)).symm ▸ hn
  let : Algebra O V := D.loc.intMap.toAlgebra
  obtain ⟨v, hv, hsub⟩ := (completedAction D M).exists_act_sub_act_eq_mul b d'
  have hzero : ψ (series D M (b - d')) * ψ v = 0 :=
    (map_mul ψ _ _).symm.trans ((congrArg ψ hsub.symm).trans
      ((map_sub ψ _ _).trans (sub_eq_zero.mpr hbd)))
  exact (hunit.mul (hv.map ψ)).ne_zero hzero

private theorem translate_xi_coord (z : Point M (Zs D)) (n : ℕ+) :
    (translate D (localXi c D) z.x.toIntegralLocalTest).pt.coord n =
      z.x.pt.coord n ^ Nat.card k := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  let b := algebraMap (𝓞 F) O (xiInteger c D)
  have hb : (b : E) = (localXi c D : E) * (D.w.p : E) ^ 0 := by rw [pow_zero, mul_one]; rfl
  have hsum := translate_spec D (localXi c D) z.x.toIntegralLocalTest 0 b hb n
  have hi : (⟨D.w.p ^ 0, pow_pos D.w.prime.pos 0⟩ : ℕ+) = 1 := Subtype.ext (pow_zero _)
  have hin : n * ⟨D.w.p ^ 0, pow_pos D.w.prime.pos 0⟩ = n :=
    (congrArg (n * ·) hi).trans (mul_one n)
  rw [hin] at hsum
  have hc (i : ℕ) : z.x.toV (PowerSeries.coeff i (series D M b)) =
      if i = Nat.card k then 1 else 0 := by
    have h := congrArg (PowerSeries.coeff i) (xi_reduction c D M)
    rw [PowerSeries.coeff_map, RingHom.comp_apply, PowerSeries.coeff_X_pow] at h
    let ρ : k →+* z.x.test.carrier := z.x.coeff
    have hcomm : z.x.toV = ρ.comp (IsLocalRing.residue V) := z.x.comm.symm
    simp only [b, series, (completedAction_spec D M).1, localDiscMap, PowerSeries.coeff_map,
      hcomm]
    exact (congrArg ρ h).trans (by
      by_cases he : i = Nat.card k
      · rw [ite_eq_left he, ite_eq_left he, map_one]
      · rw [ite_eq_right he, ite_eq_right he, map_zero])
  refine hsum.unique ?_
  have h := hasSum_ite_eq (Nat.card k) (z.x.pt.coord n ^ Nat.card k)
  convert h using 1
  funext i
  rw [hc]
  by_cases hi : i = Nat.card k
  · subst i
    simp only [↓reduceIte, one_mul]
  · simp only [hi, ↓reduceIte, zero_mul]

end

section

local notation "Index" => { N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex }

variable (p)

private theorem transport_pi_eval {ι R L : Type*} [Finite ι] [CommRing R]
    [Field L] [Algebra R L] (f : (ι → R) →ₐ[R] L) :
    ∃ r, ∀ t, f t = algebraMap R L (t r) := by
  let P : PrimeSpectrum (ι → R) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  have hmem : t - algebraMap R (ι → R) (t r) ∈ P.asIdeal := by
    rw [← hQ]
    change (Pi.evalRingHom (fun _ : ι ↦ R) r) (t - algebraMap R (ι → R) (t r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (t r)).symm ▸ Q.asIdeal.zero_mem
  change f (t - algebraMap R (ι → R) (t r)) = 0 at hmem
  rwa [map_sub, f.commutes, sub_eq_zero] at hmem

private theorem transport_label {N : Index} (R : ScalarCover M N)
    (x : p.integralFiber.obj R.Y) : ∃ r, IsSheet p R x r := by
  let := N.property
  let z := closedPoint p
  let f : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
  obtain ⟨r, hr⟩ := transport_pi_eval (f.comp (R.split z.x).symm.toAlgHom)
  refine ⟨r, fun t ↦ ?_⟩
  calc
    (closedPoint p).value R.Y x t = f t := rfl
    _ = _ := by
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
        hr (R.split z.x t)

-- Realize the translation by the monodromy component as a morphism of the
-- cover. Naturality then carries that same permutation across any fibre path.
private theorem translation_morphism {N : Index} (R : ScalarCover M N) (γ : Aut p.integralFiber) :
    ∃ d : R.Y ⟶ R.Y, (∀ U t r, R.split U (d.app U t) r =
      R.split U t ((theta p γ).val N * r)) ∧
      ∀ x, p.integralFiber.map d x = γ.asIso.hom.app R.Y x := by
  let a := (theta p γ).val N
  let app (U : X M (integral D)) : (R.Y.alg U).obj →ₐ[U.test.carrier] (R.Y.alg U).obj :=
    (R.split U).symm.toAlgHom.comp
      (AlgHom.pi fun i ↦ (Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) (a * i)).comp
        (R.split U).toAlgHom)
  have happ (U : X M (integral D)) (t : (R.Y.alg U).obj) (i : Eˣ ⧸ N.val.toSubgroup) :
      R.split U (app U t) i = R.split U t (a * i) :=
    congrFun ((R.split U).apply_symm_apply _) i
  let d : R.Y ⟶ R.Y := ⟨app, fun {U W} f t ↦ by
    apply (R.split W).injective
    funext i
    calc
      _ = _ := happ W (R.Y.pull f t) i
      _ = _ := R.diagonal f t (a * i)
      _ = f.φ.toRingHom (R.split U (app U t) (QuotientGroup.mk f.a * i)) :=
        congrArg f.φ.toRingHom ((congrArg (R.split U t)
          (mul_left_comm (QuotientGroup.mk f.a) a i)).trans (happ U t _).symm)
      _ = _ := (R.diagonal f (app U t) i).symm⟩
  refine ⟨d, happ, fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := transport_label p R x
  apply (sheet_existsUnique p R (a * r)).unique _ (theta_apply p R γ x r hr)
  intro t
  exact (hr (app _ t)).trans (congrArg (algebraMap _ _) (happ _ t r))

private theorem theta_of_transport (z : Point M (Z D)) (l : p.integralFiber ≅ z.fiber)
    (γ : Aut p.integralFiber) (f : LocalCompletion.Arrow (Z D) z.x z.x) (τ : z.Ω ≃+* z.Ω)
    (ht : Transport z (Aut.of (l.symm ≪≫ γ.asIso ≪≫ l)) f τ) :
    theta p γ = eta Eˣ f.a⁻¹ := by
  classical
  apply Subtype.ext
  funext N
  let R := (scalarCover_nonempty M N).some
  obtain ⟨d, hd, hγ⟩ := translation_morphism p R γ
  let x : z.fiber.obj R.Y :=
    (Algebra.ofId z.x.test.carrier z.Ω).comp
      ((Pi.evalAlgHom z.x.test.carrier (fun _ ↦ z.x.test.carrier) 1).comp
        (R.split z.x).toAlgHom)
  have hconj : (Aut.of (l.symm ≪≫ γ.asIso ≪≫ l)).asIso.hom.app R.Y x =
      z.fiber.map d x := by
    have hnat := l.hom.naturality_apply d (l.inv.app R.Y x)
    rw [hγ, l.inv_hom_id_app_apply] at hnat
    exact hnat
  have he (t : (R.Y.alg z.x).obj) :
      τ (algebraMap _ z.Ω (R.split z.x t (QuotientGroup.mk f.a * ((theta p γ).val N * 1)))) =
        τ (algebraMap _ z.Ω (R.split z.x t 1)) := by
    refine (ht.1 _).trans ?_
    refine (congrArg (algebraMap z.x.test.carrier z.Ω)
      ((R.diagonal f t ((theta p γ).val N * 1)).symm.trans
        (hd z.x (R.Y.pull f t) 1).symm)).trans ?_
    have h := ht.2 R.Y x t
    rw [hconj] at h
    exact h
  let r := QuotientGroup.mk f.a * ((theta p γ).val N * 1)
  have hr : QuotientGroup.mk f.a * ((theta p γ).val N * 1) = 1 := by
    by_contra h
    have htest := he ((R.split z.x).symm (Pi.single r (1 : z.x.test.carrier)))
    simp only [r, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
      map_one, map_zero] at htest
    exact one_ne_zero htest
  rw [mul_one] at hr
  exact (eq_inv_of_mul_eq_one_right hr).trans (map_inv (QuotientGroup.mk' N.val.toSubgroup) f.a).symm

end

section

private theorem theta_special_transport (γ : Aut p.s)
    (f : LocalCompletion.Arrow (Zs D) (e.b.z.over (barToS D)).x (e.b.z.over (barToS D)).x)
    (τ : (e.b.z.over (barToS D)).Ω ≃+* (e.b.z.over (barToS D)).Ω)
    (ht : let h := Functor.isoWhiskerLeft ((barToS D).restrict M) e.path
          Transport (e.b.z.over (barToS D)) (Aut.of (h.symm ≪≫ γ.asIso ≪≫ h)) f τ) :
    theta p (p.fromS γ) = eta Eˣ f.a⁻¹ := by
  let h := Functor.isoWhiskerLeft ((barToS D).restrict M) e.path
  let l := Functor.isoWhiskerLeft ((sToV D).restrict M) h
  refine (congrArg (theta p) (induced_apply ((sToV D).restrict M)
    (Ψ := p.s) (Iso.refl p.integralFiber) γ)).trans ?_
  refine theta_of_transport p ((e.b.z.over (barToS D)).over (sToV D)) l _
    ((sToV D).onArrow f) τ ?_
  exact ⟨ht.1, fun Y x t ↦ ht.2 (((sToV D).restrict M).obj Y) x t⟩

private theorem coefficient_scalar (z : Point M (Zs D))
    (hz : Function.Injective (algebraMap z.x.test.carrier z.Ω))
    (γ : Aut z.fiber) (f : LocalCompletion.Arrow (Zs D) z.x z.x)
    (τ : z.Ω ≃+* z.Ω) (hτ : ∀ x, τ x = x ^ Nat.card k) (ht : Transport z γ f τ) :
    f.a = localXi c D := by
  have : Nontrivial z.x.test.carrier := ⟨0, 1, fun h ↦ zero_ne_one
    ((map_zero (algebraMap z.x.test.carrier z.Ω)).symm.trans
      ((congrArg _ h).trans (map_one _)))⟩
  refine translate_integral_injective z.x.toIntegralLocalTest f.a (localXi c D)
    (algebraMap (𝓞 F) O (xiInteger c D)) rfl ?_
  apply PuncturedTowerPoint.ext
  funext n
  rw [← f.point, PuncturedTowerPoint.map_coord, translate_xi_coord]
  apply hz
  rw [← ht.1, hτ, map_pow]

end

/-- Paper: Complete proof of Proposition IV.1.7.2.1, p. 396. At the
arithmetic residue generator the coefficient contribution is ξ_v⁻¹. -/
theorem scalar_frobenius :
    theta p (e.overV.symm (1, frobeniusAt D)) = eta Eˣ (localXi c D)⁻¹ := by
  obtain ⟨f, τ, hτ, ht⟩ := e.coefficient
  have hf := coefficient_scalar _ e.b.geometric.1 _ f τ hτ ht
  let γ := e.toCoordinates.overSpecial.symm (1, frobeniusAt D)
  have hγ : p.fromS γ = e.overV.symm (1, frobeniusAt D) := by
    have hs : ⇑p.specialIso = ⇑p.fromS :=
      ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
    rw [← hs]
    exact e.overV.eq_symm_apply.mpr (e.toCoordinates.overSpecial.apply_symm_apply _)
  rw [← hγ, theta_special_transport e γ f τ ht, hf]

/-- Paper: Complete IV.1.7.2, p. 396. On the dense test set the geometric
factor reads the inverse division character and the uniformizer to the
residue degree. The unit is fixed by the action on all division points. -/
theorem scalar_division (σ : GE) (n : ℕ) (a : DivisionAction e.b e.j σ n)
    (π : Eˣ) (hπ : (π : E) = D.π) :
    thetaC p (e.overC.symm σ) =
      eta Eˣ ((Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom a.unit)⁻¹ *
        π ^ n) := by sorry

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. Sign of (IV.1.7.1.5). -/
theorem thetaAb_eq : thetaAb e.toCoordinates = (localReciprocity F D.v).symm := by
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective z
  have h := thetaAb_apply e.toCoordinates (e.overC.symm σ)
  have hcancel : e.toCoordinates.overC (e.overC.symm σ) = σ := e.overC.apply_symm_apply σ
  rw [hcancel] at h
  exact h.trans (scalar_geometric_generic e σ)

section Global

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete Proposition IV.1.7.2.1, p. 395. The reverse map is
the scalar projection followed by λ_v and completed local reciprocity. -/
theorem reverseMap_artin (γ : Aut (globalFiber M Ω)) :
    reverseMap Ω e γ = localReciprocity F D.v (lambdaV F D.v (globalCoordinates M Ω γ).2) := by
  rw [reverseMap_apply, thetaAb_eq e, ContinuousMulEquiv.symm_symm]

/-- Paper: Complete IV.1.7.2 and IV.1.9.3, pp. 395, 403. Identification
with the coordinate comparison used for the product of local completions. -/
theorem reverseMap_eq_coordinateComparison :
    reverseMap Ω e = coordinateComparison M Ω D.v := by
  apply ContinuousMonoidHom.ext
  intro γ
  apply (localReciprocity F D.v).symm.injective
  rw [reverseMap_artin e, ContinuousMulEquiv.symm_apply_apply]
  exact (coordinateComparison_apply M Ω D.v γ).symm

end Global

section Diagonal

variable [Algebra (D.v.adicCompletion F) (D.w.w.adicCompletion H)]

/-- Paper: Complete IV.1.7.2, p. 396. The diagonal uses the inclusion
of absolute Galois groups and the coefficient action of the very same τ. -/
@[expose] def diagonal (e : Pinned p) (τ : GK) : Aut p.η :=
  e.overK.symm (Field.absoluteGaloisGroup.map (algebraMap E K) τ, τ)

/-- Paper: Complete IV.1.7.2, p. 396. For every lift of rec_K(x) the
diagonal character is the image of the unit N(x)/ξ_v^m, m = ord_w(x). -/
theorem diagonal_character (h : IsCompatibleCompletion D.v D.w.w D.loc)
    (x : Kˣ) (τ : GK) (hτ : ab τ = localReciprocity H D.w.w (eta Kˣ x)) :
    ∃ u : Oˣ, ((u : O) : E) = Algebra.norm E (x : K) / (localXi c D : E) ^ adicOrd D.w.w x ∧
      theta p (p.fromη (diagonal e τ)) =
        eta Eˣ (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u) := by sorry

section

open TauCeti TauCeti.ClassFieldTheory

private theorem artin_lifts_on_abelian {B : Type} [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] (L : IntermediateField B (AlgebraicClosure B))
    [FiniteDimensional B L] [IsAbelianGalois B L] (rec : Bˣ → Gal(AlgebraicClosure B / B))
    (hlift : ∀ y, ab (rec y) = artinMap B y) :
    (∀ (a b : Bˣ), ∀ z ∈ L, rec (a * b) z = rec a (rec b z)) ∧
    ∀ (y : L) (hy : Algebra.norm B y ≠ 0), ∀ z ∈ L, rec (Units.mk0 _ hy) z = z := by
  let ι : L →ₐ[B] SeparableClosure B := IntermediateField.inclusion (le_separableClosure B _ L)
  let ρ : Field.absoluteGaloisGroup B →* Gal(L/B) := ι.restrictNormalHom.comp
    (absoluteGaloisGroupRestrictEquiv B).toMulEquiv.toMonoidHom
  have hρ (σ : Gal(AlgebraicClosure B / B)) (z : L) :
      ((ρ σ z : L) : AlgebraicClosure B) = σ (z : AlgebraicClosure B) := by
    calc
      _ = ((absoluteGaloisGroupRestrictEquiv B σ (ι z) : SeparableClosure B) : AlgebraicClosure B) :=
        congrArg Subtype.val (ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv B σ) z)
      _ = _ := coe_absoluteGaloisGroupRestrictEquiv_apply B σ (ι z)
  constructor
  · intro a b z hz
    have hab : ab (rec a * rec b) = artinMap B (a * b) := by
      have hmul : ab (rec a * rec b) = ab (rec a) * ab (rec b) :=
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup B)).topologicalClosure).map_mul _ _
      rw [hmul, hlift, hlift, map_mul]
    have hres : ρ (rec (a * b)) = ρ (rec a * rec b) := by
      have h₁ := artinMap_restrict B L ι (a * b) (rec (a * b)) (hlift (a * b))
      have h₂ := artinMap_restrict B L ι (a * b) (rec a * rec b) hab
      exact Group.Abelianization.of_injective (Additive.ofMul.injective (h₁.symm.trans h₂))
    let zL : L := ⟨z, hz⟩
    calc
      rec (a * b) z = (ρ (rec (a * b)) zL : AlgebraicClosure B) := (hρ _ zL).symm
      _ = rec a (rec b z) := by rw [hres]; exact hρ _ zL
  · intro y hy z hz
    let a := Units.mk0 (Algebra.norm B y) hy
    have ha : a ∈ normGroup B L := by
      refine mem_normGroup_iff_exists_normUnits.mpr ⟨Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy), ?_⟩
      apply Units.ext
      exact Algebra.coe_normUnits (S := L) B (Units.mk0 y (Algebra.norm_ne_zero_iff.mp hy))
    have hres : ρ (rec a) = 1 :=
      (restrictNormalHom_eq_one_iff_mem_normGroup_of_mk_eq_artinMap B L ι a _ (hlift a)).mpr ha
    let zL : L := ⟨z, hz⟩
    exact (hρ (rec a) zL).symm.trans (by rw [hres]; rfl)

private theorem localArtinMap_of_lifts (rec : Kˣ → GK)
    (hlift : ∀ y, ab (rec y) = artinMap K y) : IsLocalArtinMap D.w.w rec := by
  refine ⟨fun y hy ↦ residueFrobeniusPower_of_uniformizer_artin D.w.w y hy (rec y) (hlift y), ?_⟩
  intro L hfinite habelian
  exact artin_lifts_on_abelian L rec hlift

end

/-- Paper: Complete IV.1.7.2, p. 396. The inverse of the sheet unit is
the scalar on division points in Proposition III.2.6.2.1, p. 274.
The congruence allows any global integral representative at each level. -/
theorem diagonal_signed_local_symbol (h : IsCompatibleCompletion D.v D.w.w D.loc)
    (x : Kˣ) (τ : GK) (hτ : ab τ = localReciprocity H D.w.w (eta Kˣ x))
    (u : Oˣ) (hu : theta p (p.fromη (diagonal e τ)) =
      eta Eˣ (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u))
    (m : ℕ+) (a : 𝓞 F)
    (ha : algebraMap (𝓞 F) O a * u - 1 ∈ IsLocalRing.maximalIdeal O ^ (m : ℕ))
    (P Q : (K ⊗[V] (PowerSeries V ⧸ M.divisionIdeal D.loc m)) →ₐ[K] AlgebraicClosure K)
    (hPQ : ∀ t, Q t = τ (P t)) :
    IsScalarDivisionPoint M D.loc m (AlgebraicClosure K) a P Q := by
  classical
  obtain ⟨u', hval, hθ⟩ := diagonal_character e h x τ hτ
  have he : u' = u := by
    apply Units.map_injective (f := (D.v.adicCompletionIntegers F).subtype.toMonoidHom)
      Subtype.val_injective
    apply (TauCeti.ClassFieldTheory.injective_artinMap E)
    rw [← localReciprocity_apply F D.v, ← localReciprocity_apply F D.v, ← hθ, hu]
  subst u'
  choose r hr using fun y : Kˣ ↦
    QuotientGroup.mk_surjective (TauCeti.ClassFieldTheory.artinMap K y)
  let liftAt := Function.update r x τ
  have hx : liftAt x = τ := Function.update_self _ _ _
  have hrec : IsLocalArtinMap D.w.w liftAt := by
    apply localArtinMap_of_lifts
    intro y
    by_cases hy : y = x
    · subst y
      rw [hx, hτ, localReciprocity_apply]
    · have hne : liftAt y = r y := Function.update_of_ne hy τ r
      rw [hne]
      exact hr y
  have hξ : (localXi c D : E) = algebraMap F E (xiInteger c D : F) := rfl
  have hval' : ((u : O) : E) = Algebra.norm E (x : K) *
      algebraMap F E (xiInteger c D : F) ^ (-adicOrd D.w.w x) := by
    rw [hval, hξ, zpow_neg, div_eq_mul_inv]
  exact (localSymbol_galois M D.loc m (AlgebraicClosure K) h _ (xiInteger_spec c D)
    liftAt hrec x _ rfl u hval' a ha).1 P Q (fun t ↦ hx.symm ▸ hPQ t)

end Diagonal

section

open TauCeti ValuativeRel

private theorem localIntegral_iff_bound (A : ClosureData D) (x : AlgebraicClosure K) :
    IsLocalIntegral D.w.w x ↔ ‖A.emb x‖ ≤ 1 := by
  let L := AlgebraicClosure K
  let vL : Valuation L NNReal := NormedField.valuation.comap A.emb
  let : ValuativeRel L := ValuativeRel.ofValuation vL
  have hle (y : L) : vL y ≤ 1 ↔ ‖A.emb y‖ ≤ 1 := by
    simp only [vL, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
  have heq : (vL.comap (algebraMap K L)).IsEquiv (valuation K) := by
    refine Valuation.isEquiv_of_val_le_one fun y ↦ ?_
    rw [Valuation.comap_apply, hle, show A.emb (algebraMap K L y) = A.inc y from
      RingHom.congr_fun A.extendsK y, A.bounded]
    exact (ValuativeRel.isEquiv Valued.v (valuation K)).le_one_iff_le_one
  let : ValuativeExtension K L := ⟨fun {a b} ↦ by
    rw [vL.vle_iff_le, (valuation K).vle_iff_le]
    exact heq a b⟩
  have h := (D.w.w.valuation_integers_adicCompletionIntegers («K» := H)).isIntegral_iff_valuation_le_one x
  exact h.trans (((ValuativeRel.isEquiv_ofValuation vL).le_one_iff_le_one).symm.trans (hle x))

private theorem artin_residue_frobenius (A : ClosureData D) [Fintype k]
    (x : Kˣ) (hx : adicOrd D.w.w x = 1) (τ : GK)
    (hτ : ab τ = localReciprocity H D.w.w (eta Kˣ x)) :
    res A τ = _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) := by
  rw [localReciprocity_apply] at hτ
  have hF := residueFrobeniusPower_of_uniformizer_artin D.w.w x hx τ hτ
  have hcard : D.w.w.asIdeal.absNorm = Nat.card k :=
    (D.w.w.natCard_residueField_adicCompletionIntegers_eq_absNorm («K» := H)).symm
  apply AlgEquiv.ext
  intro a
  obtain ⟨y, rfl⟩ := A.surj a
  obtain ⟨z, hz⟩ := A.dense.exists_dist_lt (y : A.C) zero_lt_one
  have hdist : ‖A.emb z - (y : A.C)‖ < 1 := by
    simpa only [dist_comm (y : A.C), dist_eq_norm] using hz
  have hnorm : ‖A.emb z‖ ≤ 1 := by
    calc
      ‖A.emb z‖ = ‖(A.emb z - (y : A.C)) + (y : A.C)‖ := by rw [sub_add_cancel]
      _ ≤ max ‖A.emb z - (y : A.C)‖ ‖(y : A.C)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hdist.le y.property
  let Y : normedFieldPlus A.C := ⟨A.emb z, hnorm⟩
  have hY : A.red Y = A.red y := by
    rw [← sub_eq_zero, ← map_sub, A.kernel]
    exact hdist
  obtain ⟨Z, hZ, hred⟩ := res_spec A τ z Y rfl
  have hn := hF z ((localIntegral_iff_bound A z).mpr hnorm)
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one, hcard] at hn
  let b := τ z - z ^ Nat.card k
  have hb : ‖A.emb b‖ < 1 := by
    apply lt_of_le_of_ne ((localIntegral_iff_bound A b).mp hn.1)
    intro he
    have hb0 : b ≠ 0 := by
      intro hzero
      rw [hzero, map_zero, norm_zero] at he
      exact zero_ne_one he
    apply hn.2 b⁻¹ (inv_mul_cancel₀ hb0)
    apply (localIntegral_iff_bound A b⁻¹).mpr
    rw [map_inv₀, norm_inv, he, inv_one]
  have he : A.red Z = A.red (Y ^ Nat.card k) := by
    rw [← sub_eq_zero, ← map_sub, A.kernel]
    simpa only [b, map_sub, map_pow, hZ, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow] using hb
  rw [_root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card,
    ← hY, ← hred, he, map_pow]

open Polynomial IntermediateField in
private theorem arithmetic_frobenius_generates [Fintype k] :
    (Subgroup.zpowers
      (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))).topologicalClosure = ⊤ := by
  have hfix : fixedField (Subgroup.zpowers
      (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [mem_fixedField_zpowers_iff, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hx
    have hroot : ((Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).map
        (algebraMap k (AlgebraicClosure k))).IsRoot x := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow,
        eval_X, Nat.card_eq_fintype_card, hx, sub_self]
    have hsplit : (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).Splits := splits_X_pow_nat_card_sub_X
    exact IntermediateField.mem_bot.mpr
      (hsplit.mem_range_of_isRoot (X_pow_sub_X_ne_zero Finite.one_lt_card) hroot)
  rw [← fixingSubgroup_fixedField_eq_topologicalClosure, hfix, fixingSubgroup_bot]

private theorem xiPowers_on_frobenius_ne_one [Fintype k] :
    xiPowers c D (degree D (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) ≠
      1 := by
  let f := (xiPowers c D).comp (degree D).toContinuousMonoidHom
  intro h
  have hker : IsClosed (f.toMonoidHom.ker : Set Gk) := isClosed_singleton.preimage f.continuous
  have hle := (Subgroup.zpowers (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k
    (AlgebraicClosure k))).topologicalClosure_minimal (Subgroup.zpowers_le.mpr h) hker
  rw [arithmetic_frobenius_generates] at hle
  let s := (degree D).symm (intZ (Multiplicative.ofAdd (1 : ℤ)))
  have hs : f s = 1 := hle (Subgroup.mem_top s)
  have hpow : xiPowers c D (intZ (Multiplicative.ofAdd (1 : ℤ))) = eta Eˣ (localXi c D) :=
    (xiPowers_apply c D 1).trans (congrArg (eta Eˣ) (zpow_one (localXi c D)))
  have hs' : xiPowers c D (intZ (Multiplicative.ofAdd (1 : ℤ))) = 1 :=
    (congrArg (xiPowers c D) ((degree D).apply_symm_apply _)).symm.trans hs
  have hξ : eta Eˣ (localXi c D) = 1 := hpow.symm.trans hs'
  have hunit : localXi c D = 1 := by
    apply ClassFieldTheory.injective_artinMap E
    simp only [← localReciprocity_apply F D.v, hξ, map_one]
  have hpos : 0 < localDegree D.v := by
    rw [localDegree_eq_orderOf_sigma g]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hval : adicOrd D.v (localXi c D : E) = localDegree D.v :=
    adicOrd_normParameter c _ (xiInteger_spec c D)
  rw [hunit, Units.val_one, adicOrd, map_one, WithZero.log_one, neg_zero] at hval
  omega

private theorem uniformizer_norm_ne_xi [Algebra E K] (h : IsCompatibleCompletion D.v D.w.w D.loc) :
    ∃ x : Kˣ, adicOrd D.w.w (x : K) = 1 ∧ Algebra.norm E (x : K) ≠ (localXi c D : E) := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  have hπval := D.w.w.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ
  have hπord : adicOrd D.w.w (π : K) = 1 := by
    rw [adicOrd, hπval, WithZero.log_exp, neg_neg]
  by_cases hn : Algebra.norm E (π : K) = (localXi c D : E)
  · let q := Nat.card k
    let a : V := (q : V) + 1
    have hred : IsLocalRing.residue V a = 1 := by
      simp only [a, q, map_add, map_natCast, map_one, Nat.card_eq_fintype_card,
        _root_.FiniteField.cast_card_eq_zero, zero_add]
    obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (hred ▸ one_ne_zero)
    let b := Units.map (D.w.w.adicCompletionIntegers H).subtype.toMonoidHom u
    have hb : (b : K) = (q : K) + 1 := by
      show (D.w.w.adicCompletionIntegers H).subtype (u : V) = _
      rw [hu, map_add, map_natCast, map_one]
    have hbval : Valued.v (b : K) = 1 :=
      (HeightOneSpectrum.adicCompletionIntegers.integers H D.w.w).valuation_unit u
    refine ⟨π * b, ?_, ?_⟩
    · rw [adicOrd, Units.val_mul, map_mul, hbval, mul_one, hπval, WithZero.log_exp, neg_neg]
    · rw [Units.val_mul, map_mul, hn, hb]
      have hdeg : 0 < Module.finrank E K := (localDegree_spec D h).2.2.symm ▸ (localDegree_spec D h).2.1
      have hnorm : Algebra.norm E ((q : K) + 1) ≠ 1 := by
        have hq : 0 < q := Nat.card_pos
        rw [← Nat.cast_succ, Algebra.norm_natCast]
        exact_mod_cast (Nat.one_lt_pow hdeg.ne' (by omega : 1 < q + 1)).ne'
      exact fun he ↦ hnorm (mul_left_cancel₀ (localXi c D).ne_zero (he.trans (mul_one _).symm))
  · exact ⟨π, hπord, hn⟩

end

/-- Simultaneous nontriviality of the norm, the degree correction and
the diagonal unit on a lift with nonzero valuation. -/
theorem diagonal_example (e : Pinned p) :
    ∃ ι : E →+* K, letI := ι.toAlgebra
      IsCompatibleCompletion D.v D.w.w D.loc ∧
      ∃ (x : Kˣ) (τ : GK) (u : Oˣ), adicOrd D.w.w x = 1 ∧
        ab τ = localReciprocity H D.w.w (eta Kˣ x) ∧ degree D (res A τ) ≠ 1 ∧
        xiPowers c D (degree D (res A τ)) ≠ 1 ∧
        ((u : O) : E) = Algebra.norm E (x : K) / (localXi c D : E) ∧
        theta p (p.fromη (diagonal e τ)) =
          eta Eˣ (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u) ∧
        theta p (p.fromη (diagonal e τ)) ≠ 1 := by
  obtain ⟨ι, hι⟩ := exists_isCompatibleCompletion D.loc
  refine ⟨ι, ?_⟩
  let : Algebra E K := ι.toAlgebra
  refine ⟨hι, ?_⟩
  obtain ⟨x, hx, hnorm⟩ := uniformizer_norm_ne_xi (c := c) hι
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (localReciprocity H D.w.w (eta Kˣ x))
  let : Fintype k := Fintype.ofFinite k
  have hp : xiPowers c D (degree D (res A τ)) ≠ 1 := by
    rw [artin_residue_frobenius A x hx τ hτ]
    exact xiPowers_on_frobenius_ne_one
  have hd : degree D (res A τ) ≠ 1 := fun hd ↦ hp (hd ▸ map_one (xiPowers c D))
  obtain ⟨u, hu, hθ⟩ := diagonal_character e hι x τ hτ
  rw [hx, zpow_one] at hu
  refine ⟨x, τ, u, hx, hτ, hd, hp, hu, hθ, fun h ↦ ?_⟩
  have he : Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom u = 1 := by
    apply TauCeti.ClassFieldTheory.injective_artinMap E
    simp only [← localReciprocity_apply F D.v, hθ.symm.trans h, map_one]
  have he' : ((u : O) : E) = 1 := congrArg (fun y : Eˣ ↦ (y : E)) he
  exact hnorm ((div_eq_iff (localXi c D).ne_zero).mp (hu.symm.trans he') |>.trans (one_mul _))

end Masullo.PartIV.Chapter1.LocalGlobalComparison
