module

public import Masullo.PartIV.Chapter1.ScalarGlobalCFTIdeles
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Masullo.PartIV.Chapter1.ScalarGlobalCFTExamples_Imports

/-! Complete Example IV.1.9.3.2 and Remark IV.1.9.3.3. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.ScalarGlobalCFT

open NumberField IsDedekindDomain
open ProfiniteGrp.ProfiniteCompletion

section Rational

open scoped nonZeroDivisors

local notation "Iq" => IdeleGroup (𝓞 ℚ) ℚ
local notation "Ifq" => (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ
local notation "Zunits" => FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ
local notation "Pos" => Units.posSubgroup ℚ
local notation "PosHat" => completion (GrpCat.of Pos)

/-- Paper: Complete Example IV.1.9.3.2, p. 404. The positive rationals equipped with
the discrete topology, matching the order factor of the finite idèles. -/
def DiscretePosRat : Type := Units.posSubgroup ℚ

instance instCommGroupDiscretePosRat : CommGroup DiscretePosRat :=
  inferInstanceAs (CommGroup (Units.posSubgroup ℚ))

instance instTopologyDiscretePosRat : TopologicalSpace DiscretePosRat := ⊥

instance instDiscreteTopologyDiscretePosRat : DiscreteTopology DiscretePosRat := ⟨rfl⟩

/-- The underlying positive rational unit of an element of `DiscretePosRat`. -/
def DiscretePosRat.toPos : DiscretePosRat ≃* Units.posSubgroup ℚ :=
  MulEquiv.refl (Units.posSubgroup ℚ)

local instance instScalarCFTRationalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section

open scoped RestrictedProduct

private def valuationUnitsEquiv {K : Type*} [Field K] [TopologicalSpace K]
    [ContinuousMul K] (A : ValuationSubring K) : A.unitGroup ≃ₜ* Aˣ where
  __ := A.unitGroupMulEquiv
  continuous_toFun := Continuous.of_coeHom_comp (f := A.unitGroupMulEquiv.toMonoidHom) <|
    (Units.continuous_val.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_subtypeVal.units_map A.subtype.toMonoidHom).subtype_mk _

private theorem rational_local_units :
    ∃ e : Zunits ≃ₜ* (∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ).unitGroup),
      ∀ u v, (e u v).val = FiniteAdeleRing.unitsProj ℚ v u.val := by
  let E := FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 ℚ) ℚ
  have hv (v : HeightOneSpectrum (𝓞 ℚ)) (u : (v.adicCompletion ℚ)ˣ) :
      u ∈ (v.adicCompletionIntegers ℚ).unitGroup ↔ Valued.v u.val = 1 :=
    Valuation.mem_unitGroup_iff _ Valued.v _
  have hm (u : Zunits) (v : HeightOneSpectrum (𝓞 ℚ)) :
      FiniteAdeleRing.unitsProj ℚ v u.val ∈ (v.adicCompletionIntegers ℚ).unitGroup := by
    rw [hv, FiniteAdeleRing.coe_unitsProj_apply]
    exact FiniteAdeleRing.mem_integralUnits_iff.1 u.property v
  let f : Zunits →* (∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ).unitGroup) :=
    MonoidHom.pi fun v ↦ ((FiniteAdeleRing.unitsProj ℚ v).comp (Zunits).subtype).codRestrict
      (v.adicCompletionIntegers ℚ).unitGroup (fun u ↦ hm u v)
  have hf (u : Zunits) (v : HeightOneSpectrum (𝓞 ℚ)) :
      (f u v).val = FiniteAdeleRing.unitsProj ℚ v u.val := rfl
  have hc : Continuous f := continuous_pi fun v ↦
    ((FiniteAdeleRing.continuous_unitsProj (K := ℚ) v).comp continuous_subtypeVal).subtype_mk
      (fun u ↦ hm u v)
  have hp (u : Ifq) (v : HeightOneSpectrum (𝓞 ℚ)) :
      FiniteAdeleRing.unitsProj ℚ v u = E u v :=
    Units.ext ((FiniteAdeleRing.coe_unitsProj_apply v u).trans
      (FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply u v).symm)
  have hbij : Function.Bijective f := by
    constructor
    · intro u u' h
      apply Subtype.ext
      apply E.injective
      refine RestrictedProduct.ext _ _ fun v ↦ ?_
      exact ((hf u v).trans (hp u.val v)).symm.trans
        ((congrArg (fun x ↦ (x v).val) h).trans ((hf u' v).trans (hp u'.val v)))
    · intro x
      let y : Πʳ v : HeightOneSpectrum (𝓞 ℚ),
          [(v.adicCompletion ℚ)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers ℚ)).units] :=
        ⟨fun v ↦ (x v).val, Filter.Eventually.of_forall fun v ↦
          HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.2
            ((hv v _).1 (x v).property)⟩
      have hy : E.symm y ∈ Zunits := FiniteAdeleRing.mem_integralUnits_iff.2 fun v ↦ by
        rw [FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply]
        exact (hv v _).1 (x v).property
      let u : Zunits := ⟨E.symm y, hy⟩
      exact ⟨u, funext fun v ↦ Subtype.ext
        ((hf u v).trans ((hp u.val v).trans (congrArg (fun z ↦ z v) (E.apply_symm_apply y))))⟩
  have : ∀ v : HeightOneSpectrum (𝓞 ℚ), CompactSpace (v.adicCompletionIntegers ℚ) := fun v ↦
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).symm.toHomeomorph.compactSpace
  have : CompactSpace Zunits :=
    isCompact_iff_compactSpace.1 (TauCeti.isCompact_integralUnits (𝓞 ℚ) ℚ)
  let e := ContinuousMulEquiv.ofBijectiveOfCompact f hc hbij
  refine ⟨e, fun u v ↦ ?_⟩
  exact (congrArg (fun x ↦ (x u v).val)
    (ContinuousMulEquiv.coe_ofBijectiveOfCompact f hc hbij)).trans (hf u v)

end

/-- Paper: Complete Example IV.1.9.3.2, p. 404. The rational finite integral
units are the units of the profinite integers. The isomorphism is specified
place by place via the p-adic completion of ℚ. -/
theorem rational_integral_units :
    ∃ e : Zunits ≃ₜ* (∀ p : Nat.Primes, (PadicInt p.val)ˣ),
      ∀ (p : Nat.Primes) (v : HeightOneSpectrum (𝓞 ℚ)), (p.val : 𝓞 ℚ) ∈ v.asIdeal →
        ∃ i : v.adicCompletion ℚ ≃+* ℚ_[p.val], IsHomeomorph i ∧ ∀ u : Zunits,
          i (u.val.val v) = ((e u p).val : ℚ_[p.val]) := by
  let q := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  obtain ⟨f, hf⟩ := rational_local_units
  let reindex :
      (∀ v : HeightOneSpectrum (𝓞 ℚ), (v.adicCompletionIntegers ℚ).unitGroup) ≃ₜ*
        (∀ p : Nat.Primes, ((q.symm p).adicCompletionIntegers ℚ).unitGroup) :=
    { (Homeomorph.piCongrLeft q.symm).symm with map_mul' := fun _ _ ↦ rfl }
  let g (p : Nat.Primes) :
      ((q.symm p).adicCompletionIntegers ℚ).unitGroup ≃ₜ* (PadicInt p.val)ˣ :=
    let e := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm
    (valuationUnitsEquiv _).trans
      (Units.mapContinuousMulEquiv { e.toHomeomorph with map_mul' := e.map_mul })
  let localEquiv :
      (∀ p : Nat.Primes, ((q.symm p).adicCompletionIntegers ℚ).unitGroup) ≃ₜ*
        (∀ p : Nat.Primes, (PadicInt p.val)ˣ) :=
    { Homeomorph.piCongrRight (fun p ↦ (g p).toHomeomorph) with
      map_mul' := fun x y ↦ funext fun p ↦ (g p).map_mul (x p) (y p) }
  refine ⟨f.trans (reindex.trans localEquiv), fun p v hv ↦ ?_⟩
  have hd : Rat.HeightOneSpectrum.natGenerator v ∣ p.val :=
    (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).2 (by
      rw [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))]
      exact Ideal.mem_map_of_mem _ hv)
  have hq : q v = p := Subtype.ext <|
    (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) p.property).1 hd
  have h : q.symm p = v := q.symm_apply_eq.2 hq.symm
  subst v
  let i := (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm
  refine ⟨i.toRingEquiv, i.toHomeomorph.isHomeomorph, fun u ↦ ?_⟩
  let a := (valuationUnitsEquiv _) (f u (q.symm p))
  have ha : ((a.val : (q.symm p).adicCompletionIntegers ℚ) :
      (q.symm p).adicCompletion ℚ) = u.val.val (q.symm p) :=
    (congrArg Units.val (hf u (q.symm p))).trans
      (FiniteAdeleRing.coe_unitsProj_apply (q.symm p) u.val)
  exact (congrArg i ha.symm).trans
    (PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) p a.val).symm

section

private theorem rational_positive_principal_bijective :
    Function.Bijective ((toPrincipalIdeal (𝓞 ℚ) ℚ).comp
      ((Units.posSubgroup ℚ).subtype.comp DiscretePosRat.toPos.toMonoidHom)) := by
  constructor
  · apply (injective_iff_map_eq_one _).2
    intro a ha
    let b := (DiscretePosRat.toPos a).val
    obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff b).1 ha
    have hb : 0 < (b : ℚ) := (DiscretePosRat.toPos a).property
    have hv : (b : ℚ) = ((Units.mapEquiv Rat.ringOfIntegersEquiv u : ℤˣ) : ℤ) :=
      (congrArg Units.val hu).symm.trans (Rat.ringOfIntegersEquiv_apply_coe u.val).symm
    apply DiscretePosRat.toPos.injective
    apply Subtype.ext
    apply Units.ext
    rcases Int.units_eq_one_or (Units.mapEquiv Rat.ringOfIntegersEquiv u) with h | h
    · simpa only [h, Units.val_one, Int.cast_one, map_one, OneMemClass.coe_one] using hv
    · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hv
      exact (not_lt_of_ge (by rw [hv]; norm_num) hb).elim
  · intro I
    obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff I.val).1 inferInstance
    have hn : x ≠ 0 := fun h ↦ I.ne_zero (by
      rw [hx, h, map_zero])
    let b := Units.mk0 x hn
    have hI : toPrincipalIdeal (𝓞 ℚ) ℚ b = I :=
      toPrincipalIdeal_eq_iff.2 hx.symm
    rcases lt_or_gt_of_ne hn with h | h
    · refine ⟨DiscretePosRat.toPos.symm ⟨-b, neg_pos.2 h⟩, ?_⟩
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, Subgroup.subtype_apply, FractionalIdeal.toPrincipalIdeal_neg]
        using hI
    · refine ⟨DiscretePosRat.toPos.symm ⟨b, h⟩, ?_⟩
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, Subgroup.subtype_apply] using hI

private theorem exists_valuationSplit {A G J : Type*} [Group A] [CommGroup G] [Group J]
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace J] [DiscreteTopology J] (s : A →* G) (q : G →* J)
    (hq : Continuous q) (hs : Function.Bijective (q.comp s)) (U : Subgroup G) (hU : q.ker = U) :
    ∃ e : G ≃ₜ* A × U, ∀ a u, e (s a * u.val) = (a, u) := by
  let f : A × U →* G :=
    { toFun := fun x ↦ s x.1 * x.2.val
      map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one, OneMemClass.coe_one, mul_one]
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul, mul_mul_mul_comm] }
  let k := MulEquiv.ofBijective (q.comp s) hs
  have hu (u : U) : q u.val = 1 := MonoidHom.mem_ker.1 (hU ▸ u.property)
  have hqf (a : A) (u : U) : q (f (a, u)) = k a := by
    exact (map_mul q _ _).trans (by rw [hu, mul_one]; rfl)
  have hfs : Function.Surjective f := by
    intro x
    let a := k.symm (q x)
    have ha : q (s a) = q x := k.apply_symm_apply (q x)
    have hx : (s a)⁻¹ * x ∈ U := by
      rw [← hU, MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
    exact ⟨(a, ⟨_, hx⟩), mul_inv_cancel_left _ _⟩
  have hfi : Function.Injective f := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    have hab : a = b := k.injective ((hqf a u).symm.trans ((congrArg q h).trans (hqf b v)))
    subst b
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  let e := MulEquiv.ofBijective f ⟨hfi, hfs⟩
  have hfst (x : G) : (e.symm x).1 = k.symm (q x) := by
    apply k.injective
    rw [k.apply_symm_apply]
    rw [← hqf (e.symm x).1 (e.symm x).2]
    exact congrArg q (e.apply_symm_apply x)
  have hsnd (x : G) : ((e.symm x).2 : G) = (s (k.symm (q x)))⁻¹ * x := by
    rw [← hfst]
    exact eq_inv_mul_of_mul_eq (e.apply_symm_apply x)
  have hcont : Continuous (fun x ↦ (s (k.symm (q x)))⁻¹ * x) :=
    ((continuous_of_discreteTopology (f := fun j ↦ (s (k.symm j))⁻¹)).comp hq).mul
      continuous_id
  have hmem (x : G) : (s (k.symm (q x)))⁻¹ * x ∈ U := by
    rw [← hsnd]
    exact (e.symm x).2.property
  refine ⟨{ e.symm with
    continuous_toFun := continuous_prodMk.mpr
      ⟨(continuous_of_discreteTopology.comp hq).congr (fun x ↦ (hfst x).symm),
        (hcont.subtype_mk hmem).congr (fun x ↦ Subtype.ext (hsnd x).symm)⟩
    continuous_invFun := (continuous_of_discreteTopology.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd) }, fun a u ↦ e.symm_apply_apply (a, u)⟩

end

/-- Paper: Complete Example IV.1.9.3.2, p. 404. A finite idèle is uniquely a
positive rational times an integral idèle. -/
theorem existsUnique_rationalSplit :
    ∃! e : Ifq ≃ₜ* DiscretePosRat × Zunits, ∀ (a : DiscretePosRat) (u : Zunits),
      e (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (DiscretePosRat.toPos a).val * u.val) = (a, u) :=
  by
    let q := FiniteAdeleRing.toFractionalIdeal (R := 𝓞 ℚ) (K := ℚ)
    let s := (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ).comp
      ((Units.posSubgroup ℚ).subtype.comp DiscretePosRat.toPos.toMonoidHom)
    let : TopologicalSpace (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ := ⊥
    have : DiscreteTopology (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ := ⟨rfl⟩
    have hq : Continuous q :=
      (TauCeti.isLocallyConstant_toFractionalIdeal (𝓞 ℚ) ℚ).continuous
    have hs : Function.Bijective (q.comp s) := by
      simpa only [q, s, MonoidHom.coe_comp, Function.comp_def,
        FiniteAdeleRing.toFractionalIdeal_unitEmbedding] using rational_positive_principal_bijective
    obtain ⟨e, he⟩ := exists_valuationSplit s q hq hs Zunits FiniteAdeleRing.ker_toFractionalIdeal
    refine ⟨e, he, fun f hf ↦ ?_⟩
    apply ContinuousMulEquiv.ext
    intro x
    obtain ⟨⟨a, u⟩, rfl⟩ := e.symm.surjective x
    have hx : e.symm (a, u) = s a * u.val := e.symm_apply_eq.2 (he a u).symm
    rw [hx]
    exact (hf a u).trans (he a u).symm

/-- Paper: Complete Example IV.1.9.3.2, p. 404. Split off the positive rational
with exactly the given orders at all primes. -/
def rationalSplit : Ifq ≃ₜ* DiscretePosRat × Zunits :=
  existsUnique_rationalSplit.exists.choose

section

private theorem rationalSplit_mul (a : DiscretePosRat) (u : Zunits) :
    rationalSplit (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (DiscretePosRat.toPos a).val * u.val) =
      (a, u) :=
  existsUnique_rationalSplit.exists.choose_spec a u

end

/-- Paper: Complete Example IV.1.9.3.2, p. 404. The two factors recover the idèle. -/
theorem rationalSplit_apply (x : Ifq) :
    FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (DiscretePosRat.toPos (rationalSplit x).1).val *
      (rationalSplit x).2.val = x := by
  apply rationalSplit.injective
  exact rationalSplit_mul (rationalSplit x).1 (rationalSplit x).2

section

local notation "RealPlaces" => {w : InfinitePlace ℚ // w.IsReal}

private def ratRealPlace : RealPlaces := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩

private theorem rational_finite_completion :
    ∃ e : Hat Ifq ≃ₜ* PosHat × Zunits, ∀ x : Ifq,
      e (eta Ifq x) =
        (etaFn (GrpCat.of Pos) (DiscretePosRat.toPos (rationalSplit x).1), (rationalSplit x).2) := by
  obtain ⟨unitEquiv, _⟩ := rational_integral_units
  have : CompactSpace Zunits := unitEquiv.symm.toHomeomorph.compactSpace
  have : TotallyDisconnectedSpace Zunits :=
    unitEquiv.toHomeomorph.isEmbedding.isTotallyDisconnected_range.1
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let etaPos := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Pos)).hom
  let s := (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ).comp (Units.posSubgroup ℚ).subtype
  let f : Ifq →ₜ* PosHat × Zunits :=
    { toMonoidHom :=
        ((etaPos.comp DiscretePosRat.toPos.toMonoidHom).prodMap (MonoidHom.id Zunits)).comp
          rationalSplit.toMonoidHom
      continuous_toFun :=
        ((continuous_of_discreteTopology (f := fun a : DiscretePosRat ↦
          etaPos (DiscretePosRat.toPos a))).comp rationalSplit.continuous.fst).prodMk
          rationalSplit.continuous.snd }
  let g := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Pos (Hat Ifq)).symm
    ((eta Ifq).comp s)
  let b : PosHat × Zunits → Hat Ifq := fun x ↦ g x.1 * eta Ifq x.2.val
  have hb : Continuous b := (g.continuous_toFun.comp continuous_fst).mul
    (((continuous_eta Ifq).comp continuous_subtypeVal).comp continuous_snd)
  have hleft : Function.LeftInverse b (lift f) := by
    have he (x : Ifq) : b (lift f (eta Ifq x)) = eta Ifq x := by
      rw [lift_eta]
      have hg := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn
        Pos (Hat Ifq) ((eta Ifq).comp s) (DiscretePosRat.toPos (rationalSplit x).1)
      exact (congrArg (· * eta Ifq (rationalSplit x).2.val) hg).trans
        ((map_mul (eta Ifq) _ _).symm.trans (congrArg (eta Ifq) (rationalSplit_apply x)))
    exact congrFun ((denseRange_eta Ifq).equalizer (hb.comp (lift f).continuous_toFun)
      continuous_id (funext he))
  have hright : Function.RightInverse b (lift f) := by
    let d : Pos × Zunits → PosHat × Zunits :=
      Prod.map (etaFn (GrpCat.of Pos)) id
    have hd : DenseRange d := (ProfiniteGrp.ProfiniteCompletion.denseRange
      (G := GrpCat.of Pos)).prodMap denseRange_id
    have he (x : Pos × Zunits) : lift f (b (d x)) = d x := by
      have hg := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn
        Pos (Hat Ifq) ((eta Ifq).comp s) x.1
      have hbx : b (d x) = eta Ifq (s x.1 * x.2.val) :=
        (congrArg (· * eta Ifq x.2.val) hg).trans (map_mul (eta Ifq) _ _).symm
      have hx : rationalSplit (s x.1 * x.2.val) = (DiscretePosRat.toPos.symm x.1, x.2) :=
        (congrArg (fun y ↦ rationalSplit (s y * x.2.val))
          (DiscretePosRat.toPos.apply_symm_apply x.1)).symm.trans (rationalSplit_mul _ _)
      rw [hbx, lift_eta]
      exact (congrArg (fun y : DiscretePosRat × Zunits ↦
        (etaPos (DiscretePosRat.toPos y.1), y.2)) hx).trans
          (Prod.ext (congrArg etaPos (DiscretePosRat.toPos.apply_symm_apply x.1)) rfl)
    exact congrFun (hd.equalizer ((lift f).continuous_toFun.comp hb) continuous_id (funext he))
  exact ⟨{ toFun := lift f, invFun := b, left_inv := hleft, right_inv := hright
           map_mul' := (lift f).map_mul, continuous_toFun := (lift f).continuous_toFun
           continuous_invFun := hb }, lift_eta f⟩

end

/-- Paper: Complete Example IV.1.9.3.2, p. 404. Completion gives triples of a
completed positive rational, a profinite integer unit, and the real sign. -/
theorem existsUnique_rationalTriple :
    ∃! e : Hat Iq ≃ₜ* PosHat × Zunits × ℤˣ, ∀ x : Iq,
      let a := rationalSplit (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ x)
      (e (eta Iq x)).1 = etaFn (GrpCat.of Pos) (DiscretePosRat.toPos a.1) ∧
      (e (eta Iq x)).2.1 = a.2 ∧
      ∀ w : {w : InfinitePlace ℚ // w.IsReal},
        (e (eta Iq x)).2.2 = (signSplit ℚ (eta Iq x)).2 w := by
  let w₀ := ratRealPlace
  let : Unique {w : InfinitePlace ℚ // w.IsReal} := ⟨⟨w₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let ev : ({w : InfinitePlace ℚ // w.IsReal} → ℤˣ) ≃ₜ* ℤˣ :=
    { Homeomorph.piUnique (fun _ : {w : InfinitePlace ℚ // w.IsReal} ↦ ℤˣ) with
      map_mul' := fun _ _ ↦ rfl }
  obtain ⟨f, hf⟩ := rational_finite_completion
  let assoc : ((PosHat × Zunits) × ℤˣ) ≃ₜ* PosHat × Zunits × ℤˣ :=
    { Homeomorph.prodAssoc _ _ _ with map_mul' := fun _ _ ↦ rfl }
  let e := (signSplit ℚ).trans ((f.prodCongr ev).trans assoc)
  have he (x : Iq) : e (eta Iq x) =
      (etaFn (GrpCat.of Pos) (DiscretePosRat.toPos
        (rationalSplit (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ x)).1),
        (rationalSplit (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ x)).2,
        (signSplit ℚ (eta Iq x)).2 w₀) := by
    simp only [e, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.prodCongr_apply]
    exact congrArg (fun y : PosHat × Zunits ↦ (y.1, y.2, (signSplit ℚ (eta Iq x)).2 w₀))
      (((congrArg f (signSplit_apply ℚ x).1)).trans (hf _))
  refine ⟨e, fun x ↦ ⟨congrArg Prod.fst (he x), congrArg (fun y ↦ y.2.1) (he x), ?_⟩,
    fun g hg ↦ ?_⟩
  · intro w
    exact (congrArg (fun y ↦ y.2.2) (he x)).trans
      (congrArg (signSplit ℚ (eta Iq x)).2 (Subsingleton.elim w₀ w))
  · apply DFunLike.coe_injective
    exact (denseRange_eta Iq).equalizer g.continuous e.continuous <|
      funext fun x ↦ (Prod.ext (hg x).1 (Prod.ext (hg x).2.1 ((hg x).2.2 w₀))).trans
        (he x).symm

/-- Paper: Complete Example IV.1.9.3.2, p. 404. The completed triple coordinates. -/
def rationalTriple : Hat Iq ≃ₜ* PosHat × Zunits × ℤˣ :=
  existsUnique_rationalTriple.exists.choose

/-- Paper: Complete Example IV.1.9.3.2, p. 404. On an actual idèle the
first two coordinates come from the finite decomposition and the third is the sign. -/
theorem rationalTriple_apply (x : Iq) (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let a := rationalSplit (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ x)
    rationalTriple (eta Iq x) =
      (etaFn (GrpCat.of Pos) (DiscretePosRat.toPos a.1), a.2, (signSplit ℚ (eta Iq x)).2 w) :=
  by
    have h := existsUnique_rationalTriple.exists.choose_spec x
    exact Prod.ext h.1 (Prod.ext h.2.1 (h.2.2 w))

/-- Paper: Complete Example IV.1.9.3.2, p. 404. Embed the sign diagonally
into the profinite integer units. -/
@[expose] def integralSign : ℤˣ →* Zunits :=
  (diagonalUnits ℚ).comp (Units.map (Int.castRingHom (𝓞 ℚ)).toMonoidHom)

section

private def intSignToRat : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom

private theorem intSignToRat_neg_one : intSignToRat (-1) = -1 := by
  apply Units.ext
  exact (Int.cast_neg (R := ℚ) 1).trans (congrArg Neg.neg Int.cast_one)

private theorem integralSign_val (ε : ℤˣ) :
    (integralSign ε).val = FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (intSignToRat ε) := by
  apply congrArg (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ)
  apply Units.ext
  exact eq_intCast ((algebraMap (𝓞 ℚ) ℚ).comp (Int.castRingHom (𝓞 ℚ))) ε.val

private theorem rational_signed_surjective :
    Function.Surjective (fun x : Pos × ℤˣ ↦ x.1.val * intSignToRat x.2) := by
  intro b
  rcases lt_or_gt_of_ne b.ne_zero with h | h
  · refine ⟨(⟨-b, neg_pos.2 h⟩, -1), ?_⟩
    simp only [intSignToRat_neg_one, mul_neg, mul_one, neg_neg]
  · exact ⟨(⟨b, h⟩, 1), by simp only [map_one, mul_one]⟩

private theorem principal_eta (b : ℚˣ) :
    jHat ℚ (etaFn (GrpCat.of ℚˣ) b) = eta Iq (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ b) := by
  let x := IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ b
  apply (signSplit ℚ).injective
  rw [jHat_apply]
  refine Prod.ext ?_ (funext fun w ↦ ?_)
  · rw [(signSplit_apply ℚ x).1, IdeleGroup.toFiniteIdele_unitEmbedding]
    rfl
  · have hiff : (signSplit ℚ (eta Iq x)).2 w = 1 ↔ (j ℚ b).2 w = 1 := by
      have hval : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.property (x.val.1 w.val) =
          InfinitePlace.embedding_of_isReal w.property (b : ℚ) := by
        rw [show x.val = algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (b : ℚ) from
          IdeleGroup.val_unitEmbedding_apply (𝓞 ℚ) ℚ b, AdeleRing.algebraMap_fst_apply]
        exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.property
          ((WithAbs.equiv w.val.val).symm (b : ℚ))
      exact ((signSplit_apply ℚ x).2 w).trans <|
        (congrArg (fun r : ℝ ↦ 0 < r) hval).to_iff.trans
          (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff b w).symm
    rcases Int.units_eq_one_or ((j ℚ b).2 w) with h | h
    · exact h.trans (hiff.2 h).symm
    · have hn : (signSplit ℚ (eta Iq x)).2 w ≠ 1 := fun hw ↦
        (show (-1 : ℤˣ) ≠ 1 by decide) (h.symm.trans (hiff.1 hw))
      exact h.trans ((Int.units_eq_one_or _).resolve_left hn).symm

private theorem rationalTriple_signed (a : Pos) (ε : ℤˣ) :
    rationalTriple (jHat ℚ (etaFn (GrpCat.of ℚˣ) (a.val * intSignToRat ε))) =
      (etaFn (GrpCat.of Pos) a, integralSign ε, ε) := by
  let b := a.val * intSignToRat ε
  have hj := principal_eta b
  have hf : rationalSplit (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ b)) =
      (DiscretePosRat.toPos.symm a, integralSign ε) := by
    rw [IdeleGroup.toFiniteIdele_unitEmbedding]
    simpa only [b, map_mul, MulEquiv.apply_symm_apply, integralSign_val] using
      rationalSplit_mul (DiscretePosRat.toPos.symm a) (integralSign ε)
  have hs : (j ℚ b).2 ratRealPlace = ε := by
    have ha : 0 < (a.val : ℚ) := a.property
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff b ratRealPlace).2 ?_
      simpa only [b, map_one, mul_one, eq_ratCast, Rat.cast_pos] using ha
    · refine (TauCeti.GlobalNumberFields.signHom_apply_eq_neg_one_iff b ratRealPlace).2 ?_
      simpa only [b, intSignToRat_neg_one, mul_neg, mul_one, Units.val_neg, eq_ratCast,
        Rat.cast_neg, neg_lt_zero, Rat.cast_pos] using ha
  have hsign : (signSplit ℚ (eta Iq (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ b))).2 ratRealPlace = ε := by
    rw [← hj, jHat_apply]
    exact hs
  calc
    _ = rationalTriple (eta Iq (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ b)) :=
      congrArg rationalTriple hj
    _ = _ := by
      simpa only [hf, hsign, MulEquiv.apply_symm_apply] using
        rationalTriple_apply (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ b) ratRealPlace

end

/-- Paper: Complete Example IV.1.9.3.2, p. 404. The completed principal idèles
are precisely the triples (t, ε, ε). -/
theorem rational_principal (t : PosHat) (u : Zunits) (ε : ℤˣ) :
    (t, u, ε) ∈ Set.range (fun d ↦ rationalTriple (jHat ℚ d)) ↔ u = integralSign ε :=
  by
    let g := rationalTriple.toContinuousMonoidHom.comp (jHat ℚ)
    let f : completion (GrpCat.of ℚˣ) → PosHat × ℤˣ := fun d ↦ ((g d).1, (g d).2.2)
    have hgraph (d : completion (GrpCat.of ℚˣ)) : (g d).2.1 = integralSign (g d).2.2 := by
      refine congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of ℚˣ)).equalizer
        g.continuous_toFun.snd.fst
        ((continuous_of_discreteTopology (f := integralSign)).comp g.continuous_toFun.snd.snd) ?_) d
      funext b
      obtain ⟨⟨a, s⟩, rfl⟩ := rational_signed_surjective b
      exact (congrArg (fun x : PosHat × Zunits × ℤˣ ↦ x.2.1) (rationalTriple_signed a s)).trans
        (congrArg (fun x : PosHat × Zunits × ℤˣ ↦ integralSign x.2.2)
          (rationalTriple_signed a s)).symm
    have hclosed : IsClosed (Set.range f) :=
      (isCompact_range (g.continuous_toFun.fst.prodMk g.continuous_toFun.snd.snd)).isClosed
    let k : Pos × ℤˣ → PosHat × ℤˣ := Prod.map (etaFn (GrpCat.of Pos)) id
    have hd : DenseRange k := (ProfiniteGrp.ProfiniteCompletion.denseRange
      (G := GrpCat.of Pos)).prodMap denseRange_id
    have hr : Set.range k ⊆ Set.range f := by
      rintro _ ⟨⟨a, s⟩, rfl⟩
      exact ⟨etaFn (GrpCat.of ℚˣ) (a.val * intSignToRat s),
        congrArg (fun x : PosHat × Zunits × ℤˣ ↦ (x.1, x.2.2)) (rationalTriple_signed a s)⟩
    constructor
    · rintro ⟨d, hd⟩
      exact (congrArg (fun x : PosHat × Zunits × ℤˣ ↦ x.2.1) hd).symm.trans <|
        (hgraph d).trans (congrArg (fun x : PosHat × Zunits × ℤˣ ↦ integralSign x.2.2) hd)
    · intro hu
      obtain ⟨d, hd⟩ : (t, ε) ∈ Set.range f := by
        have hc := closure_mono hr
        rw [hd.closure_range, hclosed.closure_eq] at hc
        exact hc (Set.mem_univ _)
      have hε : (g d).2.2 = ε := congrArg Prod.snd hd
      have ht : (g d).1 = t := congrArg Prod.fst hd
      exact ⟨d, Prod.ext ht
        (Prod.ext ((hgraph d).trans ((congrArg integralSign hε).trans hu.symm)) hε)⟩

/-- The completed principal idèles form a normal subgroup. -/
theorem rational_principal_normal : (jHat ℚ).toMonoidHom.range.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have h : g * n = n * g := Subtype.ext (mul_comm _ _)
  rwa [h, mul_inv_cancel_right]

/-- Paper: Complete Example IV.1.9.3.2, p. 404. The quotient by the completed
principal idèles is the profinite integer unit group via (t,u,ε) ↦ u ε⁻¹. -/
theorem rational_quotient :
    letI := rational_principal_normal
    ∃ e : (Hat Iq ⧸ (jHat ℚ).toMonoidHom.range) ≃ₜ* Zunits,
      ∀ (t : PosHat) (u : Zunits) (ε : ℤˣ),
        e (QuotientGroup.mk (rationalTriple.symm (t, u, ε))) = u * (integralSign ε)⁻¹ :=
  by
    have := rational_principal_normal
    let strip : PosHat × Zunits × ℤˣ →ₜ* Zunits :=
      { toFun := fun x ↦ x.2.1 * (integralSign x.2.2)⁻¹
        map_one' := by simp only [Prod.snd_one, Prod.fst_one, map_one, inv_one, mul_one]
        map_mul' := fun x y ↦ by
          simp only [Prod.snd_mul, Prod.fst_mul, map_mul, mul_inv, mul_mul_mul_comm]
        continuous_toFun := continuous_fst.comp continuous_snd |>.mul <|
          ((continuous_of_discreteTopology (f := integralSign)).comp
            (continuous_snd.comp continuous_snd)).inv }
    let f := strip.comp rationalTriple.toContinuousMonoidHom
    have hsurj : Function.Surjective f := by
      intro u
      refine ⟨rationalTriple.symm (1, u, 1), ?_⟩
      simp only [f, ContinuousMonoidHom.coe_comp, Function.comp_apply,
        ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.apply_symm_apply,
        strip, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_one, inv_one,
        mul_one]
    have hker : (jHat ℚ).toMonoidHom.range = f.toMonoidHom.ker := by
      ext x
      have h₁ : x ∈ (jHat ℚ).toMonoidHom.range ↔
          rationalTriple x ∈ Set.range (fun d ↦ rationalTriple (jHat ℚ d)) :=
        ⟨fun ⟨d, hd⟩ ↦ ⟨d, congrArg rationalTriple hd⟩,
          fun ⟨d, hd⟩ ↦ ⟨d, rationalTriple.injective hd⟩⟩
      exact h₁.trans <| (rational_principal (rationalTriple x).1 (rationalTriple x).2.1
        (rationalTriple x).2.2).trans mul_inv_eq_one.symm
    let e := (Subgroup.quotientContinuousMulEquivOfEq hker).trans
      (f.quotientKerEquivOfSurjective hsurj)
    refine ⟨e, fun t u ε ↦ ?_⟩
    rw [ContinuousMulEquiv.trans_apply, Subgroup.quotientContinuousMulEquivOfEq_mk,
      ContinuousMonoidHom.quotientKerEquivOfSurjective_apply_mk]
    exact congrArg strip (rationalTriple.apply_symm_apply (t, u, ε))

/-- Sanity test for both coordinates of minus one. The real sign acts
nontrivially on the finite unit coordinate. -/
theorem rational_nonvacuous :
    integralSign (-1) ≠ 1 ∧
    rationalSplit (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-1)) =
      ((1 : DiscretePosRat), integralSign (-1)) ∧
    rationalTriple (jHat ℚ (etaFn (GrpCat.of ℚˣ) (-1))) = (1, integralSign (-1), -1) :=
  by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
      have h' : FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ (-1) = 1 := by
        simpa only [integralSign_val, intSignToRat_neg_one, OneMemClass.coe_one] using
          congrArg Subtype.val h
      have hv := congrArg (fun x : Ifq ↦ x.val v) h'
      have hmap (a : ℚˣ) :
          (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ a).val v =
            algebraMap ℚ (v.adicCompletion ℚ) a.val := rfl
      have he : algebraMap ℚ (v.adicCompletion ℚ) (-1) = algebraMap ℚ (v.adicCompletion ℚ) 1 :=
        (hmap (-1)).symm.trans (hv.trans (map_one _).symm)
      exact (show (-1 : ℚ) ≠ 1 by norm_num) ((algebraMap ℚ (v.adicCompletion ℚ)).injective he)
    · simpa only [map_one, OneMemClass.coe_one, one_mul, integralSign_val, intSignToRat_neg_one]
        using rationalSplit_mul 1 (integralSign (-1))
    · have h₁ : etaFn (GrpCat.of Pos) 1 = 1 :=
        map_one (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Pos)).hom
      simpa only [OneMemClass.coe_one, intSignToRat_neg_one, one_mul, h₁] using
        rationalTriple_signed (1 : Pos) (-1)

end Rational

section Kummer

variable (F : Type) [Field F] [NumberField F]

local notation "Powers" n => MonoidHom.range (powMonoidHom (α := Fˣ) n)

/-- Paper: Complete Remark IV.1.9.3.3, p. 404. The limit over positive
exponents ordered by divisibility. At comparable indices the two residue
classes must come from the same representative, expressing compatibility
under the canonical quotient map. -/
@[expose] def powerLimit : Set (∀ n : ℕ+, Fˣ ⧸ Powers n.val) :=
  {x | ∀ m n : ℕ+, m.val ∣ n.val → ∃ a : Fˣ,
    x m = QuotientGroup.mk a ∧ x n = QuotientGroup.mk a}

/-- Paper: Complete Remark IV.1.9.3.3, p. 404. The square-class group is infinite. -/
theorem square_classes_infinite : Infinite (Fˣ ⧸ Powers 2) := by
  classical
  have : Infinite (HeightOneSpectrum (𝓞 ℚ)) :=
    Infinite.of_injective _ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective
  have : Infinite (HeightOneSpectrum (𝓞 F)) :=
    Infinite.of_surjective _ (HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 F))
  by_contra h
  have : Finite (Fˣ ⧸ Powers 2) := not_infinite_iff_finite.1 h
  let q := QuotientGroup.mk' (Powers 2)
  let r (c : Fˣ ⧸ Powers 2) := (QuotientGroup.mk'_surjective (Powers 2) c).choose
  have hr (c : Fˣ ⧸ Powers 2) : q (r c) = c :=
    (QuotientGroup.mk'_surjective (Powers 2) c).choose_spec
  let supp (c : Fˣ ⧸ Powers 2) :=
    HeightOneSpectrum.Support (𝓞 F) (r c).val ∪ HeightOneSpectrum.Support (𝓞 F) (r c)⁻¹.val
  have hsupp : (⋃ c, supp c).Finite := Set.finite_iUnion fun c ↦
    (HeightOneSpectrum.Support.finite _ _).union (HeightOneSpectrum.Support.finite _ _)
  obtain ⟨v, hv⟩ := hsupp.exists_notMem
  have hunit (c : Fˣ ⧸ Powers 2) : v.valuation F (r c).val = 1 := by
    have hn : v ∉ supp c := fun hc ↦ hv (Set.mem_iUnion.2 ⟨c, hc⟩)
    have hle : v.valuation F (r c).val ≤ 1 :=
      le_of_not_gt fun hh ↦ hn (Set.mem_union_left _ hh)
    have hinv : v.valuation F ((r c).val)⁻¹ ≤ 1 :=
      le_of_not_gt fun hh ↦ hn (Set.mem_union_right _ (by
        simpa only [HeightOneSpectrum.Support, Set.mem_ofPred_eq, Units.val_inv_eq_inv_val]
          using hh))
    rw [map_inv₀] at hinv
    exact hle.antisymm ((inv_le_one₀ (pos_iff_ne_zero.2
      ((map_ne_zero (v.valuation F)).2 (r c).ne_zero))).1 hinv)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hπ₀ : π ≠ 0 := fun hz ↦ WithZero.exp_ne_zero ((hπ.symm.trans (congrArg (v.valuation F) hz)).trans
    (map_zero _))
  let a := Units.mk0 π hπ₀
  have hrep : v.valuationOfNeZeroMod 2 (q (r (q a))) = 1 :=
    (v.valuationOfNeZeroMod_mk_eq_one_iff (x := r (q a))).2
      (by rw [hunit, WithZero.log_one]; exact dvd_zero _)
  have ha := (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff (v := v) (x := a)).1
    ((congrArg (v.valuationOfNeZeroMod 2) (hr (q a))).symm.trans hrep)
  simp only [a, Units.val_mk0, hπ, WithZero.log_exp] at ha
  omega

/-- Paper: Complete Remark IV.1.9.3.3, p. 404. The Kummer limit projects
onto all square classes. -/
theorem powerLimit_surjective :
    Function.Surjective (fun x : powerLimit F ↦ x.val 2) := by
  intro c
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨⟨fun _ ↦ QuotientGroup.mk a, fun _ _ _ ↦ ⟨a, rfl, rfl⟩⟩, rfl⟩

/-- Paper: Complete Remark IV.1.9.3.3, p. 404. Give every power quotient the
discrete topology induced by the discrete scalar group. The inverse limit
in this product is noncompact. -/
theorem powerLimit_not_compact :
    letI : TopologicalSpace Fˣ := ⊥
    ¬ IsCompact (powerLimit F) := by
  let : TopologicalSpace Fˣ := ⊥
  have : DiscreteTopology Fˣ := ⟨rfl⟩
  have : DiscreteTopology (Fˣ ⧸ Powers 2) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  intro hc
  have himage : (fun x : ∀ n : ℕ+, Fˣ ⧸ Powers n.val ↦ x 2) '' powerLimit F = Set.univ :=
    Set.eq_univ_of_forall fun c ↦ by
      obtain ⟨x, hx⟩ := powerLimit_surjective F c
      exact ⟨x.val, x.property, hx⟩
  have hk := hc.image (continuous_apply (2 : ℕ+))
  rw [himage, isCompact_iff_finite, Set.finite_univ_iff] at hk
  exact (not_infinite_iff_finite.2 hk) (square_classes_infinite F)

/-- Paper: Complete Remark IV.1.9.3.3, p. 404. Every finite quotient of the
scalars factors through the quotient by powers of its positive exponent. -/
theorem finite_quotient_exponent (N : Subgroup Fˣ) (hN : N.FiniteIndex) :
    let n := Monoid.exponent (Fˣ ⧸ N)
    0 < n ∧ ∃ f : (Fˣ ⧸ Powers n) →* Fˣ ⧸ N,
      ∀ a : Fˣ, f (QuotientGroup.mk a) = QuotientGroup.mk a := by
  let n := Monoid.exponent (Fˣ ⧸ N)
  let q := QuotientGroup.mk' N
  have hpow : (Powers n) ≤ q.ker := by
    rintro _ ⟨a, rfl⟩
    exact MonoidHom.mem_ker.2 ((map_pow q a n).trans (Monoid.pow_exponent_eq_one (q a)))
  exact ⟨Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite,
    QuotientGroup.lift (Powers n) q hpow, fun _ ↦ rfl⟩

/-- Joint test of the power limit and a nontrivial finite quotient over ℚ.
The class of minus one is nontrivial at exponent two. -/
theorem powerLimit_nonvacuous :
    (Units.posSubgroup ℚ).FiniteIndex ∧
    ∃ x : powerLimit ℚ, x.val 2 = QuotientGroup.mk (-1 : ℚˣ) ∧ x.val 2 ≠ 1 := by
  refine ⟨⟨by rw [Units.index_posSubgroup]; decide⟩, ?_⟩
  obtain ⟨x, hx⟩ := powerLimit_surjective ℚ (QuotientGroup.mk (-1 : ℚˣ))
  refine ⟨x, hx, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff (-1 : ℚˣ)).1 (hx.symm.trans h)
  have hsq : (a.val : ℚ) ^ 2 = -1 := congrArg Units.val ha
  linarith [sq_nonneg (a.val : ℚ)]

end Kummer

end Masullo.PartIV.Chapter1.ScalarGlobalCFT
