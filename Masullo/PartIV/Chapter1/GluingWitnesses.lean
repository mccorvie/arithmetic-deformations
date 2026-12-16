module

public import Masullo.PartIV.Chapter1.Gluing
import Masullo.PartIV.Chapter1.GluingWitnesses_Imports

/-! Complete IV.1.5.1 (2026-12-13), joint non-vacuity checks (pp. 387–390). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

section

private def rationalSign : ℚˣ →* ℤˣ :=
  Units.map ((SignType.castHom (α := ℤ)).comp (signHom (α := ℚ))).toMonoidHom

private theorem rationalSign_neg_one : rationalSign (-1) = -1 := by
  apply Units.ext
  change ((SignType.sign (-1 : ℚ) : SignType) : ℤ) = -1
  rw [sign_neg (by norm_num)]
  rfl

private def splitShift (R : Type) [CommRing R] (s : ℤˣ) : (ℤˣ → R) →ₐ[R] (ℤˣ → R) :=
  AlgHom.pi fun i ↦ Pi.evalAlgHom R (fun _ : ℤˣ ↦ R) (i * s)

private def splitAction (R : Type) [CommRing R] (χ : ℚˣ →* ℤˣ) :
    Action (CommAlgCat.FiniteEtale.{0} R)ᵒᵖ ℚˣ where
  V := op (CommAlgCat.FiniteEtale.of R (ℤˣ → R))
  ρ :=
    { toFun := fun a ↦ End.of (CommAlgCat.FiniteEtale.ofHom (splitShift R (χ a))).op
      map_one' := by
        rw [map_one]
        exact congrArg (fun f ↦ End.of (CommAlgCat.FiniteEtale.ofHom f).op)
          (show splitShift R 1 = AlgHom.id R (ℤˣ → R) from
            AlgHom.ext fun f ↦ funext fun i ↦ congrArg f (mul_one i))
      map_mul' := fun a b ↦ by
        rw [map_mul]
        exact congrArg (fun f ↦ End.of (CommAlgCat.FiniteEtale.ofHom f).op)
          (show splitShift R (χ a * χ b) = (splitShift R (χ b)).comp (splitShift R (χ a)) from
            AlgHom.ext fun f ↦ funext fun i ↦ congrArg f (by rw [mul_comm (χ a) (χ b), mul_assoc])) }

private def splitComparison {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (χ : ℚˣ →* ℤˣ) : HorizontalComparison M := by
  let B := splitAction (𝓞 ℚ) χ
  let K := splitAction ℚ χ
  let Y := (pullbackToQuotient M).obj B
  let A := HorizontalField ℚ
  letI : Algebra (𝓞 ℚ) A := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let eB := Algebra.TensorProduct.piScalarRight (𝓞 ℚ) A A ℤˣ
  let eK := Algebra.TensorProduct.piScalarRight ℚ A A ℤˣ
  let e := eK.trans eB.symm
  have he (r : A ⊗[ℚ] (ℤˣ → ℚ)) (a : ℚˣ) :
      ((restrictToHorizontal M).obj Y).act a (e r) =
        e (((horizontalPullback c).obj K).act a r) := by
    let actK : (A ⊗[ℚ] (ℤˣ → ℚ)) ≃+* (A ⊗[ℚ] (ℤˣ → ℚ)) :=
      ((horizontalPullback c).obj K).act a
    let actB : (A ⊗[𝓞 ℚ] (ℤˣ → 𝓞 ℚ)) ≃+* (A ⊗[𝓞 ℚ] (ℤˣ → 𝓞 ℚ)) :=
      ((restrictToHorizontal M).obj Y).act a
    have hK (z : A ⊗[ℚ] (ℤˣ → ℚ)) (i : ℤˣ) :
        eK (actK z) i = horizontalActionEquiv c a (eK z (i * χ a)) := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, map_add, hx, hy]
      | tmul x s =>
        have h : actK (x ⊗ₜ[ℚ] s) = horizontalActionEquiv c a x ⊗ₜ[ℚ]
            (fun j : ℤˣ ↦ s (j * χ a)) := horizontalTensorAct_tmul c K a x s
        rw [h, Algebra.TensorProduct.piScalarRight_tmul_apply,
          Algebra.TensorProduct.piScalarRight_tmul_apply]
        exact (map_smul (horizontalActionEquiv c a) (s (i * χ a)) x).symm
    have hB (z : A ⊗[𝓞 ℚ] (ℤˣ → 𝓞 ℚ)) (i : ℤˣ) :
        eB (actB z) i = horizontalActionEquiv c a (eB z (i * χ a)) := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, map_add, hx, hy]
      | tmul x s =>
        let φ : A →+* A := (horizontalActionTestHom M a).hom.toRingHom
        have h : actB (x ⊗ₜ[𝓞 ℚ] s) =
            φ x ⊗ₜ[𝓞 ℚ] (fun j : ℤˣ ↦ s (j * χ a)) := rfl
        have hφ : φ = (horizontalActionEquiv c a).toRingHom :=
          (congrArg (fun f ↦ f.toRingHom) (horizontalActionTestHom_hom M a)).trans
            (horizontalActionHom_toRingHom c a)
        rw [h, Algebra.TensorProduct.piScalarRight_tmul_apply,
          Algebra.TensorProduct.piScalarRight_tmul_apply, hφ, Algebra.smul_def,
          Algebra.smul_def, map_mul]
        congr 1
        exact ((horizontalActionEquiv c a).commutes (algebraMap (𝓞 ℚ) ℚ (s (i * χ a)))).symm
    have hcancel (r : A ⊗[ℚ] (ℤˣ → ℚ)) : eB (e r) = eK r := eB.apply_symm_apply _
    show actB (e r) = e (actK r)
    apply eB.injective
    funext i
    rw [hB, hcancel, hcancel, hK]
  refine ⟨Y, K, ⟨⟨e.toAlgHom, fun a r ↦ he r a⟩, ⟨e.symm.toAlgHom, ?_⟩,
    EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun x ↦ e.apply_symm_apply x),
    EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun x ↦ e.symm_apply_apply x)⟩⟩
  intro a x
  have h : ((horizontalPullback c).obj K).act a (e.symm x) =
      e.symm (((restrictToHorizontal M).obj Y).act a x) := by
    apply e.injective
    have hcancel : e (e.symm x) = x := e.apply_symm_apply x
    exact (he (e.symm x) a).symm.trans
      ((congrArg (((restrictToHorizontal M).obj Y).act a) hcancel).trans
        (e.apply_symm_apply _).symm)
  exact h

private def splitNormalization {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (χ : ℚˣ →* ℤˣ) : (splitComparison M χ).Normalization := by
  unfold splitComparison
  let e := Algebra.TensorProduct.piScalarRight (𝓞 ℚ) ℚ ℚ ℤˣ
  let ι : (ℤˣ → 𝓞 ℚ) →ₐ[𝓞 ℚ] (ℤˣ → ℚ) :=
    AlgHom.pi fun i ↦ (Algebra.ofId (𝓞 ℚ) ℚ).comp (Pi.evalAlgHom (𝓞 ℚ) _ i)
  have hι (s : ℤˣ → 𝓞 ℚ) (i : ℤˣ) : ι s i = algebraMap (𝓞 ℚ) ℚ (s i) := rfl
  refine ⟨splitAction (𝓞 ℚ) χ, ι, ?_, ?_, fun _ _ ↦ rfl, e, ?_⟩
  · intro r s h
    exact funext fun i ↦ RingOfIntegers.coe_injective (congrFun h i)
  · intro r
    constructor
    · rintro ⟨s, rfl⟩
      have hs : IsIntegral (𝓞 ℚ) (show ℤˣ → 𝓞 ℚ from s) :=
        Algebra.IsIntegral.isIntegral _
      exact IsIntegral.map_of_comp_eq (RingHom.id _) ι.toRingHom
        (RingHom.ext fun b ↦ (ι.commutes b).symm) hs
    · intro h
      have hr : IsIntegral (𝓞 ℚ) (show ℤˣ → ℚ from r) := h
      have hi (i : ℤˣ) : IsIntegral (𝓞 ℚ) (r i) :=
        IsIntegral.map_of_comp_eq (RingHom.id _)
          (Pi.evalAlgHom (𝓞 ℚ) (fun _ : ℤˣ ↦ ℚ) i).toRingHom rfl hr
      exact ⟨fun i ↦ ⟨r i, _root_.isIntegral_trans (R := ℤ) (r i) (hi i)⟩, rfl⟩
  · intro s
    funext i
    exact (Algebra.TensorProduct.piScalarRight_tmul_apply _ _ _ _ _ _).trans
      ((Algebra.smul_def _ _).trans (mul_one _))

private theorem signCompletion_nontrivial :
    Nontrivial (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of ℚˣ)) := by
  open ProfiniteGrp.ProfiniteCompletion in
  let K : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ) := ⟨rationalSign.ker, inferInstance, inferInstance⟩
  refine ⟨⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of ℚˣ) (-1),
    ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of ℚˣ) 1, fun h ↦ ?_⟩⟩
  have hK : (QuotientGroup.mk (-1 : ℚˣ) : ℚˣ ⧸ K.toSubgroup) = 1 :=
    congrArg (fun q : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of ℚˣ) ↦ q.val K) h
  have hs : rationalSign (-1) = 1 := (QuotientGroup.eq_one_iff _).mp hK
  exact (by decide : (-1 : ℤˣ) ≠ 1) (rationalSign_neg_one.symm.trans hs)

end

section

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

private theorem familyCoord_unit (A : AdmissibleFamily M ρ) :
    IsUnit ((familyTestObj A).pt.coord 1) := by
  let h : FamilyTestRing A := (familyTestObj A).pt.coord 1
  have hh (i : ℕ) : h.val.val i = (A.member i).pt.coord 1 :=
    congrArg (fun x ↦ x.coord 1) ((familyTestObj_spec A).1 i)
  have hinv (i : ℕ) : A.memberNorm i (Ring.inverse ((A.member i).pt.coord 1)) ≤ 1 / ρ := by
    let S := (A.member i).test
    let u := (A.member i).pt.coord 1
    show sSup (Set.range fun x : RankOneSpectrum S u ρ ↦ x.seminorm (Ring.inverse u)) ≤ 1 / ρ
    apply Real.sSup_le
    · rintro _ ⟨x, rfl⟩
      apply (le_div_iff₀ A.hρ₀).mpr
      calc
        _ = x.seminorm (Ring.inverse u) * x.seminorm u :=
          (congrArg (fun r ↦ x.seminorm (Ring.inverse u) * r) x.normalized).symm
        _ = x.seminorm (u * Ring.inverse u) := (mul_comm _ _).trans (map_mul x.seminorm _ _).symm
        _ ≤ 1 := by rw [Ring.mul_inverse_cancel _ (A.isUnit_h i), map_one]
    · exact (div_pos zero_lt_one A.hρ₀).le
  let q : BoundedProduct A := ⟨fun i ↦ Ring.inverse ((A.member i).pt.coord 1), ⟨_, hinv⟩⟩
  have hmul : h.val * q = 1 := Subtype.ext (funext fun i ↦ by
    show h.val.val i * Ring.inverse ((A.member i).pt.coord 1) = 1
    rw [hh, Ring.mul_inverse_cancel _ (A.isUnit_h i)])
  let mk := Ideal.Quotient.mk (vanishingIdeal A)
  let k : HorizontalField ℚ := (familyTestToHorizontal A).toRingHom h
  let B : HorizontalField ℚ →+* BoundedProduct A ⧸ vanishingIdeal A := familyBoundaryMap A
  have hk : B k = mk h.val := (familyTestToHorizontal_spec A).1 h
  have hmul' : B k * mk q = 1 := by rw [hk, ← map_mul, hmul, map_one]
  have hk₀ : k ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul] at hmul'
    exact zero_ne_one ((familyBoundaryMap_spec A).2.2.2
      ((map_zero B).trans (hmul'.trans (map_one B).symm)))
  have hq : B k⁻¹ = mk q := by
    apply (IsUnit.map B (isUnit_iff_ne_zero.mpr hk₀)).mul_left_cancel
    rw [← map_mul, mul_inv_cancel₀ hk₀, map_one, hmul']
  exact ⟨Units.mkOfMulEqOne h ⟨q, ⟨k⁻¹, hq⟩⟩ (Subtype.ext hmul), rfl⟩

private def familyRankOne (A : AdmissibleFamily M ρ) (i : ℕ)
    (x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ) :
    RankOneSpectrum (familyTestObj A).test ((familyTestObj A).pt.coord 1) ρ := by
  let f := familyTestProj A i
  let π : (familyTestObj A).test.carrier →+* (A.member i).test.carrier := f.toRingHom
  have ht : π ((familyTestObj A).pt.coord 1) = (A.member i).pt.coord 1 :=
    congrArg (fun p ↦ p.coord 1) ((familyTestObj_spec A).1 i)
  exact {
    seminorm :=
      { toFun := fun b ↦ x.seminorm (π b)
        map_zero' := by rw [map_zero, map_zero]
        map_one' := by rw [map_one, map_one]
        map_mul' := fun b d ↦ by rw [map_mul, map_mul]
        neg' := fun b ↦ by rw [map_neg, map_neg_eq_map]
        add_le' := fun b d ↦ by rw [map_add]; exact map_add_le_add _ _ _ }
    continuous_seminorm := x.continuous_seminorm.comp f.continuous_toRingHom
    le_one_on_plus := fun b hb ↦ x.le_one_on_plus _ (f.map_mem_plus b hb)
    normalized := (congrArg x.seminorm ht).trans x.normalized }

private theorem familyRankOne_const (A : AdmissibleFamily M ρ) (i : ℕ)
    (x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ) (b : 𝓞 ℚ) :
    (familyRankOne A i x).seminorm ((familyTestObj A).test.algebraMapB b) =
      x.seminorm ((A.member i).test.algebraMapB b) :=
  congrArg x.seminorm (RingHom.congr_fun (familyTestProj A i).commutes b)

private theorem member_seminorm_le (A : AdmissibleFamily M ρ) (i : ℕ)
    (x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ)
    (b : (A.member i).test.carrier) : x.seminorm b ≤ A.memberNorm i b :=
  le_csSup ((normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) _ A.hρ₀ A.hρ₁).1 b) ⟨x, rfl⟩

end

section

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

private theorem rankOne_sub_le_of_series (S : UniformTateTest (𝓞 ℚ))
    {v y : S.carrier} (x : RankOneSpectrum S v ρ) (hy : IsTopologicallyNilpotent y)
    (hsmall : x.seminorm y ≤ 1) :
    x.seminorm (S.evalFormalEndo (M.action.act (2 : 𝓞 ℚ)) y hy - 2 * y) ≤
      x.seminorm y ^ 2 := by
  let P := (M.action.act (2 : 𝓞 ℚ)).toPowerSeries
  let f (n : ℕ) := S.algebraMapB (PowerSeries.coeff n P) * y ^ n
  have h₀ : f 0 = 0 := by
    dsimp only [f]
    rw [PowerSeries.coeff_zero_eq_constantCoeff,
      show P.constantCoeff = 0 from (M.action.act (2 : 𝓞 ℚ)).zero_constantCoeff, map_zero, zero_mul]
  have h₁ : f 1 = 2 * y := by
    show S.algebraMapB (PowerSeries.coeff 1 P) * y ^ 1 = _
    rw [M.action.coeff_one_act, map_ofNat, map_ofNat, pow_one]
  have hsum : HasSum f (S.evalFormalEndo (M.action.act (2 : 𝓞 ℚ)) y hy) :=
    S.hasSum_evalFormalEndo _ _ hy
  have htail := (hasSum_nat_add_iff' 2).mpr hsum
  rw [Finset.sum_range_succ, Finset.sum_range_one, h₀, zero_add, h₁] at htail
  refine le_of_tendsto ((x.continuous_seminorm.tendsto _).comp htail) (Eventually.of_forall ?_)
  intro F
  show x.seminorm (∑ n ∈ F, f (n + 2)) ≤ _
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; positivity
  | insert n F hn hF =>
    rw [Finset.sum_insert hn]
    refine (x.isNonarchimedean _ _).trans (max_le ?_ hF)
    dsimp only [f]
    rw [map_mul, map_pow, pow_add]
    exact (mul_le_of_le_one_left (by positivity) (x.le_one_on_plus _ (S.map_mem_plus _))).trans
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (apply_nonneg x.seminorm y) hsmall))

private theorem iteration_two_norm {w : HeightOneSpectrum (𝓞 ℚ)} (W : InvertibleLogTest M w)
    (hW : W.pt.coord 1 = 4) (i : ℕ)
    (x : RankOneSpectrum W.test (((pUnit ℚ 2 Nat.prime_two ^ i) • W.pt).coord 1) ρ)
    (hp : 0 < x.seminorm 2) (hp' : x.seminorm 2 < 1) :
    x.seminorm 2 = ρ ^ (1 / ((i : ℝ) + 2)) := by
  let a := pUnit ℚ 2 Nat.prime_two
  let y (j : ℕ) := ((a ^ j) • W.pt).coord 1
  have hy (j : ℕ) : x.seminorm (y j) = x.seminorm 2 ^ (j + 2) := by
    induction j with
    | zero =>
      have h : y 0 = (2 : W.test.carrier) ^ 2 := by
        dsimp only [y]
        rw [pow_zero, one_smul, hW]
        norm_num
      rw [h, map_pow]
    | succ j ih =>
      have hl : x.seminorm (y j) < x.seminorm 2 := by
        rw [ih, pow_add, pow_two]
        have h₁ := pow_le_one₀ hp.le hp'.le (n := j)
        exact (mul_le_of_le_one_left (mul_nonneg hp.le hp.le) h₁).trans_lt
          (mul_lt_of_lt_one_left hp hp')
      have hsmall := hl.le.trans hp'.le
      have he : y (j + 1) = W.test.evalFormalEndo (M.action.act (2 : 𝓞 ℚ)) (y j)
          (((a ^ j) • W.pt).isTopologicallyNilpotent 1) := by
        have ha : algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ) = (1 : ℕ+) * (a : ℚ) := by
          show algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ) = (1 : ℚ) * 2
          rw [map_ofNat, one_mul]
        dsimp only [y]
        rw [pow_succ', mul_smul, scalarAct_coord_of_mul_eq M W.test _ _ ha, one_mul]
      have hb := rankOne_sub_le_of_series (M := M) W.test x (((a ^ j) • W.pt).isTopologicallyNilpotent 1) hsmall
      rw [← he] at hb
      have hypos : 0 < x.seminorm (y j) := ih.symm ▸ pow_pos hp _
      have hc : x.seminorm (y (j + 1) - 2 * y j) < x.seminorm (2 * y j) := by
        rw [map_mul]
        exact hb.trans_lt (by rw [pow_two]; exact mul_lt_mul_of_pos_right hl hypos)
      have heq := IsNonarchimedean.add_eq_max_of_ne
        (fun b ↦ map_neg_eq_map x.seminorm b) x.isNonarchimedean hc.ne
      rw [sub_add_cancel, max_eq_right hc.le, map_mul, ih, ← pow_succ'] at heq
      exact heq
  have h := (hy i).symm.trans x.normalized
  calc
    x.seminorm 2 = (x.seminorm 2 ^ (i + 2)) ^ (1 / ((i : ℝ) + 2)) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, one_div] using
        (Real.pow_rpow_inv_natCast hp.le (show i + 2 ≠ 0 by omega)).symm
    _ = _ := congrArg (fun r : ℝ ↦ r ^ (1 / ((i : ℝ) + 2))) h

private theorem fixedCentre_of_place (A : AdmissibleFamily M ρ) (v : ChartPlace ℚ)
    (hA : IsFixedPlaceFamily A v.w) (i : ℕ)
    (x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ) (b : 𝓞 ℚ) :
    b ∈ v.w.asIdeal ↔ x.seminorm ((A.member i).test.algebraMapB b) < 1 := by
  obtain ⟨d, hd, hd', hx⟩ := hA i x
  by_cases hb : b = 0
  · subst b
    simp only [Ideal.zero_mem, map_zero, zero_lt_one]
  have hz : WithZero.exp (WithZero.unzero (v.w.intValuation_ne_zero b hb) : ℤ) =
      v.w.intValuation b :=
    ((WithZero.toAdd_unzero_eq_iff (v.w.intValuation_ne_zero b hb) _).mp rfl).symm
  have hlt := v.w.intValuation_lt_one_iff_mem b
  rw [hx b hb]
  constructor
  · intro h
    have hh := hlt.mpr h
    rw [← hz, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hh
    exact zpow_lt_one₀ hd hd' (neg_pos.mpr hh)
  · intro h
    by_contra hn
    have he : v.w.intValuation b = 1 :=
      le_antisymm (v.w.intValuation_le_one b) (le_of_not_gt (fun hh ↦ hn (hlt.mp hh)))
    rw [← hz, ← WithZero.exp_zero] at he
    have hzero : (WithZero.unzero (v.w.intValuation_ne_zero b hb) : ℤ) = 0 :=
      le_antisymm (WithZero.exp_le_exp.mp he.le) (WithZero.exp_le_exp.mp he.ge)
    rw [hzero, neg_zero, zpow_zero] at h
    exact (lt_irrefl _) h

private theorem approach_constants (A : AdmissibleFamily M ρ)
    (x : ∀ i, RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ) (b : 𝓞 ℚ) (hb : b ≠ 0) :
    Tendsto (fun i ↦ (familyRankOne A i (x i)).seminorm ((familyTestObj A).test.algebraMapB b))
      cofinite (𝓝 1) := by
  obtain ⟨hu, hb₁, hb₂⟩ := A.cond_a b hb
  have hlim := hb₂.inv₀ one_ne_zero
  rw [inv_one] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hb₁ ?_ ?_
  · filter_upwards [hu] with i hi
    rw [familyRankOne_const]
    let a := (A.member i).test.algebraMapB b
    have hp : (x i).seminorm a * (x i).seminorm (Ring.inverse a) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ hi, map_one]
    have hr : 0 < (x i).seminorm (Ring.inverse a) :=
      lt_of_le_of_ne (apply_nonneg _ _) (right_ne_zero_of_mul_eq_one hp).symm
    have hle := inv_anti₀ hr (member_seminorm_le A i (x i) (Ring.inverse a))
    exact hle.trans_eq (eq_inv_of_mul_eq_one_right ((mul_comm _ _).trans hp)).symm
  · exact Eventually.of_forall fun i ↦ (familyRankOne_const A i (x i) b).trans_le
      (member_seminorm_le A i (x i) _)

private theorem equal_family_of_members {A B : AdmissibleFamily M ρ}
    (h : A.member = B.member) : A = B := by
  cases A
  cases B
  rw [AdmissibleFamily.mk.injEq]
  exact h

private theorem castFamily_proj {A B : AdmissibleFamily M ρ} (he : A = B)
    (x : FamilyTestRing A) (i : ℕ) :
    HEq ((familyTestProj B i).toRingHom
      (RingEquiv.cast (R := fun C ↦ FamilyTestRing C) he x)) ((familyTestProj A i).toRingHom x) := by
  subst B
  rfl

private theorem castFamily_boundary {A B : AdmissibleFamily M ρ} (he : A = B)
    (x : FamilyTestRing A) :
    (familyTestToHorizontal B).toRingHom
      (RingEquiv.cast (R := fun C ↦ FamilyTestRing C) he x) =
        (familyTestToHorizontal A).toRingHom x := by
  subst B
  rfl

private theorem laterTail {C : HorizontalComparison M} {P : C.Normalization}
    {A : AdmissibleFamily M ρ} (t : P.Tail A) : ∃ s : P.Tail A, t.start < s.start := by
  let n := t.start
  let B := (A.tail n).tail 1
  let D := A.tail (n + 1)
  have he : B = D := equal_family_of_members (funext fun i ↦ congrArg A.member (by omega : i + 1 + n = i + (n + 1)))
  let e := RingEquiv.cast (R := fun C : AdmissibleFamily M ρ ↦ FamilyTestRing C) he
  let f := e.toRingHom.comp (tailRingHom (A.tail n) 1)
  have tend (n : ℕ) : Tendsto (fun i : ℕ ↦ i + n) cofinite cofinite :=
    Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat n
  have proj (A : AdmissibleFamily M ρ) (n : ℕ) (x : FamilyTestRing A) (i : ℕ) :
      (familyTestProj (A.tail n) i).toRingHom (tailRingHom A n x) =
        (familyTestProj A (i + n)).toRingHom x :=
    (subfamilyRingHom_spec A (fun i ↦ i + n) (tend n)).1 x i
  have hcomp (x : FamilyTestRing A) : f (tailRingHom A n x) = tailRingHom A (n + 1) x := by
    apply Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    have h := castFamily_proj he (tailRingHom (A.tail n) 1 (tailRingHom A n x)) i
    rw [proj, proj] at h
    have hi := congr_arg_heq (fun j ↦ (familyTestProj A j).toRingHom x)
      (by omega : i + 1 + n = i + (n + 1))
    exact eq_of_heq (h.trans (hi.trans (heq_of_eq (proj A (n + 1) x i)).symm))
  have hboundary (x : FamilyTestRing (A.tail n)) :
      (familyTestToHorizontal D).toRingHom (f x) =
        (familyTestToHorizontal (A.tail n)).toRingHom x :=
    (castFamily_boundary he _).trans
      (RingHom.congr_fun (subfamilyRingHom_spec (A.tail n) (fun i ↦ i + 1) (tend 1)).2 x)
  obtain ⟨x, hx, hx'⟩ := t.boundary
  let : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail n)) :=
    (tailRingHom A n).toAlgebra
  let : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail (n + 1))) :=
    (tailRingHom A (n + 1)).toAlgebra
  let s : P.Tail A :=
    { start := n + 1
      lift :=
        { toRingHom := f.comp t.lift.toRingHom
          commutes' := fun r ↦
            (congrArg f (t.lift.commutes r)).trans (hcomp r) }
      boundary := ⟨x, fun b ↦ (hx b).trans (hboundary (t.lift.toFun b)).symm, hx'⟩ }
  exact ⟨s, Nat.lt_succ_self n⟩

end

section

private theorem rationalFixedApproach :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c) (U : TestOverX M)
      (X : Approach U (1 / 2)) (v : ChartPlace ℚ) (D : X.Fixed v),
      v.p = 2 ∧ (∀ i, D.ε i = 1 / ((i : ℝ) + 2)) ∧ Function.Injective X.x ∧
      (∀ i, X.over i v) ∧ Nontrivial U.test.carrier := by
  classical
  obtain ⟨g, c, M, w, hw, W, _, _, _, _, _, _, _, _, h4, _⟩ := jointFamily
  obtain ⟨v, hv, hres⟩ := chartPlace_exists w
  have hv₂ : v.p = 2 := by
    rw [hres]
    apply (Nat.prime_dvd_prime_iff_eq (residueChar_prime w) Nat.prime_two).mp
    apply (CharP.cast_eq_zero_iff (𝓞 ℚ ⧸ w.asIdeal) (residueChar w) 2).mp
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hw
    exact (map_ofNat (Ideal.Quotient.mk w.asIdeal) 2).symm.trans hz
  let ρ : ℝ := 1 / 2
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρ' : ρ < 1 := by norm_num [ρ]
  let A := pIterationFamily M w 2 Nat.prime_two (by simpa only [Nat.cast_ofNat] using hw) W ρ hρ hρ'
  let U := familyTestObj A
  have nonemptyPoint (i : ℕ) :
      Nonempty (RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ) := by
    by_contra! h
    have hh := (normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
      ((A.member i).pt.isTopologicallyNilpotent 1) ρ hρ hρ').2.2.2.2.2.2.1 1
    have hz : A.memberNorm i 1 = 0 := by
      show sSup (Set.range (fun x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ ↦
        x.seminorm 1)) = 0
      rw [Set.range_eq_empty _, Real.sSup_empty]
    have := W.nontrivial
    have hne : (1 : W.test.carrier) ≠ 0 := one_ne_zero
    exact hne (hh.mp hz)
  let x (i : ℕ) := (nonemptyPoint i).some
  have hfix : IsFixedPlaceFamily A v.w := hv.symm ▸ pIterationFamily_isFixedPlace M w _ _ _ W _ hρ hρ'
  have hover (i : ℕ) (b : 𝓞 ℚ) : b ∈ v.w.asIdeal ↔
      (familyRankOne A i (x i)).seminorm (U.test.algebraMapB b) < 1 :=
    (fixedCentre_of_place A v hfix i (x i) b).trans (by rw [familyRankOne_const])
  let X : Approach U ρ :=
    ⟨hρ, hρ', familyCoord_unit A, fun i ↦ familyRankOne A i (x i),
      fun i h ↦ ((hover i (2 : 𝓞 ℚ)).mp (hv.symm ▸ hw)).ne (h 2 (by norm_num)),
      approach_constants A x⟩
  have hp (i : ℕ) : (x i).seminorm (2 : (A.member i).test.carrier) < 1 := by
    have h := (fixedCentre_of_place A v hfix i (x i) 2).mp (hv.symm ▸ hw)
    rwa [map_ofNat] at h
  have hp₀ (i : ℕ) : 0 < (x i).seminorm (2 : (A.member i).test.carrier) := by
    have h := (isUnit_iff_ne_zero.mpr (show (2 : ℚ) ≠ 0 by norm_num)).map W.toH
    have h' : IsUnit (2 : (A.member i).test.carrier) := by
      have hmap : W.toH (2 : ℚ) = (2 : W.test.carrier) := map_ofNat W.toH 2
      exact hmap ▸ h
    exact lt_of_le_of_ne (apply_nonneg _ _) ((h'.map (x i).seminorm).ne_zero).symm
  have hnorm (i : ℕ) : (X.x i).seminorm (2 : U.test.carrier) = ρ ^ (1 / ((i : ℝ) + 2)) := by
    have h := familyRankOne_const A i (x i) (2 : 𝓞 ℚ)
    rw [map_ofNat U.test.algebraMapB, map_ofNat (A.member i).test.algebraMapB] at h
    exact h.trans (iteration_two_norm W h4 i (x i) (hp₀ i) (hp i))
  let D : X.Fixed v :=
    ⟨hover, fun i ↦ 1 / ((i : ℝ) + 2), fun i ↦ by positivity,
      fun i ↦ (div_lt_one (by positivity : (0 : ℝ) < (i : ℝ) + 2)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) i]),
      fun i ↦ by rw [hv₂, Nat.cast_ofNat]; exact hnorm i⟩
  have hinj : Function.Injective X.x := by
    intro i j h
    have hn := congrArg (fun q ↦ q.seminorm (2 : U.test.carrier)) h
    rw [hnorm, hnorm, Real.rpow_right_inj hρ hρ'.ne, one_div, one_div, inv_inj] at hn
    exact Nat.cast_injective (add_right_cancel hn)
  have : Nontrivial (A.member 0).test.carrier := W.nontrivial
  exact ⟨g, c, M, U, X, v, D, hv₂, fun _ ↦ rfl, hinj, hover,
    (familyTestProj A 0).toRingHom.domain_nontrivial⟩

end

/-- Rational fixed-place example. Increasing valuations of h relative
to 2 give genuinely distinct points. Two cuts of the same J and the
array comparison use one normalization and one horizontal identification. -/
theorem gluing_fixed_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (C : HorizontalComparison M) (P : C.Normalization) (U : TestOverX M)
      (X : Approach U (1 / 2)) (v : ChartPlace ℚ) (D : X.Fixed v)
      (t s : P.Tail X.family) (a : P.Tail (D.array Nat.pairEquiv)),
      v.p = 2 ∧ (∀ i, D.ε i = 1 / ((i : ℝ) + 2)) ∧ Function.Injective X.x ∧
      (∀ i, X.over i v) ∧ t = P.chosenTail X.family ∧ t.start < s.start ∧
      (∀ᶠ i in cofinite, ∃ (hi : t.start ≤ i) (hi' : s.start ≤ i),
        t.atIndex i hi = s.atIndex i hi' ∧
        t.atIndex i hi = P.prescribedAt U (X.x i) X.pos X.lt) ∧
      (∀ᶠ i in cofinite, a.Agrees (Nat.pairEquiv (i, 0))) ∧
      Approach.Fixed.shift Nat.pairEquiv 0 ≠ 0 ∧
      Nontrivial (FamilyTestRing (D.array Nat.pairEquiv)) ∧
      (∃ b : (P.J U).alg.obj, (P.prescribedPoint U (X.x 0) X.pos X.lt).toFun b ≠ 0) ∧
      Nontrivial (C.Y.cover.alg U).obj := by
  obtain ⟨g, c, M, U, X, v, D, hv, hε, hinj, hover, hU⟩ := rationalFixedApproach
  let C := splitComparison M rationalSign
  let P := splitNormalization M rationalSign
  let t := P.chosenTail X.family
  obtain ⟨s, hs⟩ := laterTail t
  let a := P.chosenTail (D.array Nat.pairEquiv)
  have hshift : Approach.Fixed.shift Nat.pairEquiv 0 ≠ 0 := by
    intro h
    have hh := congrArg (fun n ↦ (Nat.pairEquiv.symm n).2) h
    rw [Approach.Fixed.shift, Equiv.symm_apply_apply] at hh
    omega
  have harr : Nontrivial (FamilyTestRing (D.array Nat.pairEquiv)) := by
    have hn : Nontrivial ((D.array Nat.pairEquiv).member 0).test.carrier :=
      (U.atRankOne_isFieldTest (X.x (Nat.pairEquiv.symm 0).1) X.pos X.lt).1.nontrivial
    exact (familyTestProj (D.array Nat.pairEquiv) 0).toRingHom.domain_nontrivial
  have hY : Nontrivial (C.Y.cover.alg U).obj := by
    let : Nontrivial U.test.carrier := hU
    let : Algebra (𝓞 ℚ) U.test.carrier := U.test.algebraMapB.toAlgebra
    exact (Algebra.TensorProduct.piScalarRight (𝓞 ℚ) U.test.carrier U.test.carrier ℤˣ).toEquiv.nontrivial
  have hpresc : ∃ b : (P.J U).alg.obj,
      (P.prescribedPoint U (X.x 0) X.pos X.lt).toFun b ≠ 0 :=
    ⟨1, (map_one (P.prescribedPoint U (X.x 0) X.pos X.lt)).trans_ne one_ne_zero⟩
  refine ⟨g, c, M, C, P, U, X, v, D, t, s, a, hv, hε, hinj, hover, rfl, hs,
    ?_, (D.column_zero Nat.pairEquiv a t).mono (fun _ h ↦ h.1), hshift, harr, hpresc, hY⟩
  filter_upwards [t.independent s, compatible_with_family_test P X t] with i hi hr
  obtain ⟨h₁, h₂, h₁₂⟩ := hi
  exact ⟨h₁, h₂, h₁₂, hr.choose_spec⟩

section

open LocalChart

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

private theorem supportedFamilyElement (A : AdmissibleFamily M ρ) (i : ℕ)
    (y : (A.member i).test.carrier) :
    ∃ f : FamilyTestRing A, f.val ∈ vanishingIdeal A ∧ (familyTestProj A i).toRingHom f = y := by
  let v (j : ℕ) : (A.member j).test.carrier := if h : i = j then h ▸ y else 0
  have hzero (j : ℕ) : A.memberNorm j 0 = 0 := by
    exact le_antisymm (Real.iSup_le (fun x ↦ (map_zero x.seminorm).le) le_rfl)
      (Real.iSup_nonneg (fun x ↦ apply_nonneg x.seminorm _))
  have hy : 0 ≤ A.memberNorm i y := Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm _
  have hv (j : ℕ) : A.memberNorm j (v j) ≤ A.memberNorm i y := by
    by_cases h : i = j
    · subst j
      simp only [v, dite_true, le_refl]
    · rw [show v j = 0 from dite_eq_right h, hzero]
      exact hy
  let a : BoundedProduct A := ⟨v, _, hv⟩
  have ha : a ∈ vanishingIdeal A := by
    show Tendsto (fun j ↦ A.memberNorm j (v j)) cofinite (𝓝 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cofinite_ne i] with j hj
    rw [show v j = 0 from dite_eq_right hj.symm, hzero]
  let f : FamilyTestRing A :=
    ⟨a, ⟨0, (map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha).symm⟩⟩
  exact ⟨f, ha, dite_eq_left rfl⟩

private theorem projectResidue (A : AdmissibleFamily M ρ) (i : ℕ)
    (y : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ) :
    let x := familyRankOne A i y
    ∃ φ : (A.member i).test ⟶ x.residueFieldTest A.hρ₀ A.hρ₁,
      φ.toRingHom.comp (familyTestProj A i).toRingHom = x.residueMap ∧
      ∀ a, ‖(show x.CompletedResidueField from φ.toRingHom a)‖ = y.seminorm a := by
  let U := familyTestObj A
  let x := familyRankOne A i y
  let π : U.test.carrier →+* (A.member i).test.carrier := (familyTestProj A i).toRingHom
  have hs : Function.Surjective π := fun a ↦ (supportedFamilyElement A i a).imp fun _ h ↦ h.2
  have hk : RingHom.ker π ≤ RingHom.ker x.residueMap := by
    intro a ha
    apply RingHom.mem_ker.mpr
    apply norm_eq_zero.mp
    rw [x.norm_residueMap]
    show y.seminorm (π a) = 0
    rw [RingHom.mem_ker.mp ha, map_zero]
  let k : (A.member i).test.carrier →+* x.CompletedResidueField :=
    (π.liftOfSurjective hs) ⟨x.residueMap, hk⟩
  have hkπ : k.comp π = x.residueMap := π.liftOfSurjective_comp hs _
  have hn (a : (A.member i).test.carrier) : ‖k a‖ = y.seminorm a := by
    obtain ⟨b, rfl⟩ := hs a
    exact (congrArg norm (RingHom.congr_fun hkπ b)).trans (x.norm_residueMap b)
  have hc : Continuous k := by
    apply continuous_of_continuousAt_zero k
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    exact (by simpa only [map_zero] using y.continuous_seminorm.tendsto 0 :
      Tendsto y.seminorm (𝓝 0) (𝓝 0)).congr (fun a ↦ (hn a).symm)
  exact ⟨⟨k, hc, fun a ha ↦ (hn a).trans_le (y.le_one_on_plus a ha), by
    apply RingHom.ext
    intro b
    have h := RingHom.congr_fun (familyTestProj A i).commutes b
    change π (U.test.algebraMapB b) = (A.member i).test.algebraMapB b at h
    exact (congrArg k h).symm.trans (RingHom.congr_fun hkπ (U.test.algebraMapB b))⟩, hkπ, hn⟩

private theorem normCentre {v : ChartPlace ℚ} (W : IntegralLocalTest M v.w)
    {t : W.test.carrier} (x : RankOneSpectrum W.test t ρ) (b : 𝓞 ℚ) :
    b ∈ v.w.asIdeal ↔ x.seminorm (W.test.algebraMapB b) < 1 := by
  let I : Ideal (𝓞 ℚ) :=
    { carrier := {a | x.seminorm (W.test.algebraMapB a) < 1}
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_lt_one]
      add_mem' := by
        intro a b ha hb
        show x.seminorm (W.test.algebraMapB (a + b)) < 1
        rw [map_add]
        exact (x.isNonarchimedean _ _).trans_lt (max_lt ha hb)
      smul_mem' := by
        intro a b hb
        show x.seminorm (W.test.algebraMapB (a * b)) < 1
        rw [map_mul, map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg _ _)
          (x.le_one_on_plus _ (W.test.map_mem_plus a))).trans_lt hb }
  have hI : I ≠ ⊤ := by
    intro h
    have hmem : 1 ∈ I := h ▸ Submodule.mem_top
    have h₁ : x.seminorm (W.test.algebraMapB 1) < 1 := hmem
    rw [map_one, map_one] at h₁
    exact (lt_irrefl _) h₁
  have hsub : v.w.asIdeal ≤ I := by
    intro b hb
    rw [← v.w.under_maximalIdeal_adicCompletionIntegers (K := ℚ)] at hb
    let j := algebraMap (𝓞 ℚ) (v.w.adicCompletionIntegers ℚ)
    have hj : j b ∈ IsLocalRing.maximalIdeal (v.w.adicCompletionIntegers ℚ) := hb
    have ht : IsTopologicallyNilpotent (j b) := by
      intro S hS
      obtain ⟨n, hn⟩ := v.w.exists_maximalIdeal_pow_subset_of_mem_nhds (K := ℚ) hS
      exact Filter.mem_map.mpr ((eventually_ge_atTop n).mono fun k hk ↦
        hn (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hj k)))
    have hnil : IsTopologicallyNilpotent (W.test.algebraMapB b) :=
      (RingHom.congr_fun W.commutes b) ▸ ht.map W.continuous_toV
    have h : Tendsto (fun n : ℕ ↦ x.seminorm (W.test.algebraMapB b) ^ n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, map_pow] using
        (x.continuous_seminorm.tendsto 0).comp hnil
    obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
    exact lt_of_not_ge fun he ↦ (not_lt_of_ge (one_le_pow₀ he)) hn
  exact Iff.of_eq (congrArg (fun J : Ideal (𝓞 ℚ) ↦ b ∈ J) (v.w.isMaximal.eq_of_le hI hsub))

private theorem rescaleSpecial {B : Type} [CommRing B] {S : UniformTateTest B}
    {t : S.carrier} {r ρ : ℝ}
    (h : RankOneSpectrum S t r) (hr : 0 < r) (hr' : r < 1) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ x : RankOneSpectrum S t ρ, ∀ a, h.seminorm a = 0 → x.seminorm a = 0 := by
  let e := Real.log ρ / Real.log r
  have he := div_pos_of_neg_of_neg (Real.log_neg hρ hρ') (Real.log_neg hr hr')
  let q : MulRingSeminorm S.carrier :=
    { toFun := fun a ↦ h.seminorm a ^ e
      map_zero' := by rw [map_zero, Real.zero_rpow he.ne']
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' a b := by rw [map_mul, Real.mul_rpow (apply_nonneg _ _) (apply_nonneg _ _)]
      neg' a := by rw [map_neg_eq_map]
      add_le' a b := by
        refine (Real.rpow_le_rpow (apply_nonneg _ _) (h.isNonarchimedean a b) he.le).trans ?_
        rcases le_total (h.seminorm a) (h.seminorm b) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (apply_nonneg _ _) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (apply_nonneg _ _) _) }
  have hn : q t = ρ := by
    show h.seminorm t ^ e = ρ
    rw [h.normalized, Real.rpow_def_of_pos hr, mul_div_cancel₀ _ (Real.log_neg hr hr').ne,
      Real.exp_log hρ]
  refine ⟨⟨q, h.continuous_seminorm.rpow_const (fun _ ↦ Or.inr he.le),
    fun a ha ↦ Real.rpow_le_one (apply_nonneg _ _) (h.le_one_on_plus a ha) he.le, hn⟩,
    fun a ha ↦ ?_⟩
  show h.seminorm a ^ e = 0
  rw [ha, Real.zero_rpow he.ne']

private theorem rowChartPoints (v : ChartPlace ℚ) (M : IntegralModel c)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (W : LocalTestOverX M v.w) (Z : IntegralLocalTest M v.w)
      (_ : RankOneSpectrum W.test (W.pt.coord 1) ρ)
      (z : RankOneSpectrum Z.test (Z.pt.coord 1) ρ),
      IsUnit (W.pt.coord 1) ∧ IsUnit (Z.pt.coord 1) ∧ z.seminorm (Z.toV v.π) = 0 := by
  obtain ⟨T⟩ := towerParameter_nonempty v M
  obtain ⟨S⟩ := splittingCharts_nonempty T (baseField v) 2 (by decide)
  let Z := S.point.testOverV
  let m : {n : ℕ // 2 < n} := ⟨3, by decide⟩
  let W := S.band m
  obtain ⟨hu, _, _, _⟩ := HorizontalComparison.Normalization.Tail.integral_chart S.point hρ hρ'
  have hunit : IsUnit (W.pt.coord 1) := by
    have h := congrArg (fun p ↦ p.coord 1) (S.res m).map_pt
    rw [PuncturedTowerPoint.map_coord] at h
    exact h ▸ hu.map (S.res m).hom.toRingHom
  have hmixed : Nonempty (RankOneSpectrum W.test (W.pt.coord 1) ρ) := by
    have : Nontrivial W.test.carrier := (S.charts.mixed m).domain.toNontrivial
    have hn : (1 : W.test.carrier) ≠ 0 := one_ne_zero
    by_contra! h
    apply hn
    apply (normalizedSpectralNorm_spec _ _ hunit (W.pt.isTopologicallyNilpotent 1) _ hρ hρ').2.2.2.2.2.2.1 1 |>.mp
    show sSup (Set.range (fun x : RankOneSpectrum W.test (W.pt.coord 1) ρ ↦ x.seminorm 1)) = 0
    rw [Set.range_eq_empty _, Real.sSup_empty]
  obtain ⟨x₀, hx₀⟩ := (unique_special_point S.point).exists
  let z₀ : RankOneSpectrum Z.test (T.root Z 0) (v.p : ℝ)⁻¹ := x₀
  have hz₀ : z₀.seminorm (Z.toV v.π) = 0 := hx₀
  have hz : z₀.seminorm (Z.pt.coord 1) = (v.p : ℝ)⁻¹ := by
    obtain ⟨b, hb⟩ := T.root_mod_pi Z
    have hzero : z₀.seminorm (T.root Z 0 - Z.pt.coord 1) = 0 := by
      rw [hb, map_mul, hz₀, zero_mul]
    have hzero' : z₀.seminorm (Z.pt.coord 1 - T.root Z 0) = 0 := by
      rw [← neg_sub, map_neg_eq_map, hzero]
    have h₁ := map_add_le_add z₀.seminorm (Z.pt.coord 1 - T.root Z 0) (T.root Z 0)
    have h₂ := map_add_le_add z₀.seminorm (T.root Z 0 - Z.pt.coord 1) (Z.pt.coord 1)
    rw [sub_add_cancel, hzero', zero_add] at h₁
    rw [sub_add_cancel, hzero, zero_add] at h₂
    exact (le_antisymm h₁ h₂).trans z₀.normalized
  let z₁ : RankOneSpectrum Z.test (Z.pt.coord 1) (v.p : ℝ)⁻¹ :=
    ⟨z₀.seminorm, z₀.continuous_seminorm, z₀.le_one_on_plus, hz⟩
  have hv : (1 : ℝ) < v.p := by exact_mod_cast v.prime.one_lt
  obtain ⟨z, hzero⟩ := rescaleSpecial z₁ (inv_pos.mpr (zero_lt_one.trans hv))
    (inv_lt_one_of_one_lt₀ hv) hρ hρ'
  exact ⟨W, Z, hmixed.some, z, hunit, hu, hzero _ hz₀⟩

private theorem chartPlaces_distinct : ∃ v : ℕ → ChartPlace ℚ, Function.Injective (fun i ↦ (v i).p) := by
  let p := Nat.infinite_setOfPred_prime.natEmbedding _
  have h (i : ℕ) : ∃ v : ChartPlace ℚ, v.p = (p i).val := by
    obtain ⟨_, _, w, _, _, _, _, _, hw, _⟩ :=
      multiplicativeGroup_divisionSeries_witness (p i).val (p i).property
    obtain ⟨v, _, hv⟩ := chartPlace_exists w
    exact ⟨v, hv.trans hw⟩
  choose v hv using h
  exact ⟨v, fun i j hij ↦ p.injective (Subtype.ext ((hv i).symm.trans (hij.trans (hv j))))⟩

end

/-- Rational varying-prime examples. Use the same list of distinct primes
for mixed and special sequences and a common horizontal comparison.
The outer test has nonzero functions supported on individual rows. -/
theorem gluing_rows_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (C : HorizontalComparison M) (P : C.Normalization)
      (U V : TestOverX M) (X : Approach U (1 / 2)) (Z : Approach V (1 / 2))
      (v : ℕ → ChartPlace ℚ) (D : PrimeRows M (1 / 2) v)
      (E : D.Enlargement X.family) (t : P.Tail D.outer)
      (j : ℕ → ℕ) (s : P.Tail (D.diagonal j)) (r : P.Tail Z.family),
      (∀ i, X.over i (v i) ∧ Z.over i (v i)) ∧
      (∀ i, ∃ W : LocalTestOverX M (v i).w, W.toTestOverX = X.family.member i) ∧
      (∀ i, ∃ W : IntegralLocalTest M (v i).w,
        W.toTestOverX = Z.family.member i ∧ W.toV (v i).π = 0) ∧
      (∀ i, RankOneFieldTest (E.x.member i)) ∧
      IsVaryingResidueCharFamily D.outer ∧
      (∃ f : FamilyTestRing D.outer, f ≠ 0 ∧
        f.val ∈ vanishingIdeal D.outer ∧ (familyTestProj D.outer 0).toRingHom f = 1) ∧
      (∀ᶠ i in cofinite, t.start ≤ i ∧ s.Agrees i ∧ r.Agrees i) ∧
      Nontrivial (FamilyTestRing (D.diagonal j)) := by
  classical
  obtain ⟨g, c, M, _, _, _, _, _, _⟩ := rational_perfectedDisc_nonvacuous
  let ρ : ℝ := 1 / 2
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρ' : ρ < 1 := by norm_num [ρ]
  obtain ⟨v, hv⟩ := chartPlaces_distinct
  choose W Y w y hW hY hy using fun i ↦ rowChartPoints (v i) M hρ hρ'
  have hWn (i : ℕ) : Nontrivial (W i).test.carrier :=
    domain_nontrivial (w i).seminorm (map_zero _) (map_one _)
  have hYn (i : ℕ) : Nontrivial (Y i).test.carrier :=
    domain_nontrivial (y i).seminorm (map_zero _) (map_one _)
  let A := AdmissibleFamily.realize (fun i ↦ (W i).toTestOverX)
    (show ∃ A : AdmissibleFamily M ρ, A.member = _ from
      (distinct_admissible v hv (fun i ↦ (W i).integral) hWn hW hρ hρ').imp fun _ h ↦ h.1)
  let B := AdmissibleFamily.realize (fun i ↦ (Y i).toTestOverX)
    ((distinct_admissible v hv Y hYn hY hρ hρ').imp fun _ h ↦ h.1)
  let U := familyTestObj A
  let V := familyTestObj B
  have hcentreW (i : ℕ) (b : 𝓞 ℚ) :
      b ∈ (v i).w.asIdeal ↔ (familyRankOne A i (w i)).seminorm (U.test.algebraMapB b) < 1 :=
    (normCentre (W i).integral (w i) b).trans
      ((congrArg (fun r : ℝ ↦ r < 1) (familyRankOne_const A i (w i) b)).symm.to_iff)
  have hcentreY (i : ℕ) (b : 𝓞 ℚ) :
      b ∈ (v i).w.asIdeal ↔ (familyRankOne B i (y i)).seminorm (V.test.algebraMapB b) < 1 :=
    (normCentre (Y i) (y i) b).trans
      ((congrArg (fun r : ℝ ↦ r < 1) (familyRankOne_const B i (y i) b)).symm.to_iff)
  let X : Approach U ρ :=
    ⟨hρ, hρ', familyCoord_unit A, fun i ↦ familyRankOne A i (w i), fun i hh ↦
      ((hcentreW i _).mp (v i).above).ne (hh _ (Nat.cast_ne_zero.mpr (v i).prime.ne_zero)),
      approach_constants A w⟩
  let Z : Approach V ρ :=
    ⟨hρ, hρ', familyCoord_unit B, fun i ↦ familyRankOne B i (y i), fun i hh ↦
      ((hcentreY i _).mp (v i).above).ne (hh _ (Nat.cast_ne_zero.mpr (v i).prime.ne_zero)),
      approach_constants B y⟩
  have hxfield (i : ℕ) : RankOneFieldTest (X.family.member i) :=
    U.atRankOne_isFieldTest (X.x i) X.pos X.lt
  have hzfield (i : ℕ) : RankOneFieldTest (Z.family.member i) :=
    V.atRankOne_isFieldTest (Z.x i) Z.pos Z.lt
  have hxlocal (i : ℕ) : ∃ W' : LocalTestOverX M (v i).w, W'.toTestOverX = X.family.member i := by
    obtain ⟨φ, _, _⟩ := projectResidue A i (w i)
    let f : (W i).test.carrier →+* (X.family.member i).test.carrier := φ.toRingHom
    have hf : f.comp (W i).test.algebraMapB = (X.family.member i).test.algebraMapB := φ.commutes
    exact ⟨⟨X.family.member i, f.comp (W i).toK,
      φ.continuous_toRingHom.comp (W i).continuous_toK,
      fun b hb ↦ φ.map_mem_plus _ ((W i).toK_map_plus b hb), by
        rw [RingHom.comp_assoc, (W i).toK_comp_algebraMapB, hf]⟩, rfl⟩
  have hzlocal (i : ℕ) : ∃ W' : IntegralLocalTest M (v i).w,
      W'.toTestOverX = Z.family.member i ∧ W'.toV (v i).π = 0 := by
    obtain ⟨φ, _, hφ⟩ := projectResidue B i (y i)
    let f : (Y i).test.carrier →+* (Z.family.member i).test.carrier := φ.toRingHom
    have hf : f.comp (Y i).test.algebraMapB = (Z.family.member i).test.algebraMapB := φ.commutes
    exact ⟨⟨Z.family.member i, f.comp (Y i).toV,
      φ.continuous_toRingHom.comp (Y i).continuous_toV,
      fun b ↦ φ.map_mem_plus _ ((Y i).map_plus b), by
        rw [RingHom.comp_assoc, (Y i).commutes, hf]⟩, rfl,
      norm_eq_zero.mp ((hφ _).trans (hy i))⟩
  obtain ⟨D, ⟨E⟩, _⟩ := PrimeRows.enlarge X.family hv hxfield hxlocal
  let C := splitComparison M rationalSign
  let P := splitNormalization M rationalSign
  let t := P.chosenTail D.outer
  obtain ⟨j, hj⟩ := D.select t
  let s := P.chosenTail (D.diagonal j)
  let r := P.chosenTail Z.family
  have hs := hj s
  have hr := HorizontalComparison.Normalization.Tail.distinct_special v hv hzfield hzlocal r
  have hne : Nontrivial ((D.outer.member 0).test.carrier) := by
    have : Nontrivial (((D.row 0).member 0).test.carrier) := (D.field 0).1.nontrivial
    exact (familyTestProj (D.row 0) 0).toRingHom.domain_nontrivial
  obtain ⟨f, hf, hf₁⟩ := supportedFamilyElement D.outer 0 1
  have hf₀ : f ≠ 0 := fun he ↦ by
    let π : FamilyTestRing D.outer →+* (D.outer.member 0).test.carrier := (familyTestProj D.outer 0).toRingHom
    exact zero_ne_one ((map_zero π).symm.trans ((congrArg π he).symm.trans hf₁))
  have hd : Nontrivial (FamilyTestRing (D.diagonal j)) := by
    have : Nontrivial ((D.diagonal j).member 0).test.carrier := (D.field 0).1.nontrivial
    exact (familyTestProj (D.diagonal j) 0).toRingHom.domain_nontrivial
  exact ⟨g, c, M, C, P, U, V, X, Z, v, D, E, t, j, s, r, fun i ↦ ⟨hcentreW i, hcentreY i⟩,
    hxlocal, hzlocal, E.field, D.varying, ⟨f, hf₀, hf, hf₁⟩,
    (hs.and hr).mono (fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩), hd⟩

section

open LocalChart

private theorem seminorm_le_norm {K : Type u} [NormedField K] (p : MulRingSeminorm K)
    {t : K} (ht : ‖t‖ < 1) (ht₀ : t ≠ 0) (hp : p t = ‖t‖)
    (h : ∀ a : K, ‖a‖ ≤ 1 → p a ≤ 1) (a : K) : p a ≤ ‖a‖ := by
  by_contra! ha
  have hx := (norm_nonneg a).trans_lt ha
  have htpos := norm_pos_iff.mpr ht₀
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one htpos ((div_lt_one hx).mpr ha)
  have hsmall : ‖a‖ ^ m < p a ^ m * ‖t‖ := by
    rwa [div_pow, div_lt_iff₀ (pow_pos hx _), mul_comm] at hm
  obtain ⟨n, hn, hn'⟩ := exists_zpow_btwn_of_lt_mul hsmall (pow_pos hx _) htpos ht
  have hb : ‖a ^ m / t ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_zpow]
    exact (div_le_one (zpow_pos htpos _)).mpr hn.le
  have hz : p (t ^ n) = ‖t‖ ^ n := by
    calc
      p (t ^ n) = p t ^ n := map_zpow₀ p.toMonoidWithZeroHom _ _
      _ = _ := by rw [hp]
  apply hn'.not_ge
  calc
    p a ^ m = p (a ^ m) := (map_pow p a m).symm
    _ = p (a ^ m / t ^ n) * ‖t‖ ^ n := by
      rw [← hz, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero n ht₀)]
    _ ≤ _ := mul_le_of_le_one_left (zpow_pos htpos n).le (h _ hb)

private theorem normedField_normalizedSpectralNorm {B K : Type u} [CommRing B]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {t : K}
    (ht : ‖t‖ < 1) (ht₀ : t ≠ 0) (f : B →+* K) (hf : ∀ b, ‖f b‖ ≤ 1)
    (a : K) :
    normalizedSpectralNorm (normedFieldTest K t ht ht₀ f hf) t ‖t‖ a = ‖a‖ := by
  let S := normedFieldTest K t ht ht₀ f hf
  let q : RankOneSpectrum S t ‖t‖ :=
    ⟨(NormedField.toMulRingNorm K).toMulRingSeminorm,
      (show Continuous (fun a : K ↦ ‖a‖) from continuous_norm), fun _ hb ↦ hb, rfl⟩
  have h (x : RankOneSpectrum S t ‖t‖) : x.seminorm a ≤ ‖a‖ :=
    seminorm_le_norm (K := K) x.seminorm ht ht₀ x.normalized x.le_one_on_plus a
  show sSup (Set.range fun x : RankOneSpectrum S t ‖t‖ ↦ x.seminorm a) = ‖a‖
  refine le_antisymm (csSup_le ⟨_, ⟨q, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact h x
  · exact le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact h x⟩ ⟨q, rfl⟩

private def chartEndpointAt {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {M : IntegralModel c} {v : ChartPlace ℚ} (W : IntegralLocalTest M v.w)
    {ρ : ℝ} (x : RankOneSpectrum W.test (W.pt.coord 1) ρ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ChartEndpoint (v := v) W (W.toTestOverX.atRankOne x hρ hρ') ρ where
  field := W.toTestOverX.atRankOne_isFieldTest x hρ hρ'
  map := W.toTestOverX.toRankOne x hρ hρ'
  point := x
  norm a := by
    have := x.isUltrametricDist_completedResidueField
    have ht : ‖x.residueMap (W.pt.coord 1)‖ = ρ :=
      (x.norm_residueMap _).trans x.normalized
    let Z := W.toTestOverX.atRankOne x hρ hρ'
    let φ := W.toTestOverX.toRankOne x hρ hρ'
    have he := normedField_normalizedSpectralNorm (ht.trans_lt hρ')
        (norm_pos_iff.mp (ht.symm ▸ hρ))
        (x.residueMap.comp W.test.algebraMapB)
        (fun b ↦ (x.norm_residueMap _).trans_le (x.le_one_on_plus _ (W.test.map_mem_plus b)))
        (x.residueMap a)
    calc
      x.seminorm a = ‖x.residueMap a‖ := (x.norm_residueMap a).symm
      _ = normalizedSpectralNorm Z.test (Z.pt.coord 1) ‖x.residueMap (W.pt.coord 1)‖
          (φ.hom.toRingHom a) := by
        have hφ : φ.hom.toRingHom = x.residueMap :=
          x.residueFieldTestHom_toRingHom hρ hρ'
        have hz : Z.pt.coord 1 = x.residueMap (W.pt.coord 1) :=
          (PuncturedTowerPoint.map_coord φ.hom W.pt 1).trans
            (RingHom.congr_fun hφ _)
        rw [hz, hφ]
        exact he.symm
      _ = _ := congrArg (fun r ↦ normalizedSpectralNorm Z.test (Z.pt.coord 1) r
        (φ.hom.toRingHom a)) ht

end

open LocalChart in
/-- A mixed and a special endpoint on the connected U₂ over 2.
The same tower parameter is used at both ends. -/
theorem gluing_endpoints_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : ChartPlace ℚ) (T : TowerParameter v M)
      (L : LaurentChart (baseField v) (.integral 2 (by decide))) (z : ChartPoint T L)
      (X Y : TestOverX M)
      (x : ChartEndpoint (v := v) z.testOverV X (1 / 2))
      (y : ChartEndpoint (v := v) z.testOverV Y (1 / 2)),
      v.p = 2 ∧ IsUnit (z.pt.coord 1) ∧ x.point.seminorm (z.toV v.π) = 0 ∧
      0 < y.point.seminorm (z.toV v.π) ∧
      ConnectedSpace (RankOneSpectrum L.test (z.pt.coord 1) (1 / 2)) := by
  obtain ⟨g, c, w, _, M, _, _, _, hw, _⟩ :=
    multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two
  obtain ⟨v, _, hv⟩ := chartPlace_exists w
  have hp := hv.trans hw
  obtain ⟨T⟩ := towerParameter_nonempty v M
  obtain ⟨L⟩ := laurentChart_nonempty (baseField v) (.integral 2 (by decide))
  obtain ⟨z⟩ := chartPoint_nonempty T L
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hu, _, hc, _⟩ := HorizontalComparison.Normalization.Tail.integral_chart z hρ hρ'
  have hs := (unique_special_point z).exists
  rw [hp, Nat.cast_ofNat, ← one_div] at hs
  obtain ⟨x₀, hx₀⟩ := hs
  have hx : x₀.seminorm (z.pt.coord 1) = 1 / 2 := by
    obtain ⟨b, hb⟩ := T.root_mod_pi z.testOverV
    let t : L.test.carrier := T.root z.testOverV 0
    have he : t - z.pt.coord 1 = z.toV v.π * (show L.test.carrier from b) := hb
    have hzero : x₀.seminorm (t - z.pt.coord 1) = 0 := by
      rw [he, map_mul, hx₀, zero_mul]
    have hzero' : x₀.seminorm (z.pt.coord 1 - t) = 0 := by
      rw [← neg_sub, map_neg_eq_map, hzero]
    have h₁ := map_add_le_add x₀.seminorm (z.pt.coord 1 - t) t
    have h₂ := map_add_le_add x₀.seminorm (t - z.pt.coord 1) (z.pt.coord 1)
    rw [sub_add_cancel, hzero', zero_add] at h₁
    rw [sub_add_cancel, hzero, zero_add] at h₂
    exact (le_antisymm h₁ h₂).trans x₀.normalized
  let x : RankOneSpectrum L.test (z.pt.coord 1) (1 / 2) :=
    ⟨x₀.seminorm, x₀.continuous_seminorm, x₀.le_one_on_plus, hx⟩
  have hπ : z.toV v.π ≠ 0 := by
    intro h
    have hcoeff := z.constants v.π 0
    rw [h, map_zero, Pi.zero_apply, ite_eq_left (show (0 : exponents v.p).val = 0 from rfl)] at hcoeff
    have hzero := (injective_iff_map_eq_zero (algebraMap (v.w.adicCompletion ℚ) (baseField v).L)).mp
      (RingHom.injective _) _ hcoeff.symm
    have hvπ := v.uniformizer
    rw [hzero, map_zero] at hvπ
    exact WithZero.exp_ne_zero hvπ.symm
  have hn := (normalizedSpectralNorm_spec L.test _ hu
    (z.pt.isTopologicallyNilpotent 1) _ hρ hρ').2.2.2.2.2.2.1 (z.toV v.π)
  have hm : ∃ y : RankOneSpectrum L.test (z.pt.coord 1) (1 / 2),
      0 < y.seminorm (z.toV v.π) := by
    by_contra! h
    apply hπ (hn.mp _)
    exact le_antisymm (Real.iSup_le h le_rfl) (Real.iSup_nonneg fun y ↦ apply_nonneg y.seminorm _)
  obtain ⟨y, hy⟩ := hm
  exact ⟨g, c, M, v, T, L, z, _, _, chartEndpointAt z.testOverV x hρ hρ',
    chartEndpointAt z.testOverV y hρ hρ', hp, hu, hx₀, hy, hc⟩

section

private theorem liftPoint_base {B : Type u} [CommRing B] {S : UniformTateTest B}
    {t : S.carrier} {ρ : ℝ} (x : RankOneSpectrum S t ρ)
    {E : Type u} [CommRing E] [Algebra S.carrier E]
    (σ : letI := x.residueMap.toAlgebra
         E →ₐ[S.carrier] x.CompletedResidueField) :
    (x.liftPoint σ).basePoint = x := by
  let := x.residueMap.toAlgebra
  apply RankOneSpectrum.ext (MulRingSeminorm.ext fun a ↦ ?_)
  show (x.liftPoint σ).seminorm (algebraMap S.carrier E a) = x.seminorm a
  rw [RankOneSpectrum.liftPoint_seminorm, σ.commutes]
  exact x.norm_residueMap a

private theorem splitAlternatePoint {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (U : TestOverX M) (χ : ℚˣ →* ℤˣ)
    {ρ : ℝ} (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    let P := splitNormalization M χ
    letI := x.residueMap.toAlgebra
    ∃ τ : (P.J U).alg.obj →ₐ[U.test.carrier] x.CompletedResidueField,
      τ ≠ P.prescribedPoint U x hρ hρ' := by
  classical
  let P := splitNormalization M χ
  let V := U.atRankOne x hρ hρ'
  let φ := U.toRankOne x hρ hρ'
  let : Algebra (𝓞 ℚ) V.test.carrier := V.test.algebraMapB.toAlgebra
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier x.CompletedResidueField := x.residueMap.toAlgebra
  let σ := P.prescribedPoint U x hρ hρ'
  let i := (P.J U).points φ
  let E : (V.test.carrier ⊗[𝓞 ℚ] (ℤˣ → 𝓞 ℚ)) ≃ₐ[V.test.carrier] (ℤˣ → V.test.carrier) :=
    Algebra.TensorProduct.piScalarRight (𝓞 ℚ) V.test.carrier V.test.carrier ℤˣ
  let β : (ℤˣ → V.test.carrier) ≃ₐ[V.test.carrier] (ℤˣ → V.test.carrier) :=
    AlgEquiv.piCongrLeft V.test.carrier (fun _ : ℤˣ ↦ V.test.carrier) (Equiv.mulRight (-1 : ℤˣ))
  let α : (V.test.carrier ⊗[𝓞 ℚ] P.P.V.unop.obj) ≃ₐ[V.test.carrier]
      (V.test.carrier ⊗[𝓞 ℚ] P.P.V.unop.obj) := E.trans (β.trans E.symm)
  have hφ : φ.hom.toRingHom = (show U.test.carrier →+* V.test.carrier from x.residueMap) :=
    x.residueFieldTestHom_toRingHom hρ hρ'
  let σ' : (P.J U).alg.obj →ₐ[U.test.carrier] V.test.carrier :=
    { toRingHom := σ.toRingHom
      commutes' := fun b ↦ (σ.commutes b).trans (RingHom.congr_fun hφ b).symm }
  let τ' := i.symm (α.trans (i σ'))
  let τ : (P.J U).alg.obj →ₐ[U.test.carrier] x.CompletedResidueField :=
    { toRingHom := τ'.toRingHom
      commutes' := fun b ↦ (τ'.commutes b).trans (RingHom.congr_fun hφ b) }
  refine ⟨τ, fun h ↦ ?_⟩
  have h' : i (i.symm (α.trans (i σ'))) = i σ' :=
    congrArg i (AlgHom.ext fun b ↦ AlgHom.congr_fun h b)
  rw [i.apply_symm_apply] at h'
  have hα (s : V.test.carrier ⊗[𝓞 ℚ] P.P.V.unop.obj) : α s = s :=
    (i σ').injective (congrArg (fun e ↦ e s) h')
  let a : ℤˣ → V.test.carrier := Pi.single 1 1
  have ha : β a 1 = a 1 := by
    have h := congrArg (fun b ↦ E b 1) (hα (E.symm a))
    have hcancel : E (E.symm a) = a := E.apply_symm_apply a
    exact (congrArg (fun f ↦ β f 1) hcancel).symm.trans
      ((congrArg (fun f ↦ f 1) (E.apply_symm_apply (β (E (E.symm a))))).symm.trans
        (h.trans (congrArg (fun f ↦ f 1) hcancel)))
  have h₁ : a (1 * -1) = a 1 := ha
  dsimp only [a] at h₁
  rw [one_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h₁
  exact (show (0 : x.CompletedResidueField) ≠ 1 from zero_ne_one) h₁

private theorem alternateLift_offGraph {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {M : IntegralModel c} {C : HorizontalComparison M} (P : C.Normalization)
    (U : TestOverX M) (hu : IsUnit (U.pt.coord 1)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
    (τ : letI := x.residueMap.toAlgebra
         (P.J U).alg.obj →ₐ[U.test.carrier] x.CompletedResidueField)
    (hne : τ ≠ P.prescribedPoint U x hρ hρ') :
    x.liftPoint τ ∉ P.graph U hρ hρ' := by
  let := x.residueMap.toAlgebra
  change x.liftPoint τ ∈ RankOneSpectrum.sectionGraph (fun w ↦ P.prescribedPoint U w hρ hρ') → False
  rintro ⟨y, hy⟩
  have he : y = x := (liftPoint_base y _).symm.trans
    ((congrArg RankOneSpectrumOver.basePoint hy).trans (liftPoint_base x τ))
  subst y
  apply hne
  let s := P.graphSection U hu hρ hρ'
  ext a
  have h (b : (P.J U).alg.obj) :
      ‖P.prescribedPoint U x hρ hρ' b‖ = ‖τ b‖ :=
    (RankOneSpectrum.liftPoint_seminorm x _ b).symm.trans
      ((congrArg (fun z ↦ z.seminorm b) hy).trans (RankOneSpectrum.liftPoint_seminorm x τ b))
  have hs := P.graphSection_spec U hu hρ hρ' x a
  have hb := h (a - algebraMap U.test.carrier (P.J U).alg.obj (s a))
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes] at hb
  have hmap (b : U.test.carrier) : algebraMap U.test.carrier x.CompletedResidueField b =
      x.residueMap b := rfl
  rw [hmap, ← hs, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, hs] at hb
  exact hb

private theorem distinctLift_value {K L E : Type u} [Field K] [Field L] [Algebra K L]
    [CommRing E] [Algebra K E] [Module.Finite K E]
    (σ τ : E →ₐ[K] L) (s : E →ₐ[K] K) (hs : σ = (Algebra.ofId K L).comp s)
    (hne : σ ≠ τ) :
    ∃ a, σ a ≠ 0 ∧ τ a = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, σ b ≠ τ b := by
    by_contra! h
    exact hne (AlgHom.ext h)
  let d := b - algebraMap K E (s b)
  have hd : σ d = 0 := by
    rw [map_sub, σ.commutes, show σ b = algebraMap K L (s b) from AlgHom.congr_fun hs b, sub_self]
  have ht : τ d ≠ 0 := by
    rw [map_sub, τ.commutes, sub_ne_zero]
    exact fun he ↦ hb ((AlgHom.congr_fun hs b).trans he.symm)
  let p := minpoly K (τ d)
  have hp : p.coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero ((Algebra.IsIntegral.isIntegral d).map_of_comp_eq
      (RingHom.id K) τ.toRingHom (RingHom.ext fun b ↦ (τ.commutes b).symm)) ht
  refine ⟨Polynomial.aeval d p, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, hd, ← Polynomial.coeff_zero_eq_aeval_zero']
    rw [← map_zero (algebraMap K L)]
    exact (algebraMap K L).injective.ne hp
  · rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval K (τ d)

end

section

private theorem singletonLocalization {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {M : IntegralModel c} {S : TestOverX M} {ρ : ℝ}
    {z : ℝ → RankOneSpectrum S.test (S.pt.coord 1) ρ} (Q : PointProduct S z) :
    ∃ (b : Q.obj.test.carrier) (ν : RingSeminorm Q.obj.test.carrier),
      b ∈ Q.obj.test.plus ∧ IsIdempotentElem b ∧ Q.coord 0 b = 1 ∧ Q.coord 1 b = 0 ∧
      IsPowMul ν ∧ ν 1 = 1 ∧ ν (1 - b) = 0 ∧
      ∀ f, Tendsto (fun δ : ℝ ↦ sSup (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧
        r = ‖Q.coord i f‖})) (𝓝[<] 1) (𝓝 (ν f)) := by
  classical
  let d (i : ℝ) : (z i).CompletedResidueField := if i = 0 then 1 else 0
  have hd₀ : d 0 = 1 := ite_eq_left rfl
  have hd₁ : d 1 = 0 := ite_eq_right one_ne_zero
  have hd (i : ℝ) : ‖d i‖ ≤ 1 := by
    dsimp only [d]
    split <;> simp only [norm_one, le_refl, norm_zero, zero_le_one]
  obtain ⟨b, hb, huniq⟩ := (Q.bijection d).mp ⟨1, hd⟩
  have hbd (i : ℝ) : Q.coord i b = d i := hb i
  have hplus := (Q.plus b).mpr fun i ↦
    (congrArg (fun a ↦ ‖a‖) (hbd i)).trans_le (hd i)
  have hbb : IsIdempotentElem b := by
    refine huniq (b * b) fun i ↦ ?_
    show Q.coord i (b * b) = d i
    rw [map_mul, hbd]
    dsimp only [d]
    split <;> simp only [mul_one, mul_zero]
  obtain ⟨ν, hν, hlim⟩ := Q.localization_norm b hplus
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hlt : ∀ᶠ δ : ℝ in 𝓝[<] (1 : ℝ), δ < 1 :=
    self_mem_nhdsWithin
  have hnonneg : ∀ᶠ δ : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ δ :=
    nhdsWithin_le_nhds (le_mem_nhds zero_lt_one)
  have hvalue (f : Q.obj.test.carrier) : ν f = ‖Q.coord 0 f‖ := by
    apply tendsto_nhds_unique (hlim f)
    apply tendsto_const_nhds.congr'
    filter_upwards [hlt, hnonneg] with δ hδ hδ₀
    have hset : {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧ r = ‖Q.coord i f‖} = {‖Q.coord 0 f‖} := by
      ext r
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi₀ : i = 0 := by
          by_contra hi₀
          rw [hbd, show d i = 0 from ite_eq_right hi₀, norm_zero] at hi
          exact hi.not_ge hδ₀
        subst i
        exact Set.mem_singleton _
      · intro hr
        exact ⟨0, by rwa [hbd, hd₀, norm_one], Set.mem_singleton_iff.mp hr⟩
    rw [hset, csSup_insert bddAbove_singleton (Set.singleton_nonempty _), csSup_singleton,
      sup_eq_right.mpr (norm_nonneg _)]
  refine ⟨b, ν, hplus, hbb, (hbd 0).trans hd₀, (hbd 1).trans hd₁, hν, ?_, ?_, hlim⟩
  · rw [hvalue, map_one, norm_one]
  · rw [hvalue, map_sub, map_one, hbd, hd₀, sub_self, norm_zero]

end

/-- An uncountably indexed product on a split horizontal cover, meeting
both sides of the graph. An idempotent cuts out a proper nonempty
rational localization, so its quotient seminorm is neither zero nor faithful. -/
theorem gluing_horizontal_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (C : HorizontalComparison M) (P : C.Normalization)
      (L : P.GraphAffinoid (horizontalTestObj M) (1 / 2))
      (z : ℝ → RankOneSpectrumOver (horizontalTestObj M).test
        ((horizontalTestObj M).pt.coord 1) (1 / 2) (P.J (horizontalTestObj M)).alg.obj)
      (Q : PointProduct L.obj (fun i ↦ L.space.symm (z i))),
      (∀ i, IsHorizontal (z i).basePoint) ∧
      z 0 ∈ P.graph (horizontalTestObj M) Q.pos Q.lt ∧
      z 1 ∉ P.graph (horizontalTestObj M) Q.pos Q.lt ∧
      Q.point (pure 0) ≠ Q.point (pure 1) ∧
      IsSheafyWithIntegralElements Q.obj.test.plus ∧
      Nonempty (horizontalTestObj M ⟶ Q.obj) ∧
      (∃ a, Q.coord 0 (L.evaluate z Q a) ≠ 0 ∧ Q.coord 1 (L.evaluate z Q a) = 0) ∧
      ∃ (b : Q.obj.test.carrier) (ν : RingSeminorm Q.obj.test.carrier),
        b ∈ Q.obj.test.plus ∧ IsIdempotentElem b ∧ Q.coord 0 b = 1 ∧ Q.coord 1 b = 0 ∧
        IsPowMul ν ∧ ν 1 = 1 ∧ ν (1 - b) = 0 ∧
        ∀ f, Tendsto (fun δ : ℝ ↦ sSup (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧
          r = ‖Q.coord i f‖})) (𝓝[<] 1) (𝓝 (ν f)) := by
  classical
  obtain ⟨g, c, M, _, hcoord, _, _, _, ⟨x₀, hx₀⟩, _⟩ := rational_perfectedDisc_nonvacuous
  let U := horizontalTestObj M
  let C := splitComparison M rationalSign
  let P := splitNormalization M rationalSign
  let x : RankOneSpectrum U.test (U.pt.coord 1) (1 / 2) :=
    ⟨x₀.seminorm, x₀.continuous_seminorm, x₀.le_one_on_plus,
      (congrArg x₀.seminorm hcoord).trans x₀.normalized⟩
  have hx : IsHorizontal x := by
    intro b hb
    exact hx₀ b hb
  have hu : IsUnit (U.pt.coord 1) :=
    hcoord.symm ▸ sectionGraph_and_unramified_nonvacuous.1.isUnit
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨L⟩ := P.graphAffinoid_nonempty U hu hρ hρ'
  have hL : IsUnit (L.obj.pt.coord 1) := by
    have h := congrArg (fun p ↦ p.coord 1) L.base.map_pt
    rw [PuncturedTowerPoint.map_coord] at h
    exact h ▸ hu.map L.base.hom.toRingHom
  let := x.residueMap.toAlgebra
  let σ := P.prescribedPoint U x hρ hρ'
  obtain ⟨τ, hτ⟩ := splitAlternatePoint M U rationalSign x hρ hρ'
  let z (i : ℝ) := if i = 0 then x.liftPoint σ else x.liftPoint τ
  have hz₀ : z 0 = x.liftPoint σ := ite_eq_left rfl
  have hz₁ : z 1 = x.liftPoint τ := ite_eq_right one_ne_zero
  have hh (i : ℝ) : IsHorizontal (z i).basePoint := by
    dsimp only [z]
    split <;> rw [liftPoint_base] <;> exact hx
  obtain ⟨Q⟩ := PointProduct.exists_product hL hρ hρ' (fun i ↦ L.space.symm (z i))
  let s := P.graphSection U hu hρ hρ'
  have hσ : σ = (Algebra.ofId U.test.carrier x.CompletedResidueField).comp s :=
    AlgHom.ext fun b ↦ (P.graphSection_spec U hu hρ hρ' x b).symm
  have huField : IsField U.test.carrier := Field.toIsField (HorizontalField ℚ)
  let := huField.toField
  have hτσ : τ ≠ σ := hτ
  obtain ⟨a, ha₀, ha₁⟩ := distinctLift_value (K := U.test.carrier) (L := x.CompletedResidueField)
    (E := (P.J U).alg.obj) σ τ s hσ hτσ.symm
  have hex : Q.coord 0 (L.evaluate z Q a) ≠ 0 ∧ Q.coord 1 (L.evaluate z Q a) = 0 := by
    constructor
    · apply norm_ne_zero_iff.mp
      rw [L.evaluate_spec z Q, hz₀, RankOneSpectrum.liftPoint_seminorm]
      exact norm_ne_zero_iff.mpr ha₀
    · apply norm_eq_zero.mp
      rw [L.evaluate_spec z Q, hz₁, RankOneSpectrum.liftPoint_seminorm, ha₁, norm_zero]
  have hpoint (i : ℝ) (f : Q.obj.test.carrier) :
      (Q.point (pure i)).seminorm f = ‖Q.coord i f‖ :=
    tendsto_nhds_unique (Q.point_spec (pure i) f) (tendsto_pure_nhds _ i)
  have hdiff : Q.point (pure 0) ≠ Q.point (pure 1) := by
    intro he
    have hn := congrArg (fun q ↦ q.seminorm (L.evaluate z Q a)) he
    rw [hpoint, hpoint, hex.2, norm_zero, norm_eq_zero] at hn
    exact hex.1 hn
  refine ⟨g, c, M, C, P, L, z, Q, hh, ?_, ?_, hdiff, Q.sheafy,
    (L.horizontal_locus z Q hh).1, ⟨a, hex⟩, ?_⟩
  · rw [hz₀]
    exact ⟨x, rfl⟩
  · rw [hz₁]
    exact alternateLift_offGraph P U hu hρ hρ' x τ hτ
  exact singletonLocalization Q

section

variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

private theorem approach_of_distinct (A : AdmissibleFamily M ρ) (hA : DistinctPlaces A) :
    ∃ N : ℕ, Nonempty (Approach (familyTestObj (A.tail N)) ρ) := by
  have ha := (A.cond_a 1 one_ne_zero).2.1.eventually_const_lt (show (0 : ℝ) < 1 from zero_lt_one)
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at ha
  obtain ⟨N, hN⟩ := ha
  let D := A.tail N
  obtain ⟨p, _, hplace⟩ := hA
  have hx (i : ℕ) : Nonempty (RankOneSpectrum (D.member i).test ((D.member i).pt.coord 1) ρ) := by
    by_contra! he
    have hn := hN (i + N) (Nat.le_add_left N i)
    have hs : Set.range (fun x : RankOneSpectrum (D.member i).test ((D.member i).pt.coord 1) ρ ↦
        x.seminorm ((D.member i).test.algebraMapB 1)) = ∅ := Set.range_eq_empty _
    show False
    have hn' : 0 < sSup (Set.range
        (fun x : RankOneSpectrum (D.member i).test ((D.member i).pt.coord 1) ρ ↦
          x.seminorm ((D.member i).test.algebraMapB 1))) := hn
    rw [hs, Real.sSup_empty] at hn'
    exact lt_irrefl _ hn'
  let y (i : ℕ) := (hx i).some
  refine ⟨N, ⟨⟨D.hρ₀, D.hρ₁, familyCoord_unit D, fun i ↦ familyRankOne D i (y i), ?_, approach_constants D y⟩⟩⟩
  · intro i h
    let n := p (i + N)
    have hn : (n : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hplace (i + N)).1.ne_zero
    have hval := h (n : 𝓞 ℚ) hn
    rw [familyRankOne_const, map_natCast] at hval
    exact ((hplace (i + N)).2 (y i)).ne hval

private theorem free_parity (n : ℕ) (k : ℕ) :
    ∃ l : Ultrafilter ℕ, l.toFilter ≤ cofinite ∧
      ∀ᶠ i in l.toFilter, Even (i + n) ↔ Even k := by
  let f (i : ℕ) := 2 * i + k + n
  have hf : Function.Injective f := fun i j h ↦ by dsimp only [f] at h; omega
  let l := (Ultrafilter.of (cofinite : Filter ℕ)).map f
  refine ⟨l, ?_, ?_⟩
  · exact (Filter.map_mono (Ultrafilter.of_le cofinite)).trans hf.tendsto_cofinite
  · have h (i : ℕ) : Even (f i + n) ↔ Even k := by
      simp only [f, Nat.even_iff]
      omega
    exact (Filter.Eventually.of_forall h).filter_mono (Ultrafilter.of_le cofinite)

end

/-- The same sequence of base points can be lifted to the two sheets
alternately. Free ultrafilters see both sides of the comparison locus.
This checks the tail-to-product map away from the horizontal locus. -/
theorem gluing_comparison_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (C : HorizontalComparison M) (P : C.Normalization) (U : TestOverX M)
      (X : Approach U (1 / 2)) (L : P.GraphAffinoid U (1 / 2))
      (z : ℕ → RankOneSpectrumOver U.test (U.pt.coord 1) (1 / 2) (P.J U).alg.obj)
      (t : P.Tail X.family)
      (Q : PointProduct L.obj (fun i ↦ L.space.symm (z (i + t.start))))
      (D : L.ComparisonMap X z t Q) (l m : Ultrafilter ℕ),
      (∀ i, (z i).basePoint = X.x i) ∧
      (∀ i, z i ∈ P.graph U X.pos X.lt ↔ Even i) ∧
      l.toFilter ≤ cofinite ∧ m.toFilter ≤ cofinite ∧
      Q.point l ∈ D.locus ∧ Q.point m ∉ D.locus ∧ Nontrivial Q.obj.test.carrier := by
  classical
  obtain ⟨g, c, M, _, _, _, A, _, _, _, _, _, _, _, _, _, hA, _⟩ := jointFamily
  obtain ⟨N, ⟨X⟩⟩ := approach_of_distinct A hA
  let U := familyTestObj (A.tail N)
  let C := splitComparison M rationalSign
  let P := splitNormalization M rationalSign
  choose τ hτ using fun i ↦ splitAlternatePoint M U rationalSign (X.x i) X.pos X.lt
  let z (i : ℕ) := if Even i then (X.x i).liftPoint (P.prescribedPoint U (X.x i) X.pos X.lt)
    else (X.x i).liftPoint (τ i)
  have hz (i : ℕ) : (z i).basePoint = X.x i := by
    dsimp only [z]
    split <;> exact liftPoint_base _ _
  have hg (i : ℕ) : z i ∈ P.graph U X.pos X.lt ↔ Even i := by
    by_cases hi : Even i
    · exact iff_of_true (⟨X.x i, (ite_eq_left hi).symm⟩) hi
    · refine iff_of_false ?_ hi
      rw [show z i = (X.x i).liftPoint (τ i) from ite_eq_right hi]
      exact alternateLift_offGraph P U X.unit X.pos X.lt (X.x i) (τ i) (hτ i)
  obtain ⟨L⟩ := P.graphAffinoid_nonempty U X.unit X.pos X.lt
  have hL : IsUnit (L.obj.pt.coord 1) := by
    have h := congrArg (fun p ↦ p.coord 1) L.base.map_pt
    rw [PuncturedTowerPoint.map_coord] at h
    exact h ▸ X.unit.map L.base.hom.toRingHom
  let t := P.chosenTail X.family
  obtain ⟨Q⟩ := PointProduct.exists_product hL X.pos X.lt
    (fun i ↦ L.space.symm (z (i + t.start)))
  obtain ⟨D⟩ := L.comparisonMap_nonempty X z t Q hz
  obtain ⟨l, hl, hl'⟩ := free_parity t.start 0
  obtain ⟨m, hm, hm'⟩ := free_parity t.start 1
  have hlocus := D.coordinates hz
  have hlmem : ∀ᶠ i in l.toFilter, Q.point (pure i) ∈ D.locus := by
    filter_upwards [hlocus.filter_mono hl, hl'] with i hi he
    exact hi.mpr ((hg _).mpr (he.mpr ⟨0, rfl⟩))
  have hmmem : ∀ᶠ i in m.toFilter, Q.point (pure i) ∈ D.locusᶜ := by
    filter_upwards [hlocus.filter_mono hm, hm'] with i hi he
    exact fun h ↦ (by decide : ¬ Even (1 : ℕ)) (he.mp ((hg _).mp (hi.mp h)))
  exact ⟨g, c, M, C, P, U, X, L, z, t, Q, D, l, m, hz, hg, hl, hm,
    D.clopen.1.mem_of_tendsto (Q.point_tendsto l) hlmem,
    D.clopen.2.isClosed_compl.mem_of_tendsto (Q.point_tendsto m) hmmem,
    (Q.coord 0).domain_nontrivial⟩


/-- The split rational example has a nontrivial action, distinct global
maps, a nonzero section and a genuine geometric fibre. This tests both
assembly statements at the same base and the same chosen cover. -/
theorem gluing_descent_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (C : HorizontalComparison M) (P : C.Normalization)
      (a : ℚˣ) (U : TestOverX M) (hu : IsUnit (U.pt.coord 1))
      (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
      (f : C.Y ⟶ C.Y),
      P.P.ρ a ≠ 1 ∧ (restrictToHorizontal M).map f ≠ 𝟙 _ ∧
      (P.graphSection U hu (ρ := 1 / 2) (by norm_num) (by norm_num)).toFun 1 ≠ 0 ∧
      e.hom.toCoverHom.app U = (P.testIso U).toAlgHom ∧
      Nontrivial ((horizontalFiberFunctor M (AlgebraicClosure (HorizontalField ℚ))).obj C.Y) ∧
      Nontrivial (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of ℚˣ)) := by
  classical
  obtain ⟨g, c, M, _, hcoord, _, _, _, _, _⟩ := rational_perfectedDisc_nonvacuous
  let U := horizontalTestObj M
  have hu : IsUnit (U.pt.coord 1) := by
    show IsUnit ((horizontalPoint M).coord 1)
    exact hcoord.symm ▸ sectionGraph_and_unramified_nonvacuous.1.isUnit
  let B := splitAction (𝓞 ℚ) rationalSign
  let C := splitComparison M rationalSign
  let P := splitNormalization M rationalSign
  obtain ⟨e, he, _⟩ := P.global_iso
  let a : ℚˣ := -1
  let k : B ⟶ B :=
    { hom := (B.ρ a).asHom
      comm := fun b ↦ by rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm] }
  let f : C.Y ⟶ C.Y := (pullbackToQuotient M).map k
  let s : ℤˣ → 𝓞 ℚ := Pi.single 1 1
  have hs₁ : s 1 = 1 := Pi.single_eq_same _ _
  have hs₂ : s (-1) = 0 := Pi.single_eq_of_ne (by decide) _
  have ha : P.P.ρ a ≠ 1 := by
    intro h
    have h' := congrArg (fun α : End B.V ↦
      (α.asHom.unop.hom.hom s : ℤˣ → 𝓞 ℚ) 1) (show B.ρ a = 1 from h)
    have hcalc : s (1 * rationalSign (-1)) = s 1 := h'
    rw [one_mul, rationalSign_neg_one, hs₁, hs₂] at hcalc
    exact zero_ne_one hcalc
  let A := HorizontalField ℚ
  let : Algebra (𝓞 ℚ) A := U.test.algebraMapB.toAlgebra
  let E := Algebra.TensorProduct.piScalarRight (𝓞 ℚ) A A ℤˣ
  let t : A ⊗[𝓞 ℚ] (ℤˣ → 𝓞 ℚ) := 1 ⊗ₜ[𝓞 ℚ] s
  have hmap (b : ℤˣ) : E (1 ⊗ₜ[𝓞 ℚ] s) b = algebraMap (𝓞 ℚ) A (s b) :=
    (Algebra.TensorProduct.piScalarRight_tmul_apply _ _ _ _ _ _).trans
      ((Algebra.smul_def _ _).trans (mul_one _))
  have hf : (restrictToHorizontal M).map f ≠ 𝟙 _ := by
    intro h
    have h' := congrArg (fun α : (restrictToHorizontal M).obj C.Y ⟶ _ ↦
      E (α.toAlgHom t) 1) h
    have heq : E (1 ⊗ₜ[𝓞 ℚ] (fun i ↦ s (i * rationalSign a))) 1 = E t 1 := h'
    rw [Algebra.TensorProduct.piScalarRight_tmul_apply, Algebra.smul_def, mul_one, one_mul,
      rationalSign_neg_one, hs₂, map_zero, hmap, hs₁, map_one] at heq
    exact zero_ne_one heq
  have hsec : (P.graphSection U hu (ρ := 1 / 2) (by norm_num) (by norm_num)).toFun 1 ≠ 0 :=
    (map_one (P.graphSection U hu (ρ := 1 / 2) (by norm_num) (by norm_num))).trans_ne
      (show (1 : A) ≠ 0 from one_ne_zero)
  let Ω := AlgebraicClosure A
  let x (i : ℤˣ) : (A ⊗[𝓞 ℚ] (ℤˣ → 𝓞 ℚ)) →ₐ[A] Ω :=
    (Algebra.ofId A Ω).comp ((Pi.evalAlgHom A (fun _ : ℤˣ ↦ A) i).comp E.toAlgHom)
  have hx (i : ℤˣ) : x i t =
      algebraMap A Ω (algebraMap (𝓞 ℚ) A (s i)) := congrArg (algebraMap A Ω) (hmap i)
  have hgeom : Nontrivial ((horizontalFiberFunctor M Ω).obj C.Y) := by
    refine ⟨⟨x 1, x (-1), fun h ↦ ?_⟩⟩
    have h' := AlgHom.congr_fun (show x 1 = x (-1) from h) t
    rw [hx, hx, hs₁, hs₂, map_one, map_one, map_zero, map_zero] at h'
    exact one_ne_zero h'
  exact ⟨g, c, M, C, P, a, U, hu, e, f, ha, hf, hsec, he U, hgeom, signCompletion_nontrivial⟩


end Masullo.PartIV.Chapter1
