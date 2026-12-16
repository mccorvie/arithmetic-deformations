module

public import Masullo.PartIV.Chapter1.UniversalCoversIntegral
public import Masullo.PartIV.Chapter1.GenericFibrePoint
import Masullo.PartIV.Chapter1.UniversalCoversObstruction_Imports

/-! Complete (2026-12-13), §IV.1.10.1, pp. 405–406 (iv:testobs, iv:obst). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.UniversalCovers

open Masullo.ADIII NumberField CategoryTheory TauCeti
open ValuationSpectrum Huber

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Hur" => (maximalUnramifiedExtension H)

local notation "Functions" => C(Dhat, HorizontalField Hur)
local notation "BigBase" => LocallyConstant Dhat (𝓞 Hur)

/-- Paper: Complete IV.1.10.1.2, p. 405. The test W with its Huber pair.
On compact P the compact-open topology is uniform convergence for the z-adic norm. -/
structure Test (F H : Type) [Field F] [Field H] [NumberField H] where
  S : UniformTateTest (𝓞 H)
  read : S.carrier ≃+*
    C(ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ),
      HorizontalField (maximalUnramifiedExtension H))
  topology : IsHomeomorph read
  plus : ∀ f, f ∈ S.plus ↔ ∀ α,
    read f α ∈ HorizontalField.powerSeriesSubring (maximalUnramifiedExtension H)
  constants : ∀ b α, read (S.algebraMapB b) α =
    algebraMap (maximalUnramifiedExtension H) _
      (algebraMap H (maximalUnramifiedExtension H) (b : H))

section

open Filter Topology

private theorem horizontal_mem_plus {K : Type} [Field K] (x : HorizontalField K) :
    x ∈ HorizontalField.powerSeriesSubring K ↔
      Valued.v (HorizontalField.toLaurentSeries K x) ≤ 1 :=
  (HorizontalField.mem_powerSeriesSubring_iff K x).trans
    (LaurentSeries.val_le_one_iff_eq_coe K x).symm

private theorem laurent_powerBounded_le_one {K : Type} [Field K]
    {x : LaurentSeries K} (hx : IsPowerBounded x) : Valued.v x ≤ 1 := by
  by_contra! h
  have hx₀ : x ≠ 0 := fun e ↦ by rw [e, map_zero] at h; exact (not_lt_of_ge zero_le) h
  have hi : Valued.v (R := LaurentSeries K) x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h
  let v := Valued.v (R := LaurentSeries K)
  obtain ⟨m, hm⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset
    (Valued.tendsto_zero_pow_of_v_lt_one hi : IsTopologicallyNilpotent (x⁻¹ : LaurentSeries K))
    ((Valued.hasBasis_nhds_zero (LaurentSeries K) _).mem_of_mem (i := 1) trivial)
  have hm' := hm (Set.mul_mem_mul (Set.mem_singleton (x⁻¹ ^ m)) ⟨m, rfl⟩)
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hx₀)] at hm'
  exact (lt_irrefl (1 : v.ValueGroup₀)) (by simpa only [Set.mem_ofPred_eq, map_one, Units.val_one]
    using hm')

private theorem function_ball_basis {X L Γ : Type} [TopologicalSpace X] [CompactSpace X]
    [Ring L] [LinearOrderedCommGroupWithZero Γ] [Valued L Γ] :
    let v := Valued.v (R := L)
    (𝓝 (0 : C(X, L))).HasBasis (fun _ ↦ True)
      (fun γ : v.ValueGroup₀ˣ ↦ {f | ∀ a, v.restrict (f a) < γ.val}) := by
  rw [nhds_eq_comap_uniformity]
  simpa only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, zero_apply, sub_zero] using
    ((Valued.hasBasis_uniformity L Γ).compactConvergenceUniformity_of_compact
      (α := X)).comap (Prod.mk (0 : C(X, L)))

end

/-- Paper: Complete IV.1.10.1.2, p. 405. The displayed function rings form a uniform Tate test. -/
theorem test_nonempty : Nonempty (Test F H) := by
  let B := HorizontalField.powerSeriesSubring Hur
  let A : Subring Functions :=
    ⨅ α : Dhat, B.comap (FunLike.evalRingHom Functions α)
  have hA (f : Functions) : f ∈ A ↔ ∀ α, f α ∈ B := Subring.mem_iInf
  let v := Valued.v (R := LaurentSeries Hur)
  have basis :
      (nhds (0 : Functions)).HasBasis (fun _ ↦ True)
        (fun γ : v.ValueGroup₀ˣ ↦ {f | ∀ α,
          v.restrict (HorizontalField.toLaurentSeries Hur (f α)) < γ.val}) :=
    function_ball_basis (X := Dhat) (L := LaurentSeries Hur)
  have hOpen : IsOpen (A : Set Functions) := by
    apply A.toAddSubgroup.isOpen_of_mem_nhds
    refine basis.mem_iff.mpr ⟨1, trivial, fun f hf ↦ (hA f).mpr fun α ↦ ?_⟩
    exact (horizontal_mem_plus _).mpr (v.restrict_le_one_iff.mp (hf α).le)
  have hBounded : IsBounded (A : Set Functions) := by
    refine isBounded_iff.mpr fun U hU ↦ ?_
    obtain ⟨γ, _, hγ⟩ := basis.mem_iff.mp hU
    refine ⟨_, basis.mem_of_mem (i := γ) trivial, ?_⟩
    rintro _ ⟨f, hf, g, hg, rfl⟩
    apply hγ
    intro α
    simp only [mul_apply, map_mul]
    have hg' := v.restrict_le_one_iff.mpr ((horizontal_mem_plus _).mp ((hA g).mp hg α))
    exact (mul_le_of_le_one_right zero_le hg').trans_lt (hf α)
  let := horizontalField_isTateRing Hur
  obtain ⟨z, hz⟩ := IsTateRing.exists_isPseudoUniformizer (A := HorizontalField Hur)
  have hz' := hz.map (φ := algebraMap (HorizontalField Hur) Functions) ContinuousMap.continuous_const'
  let : IsTateRing Functions := IsTateRing.of_isOpen_isBounded A hOpen hBounded hz'
  have hUniform : IsUniform Functions := isUniform_iff.mpr (hBounded.subset fun f hf ↦
    (hA f).mpr fun α ↦ (horizontal_mem_plus _).mpr (laurent_powerBounded_le_one
      (IsPowerBounded.map_of_isPseudoUniformizer (φ := FunLike.evalRingHom Functions α)
        hz' (continuous_eval_const α).continuousAt hf)))
  have : IsUniformAddGroup Functions := by
    have he := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
      (α := Dhat) (β := HorizontalField Hur)
    exact ⟨he.uniformContinuous_iff.mpr ((he.uniformContinuous.comp uniformContinuous_fst).sub
      (he.uniformContinuous.comp uniformContinuous_snd))⟩
  let b := (algebraMap (HorizontalField Hur) Functions).comp
    ((genericTest Hur).algebraMapB.comp (ringOfIntegersToField H Hur))
  refine ⟨{ S := { carrier := Functions
                   isUniform := hUniform
                   plus := A
                   isOpen_plus := hOpen
                   le_powerBounded := ?_
                   isIntegrallyClosed_plus := ?_
                   algebraMapB := b
                   map_mem_plus := fun r ↦ (hA _).mpr fun _ ↦
                     (genericTest Hur).map_mem_plus (ringOfIntegersToField H Hur r) }
            read := RingEquiv.refl _
            topology := (Homeomorph.refl Functions).isHomeomorph
            plus := hA
            constants := fun _ _ ↦ rfl }⟩
  · intro f hf
    exact mem_powerBoundedSubring.mpr (isPowerBounded_iff.mpr
      (hBounded.subset fun _ ⟨n, hn⟩ ↦ hn ▸ A.pow_mem hf n))
  · intro f hf
    apply (hA f).mpr
    intro α
    let ev := FunLike.evalRingHom Functions α
    let evPlus := (ev.comp A.subtype).codRestrict B (fun a ↦ (hA _).mp a.property α)
    exact horizontalField_isIntegrallyClosed Hur (f α)
      (hf.map_of_comp_eq evPlus ev rfl)

variable (W : Test F H)

section

open Filter Topology

private def horizontalOrder (K : Type) [Field K] :
    Valuation (HorizontalField K) (WithZero (Multiplicative ℤ)) :=
  Valued.v (R := LaurentSeries K)

private theorem horizontalOrder_continuous (K : Type) [Field K] :
    (horizontalOrder K).IsContinuous :=
  Valued.isContinuous_v (R := LaurentSeries K)

private theorem horizontalOrder_compare {K : Type} [Field K] (x y : HorizontalField K) :
    horizontalOrder K x ≤ horizontalOrder K y ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring K, x = a * y := by
  constructor
  · intro h
    by_cases hy : y = 0
    · subst y
      rw [map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact ⟨0, zero_mem _, by rw [h, mul_zero]⟩
    · refine ⟨x / y, (horizontal_mem_plus _).mpr ?_, div_mul_cancel₀ x hy |>.symm⟩
      have hy' : horizontalOrder K y ≠ 0 := fun hz ↦ hy ((Valuation.zero_iff _).mp hz)
      change horizontalOrder K (x / y) ≤ 1
      rw [map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.mpr hy')).mpr h
  · rintro ⟨a, ha, rfl⟩
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le ((horizontal_mem_plus _).mp ha)

private theorem horizontal_X_pseudoUniformizer (K : Type) [Field K] :
    IsPseudoUniformizer (HorizontalField.ofPowerSeries K PowerSeries.X) := by
  have hv := (LaurentSeries.valuation_X_pow (K := K) 1).le
  rw [pow_one, Nat.cast_one] at hv
  exact isPseudoUniformizer_iff.mpr ⟨isUnit_iff_ne_zero.mpr (by
    change (HahnSeries.ofPowerSeries ℤ K PowerSeries.X : LaurentSeries K) ≠ 0
    rw [HahnSeries.ofPowerSeries_X]
    exact HahnSeries.single_ne_zero one_ne_zero), Valued.tendsto_zero_pow_of_le_exp_neg_one hv⟩

private theorem exists_clopen_divisible {X K : Type} [TopologicalSpace X] [Field K]
    (f : C(X, HorizontalField K)) (α : X) (hα : f α = 0) (m : ℕ) :
    ∃ V : Set X, IsClopen V ∧ α ∈ V ∧ ∀ β ∈ V,
      ∃ a ∈ HorizontalField.powerSeriesSubring K,
        f β = (HorizontalField.ofPowerSeries K PowerSeries.X) ^ m * a := by
  let z := HorizontalField.ofPowerSeries K PowerSeries.X
  let u := (z ^ m)⁻¹
  have hz := (horizontal_X_pseudoUniformizer K).isUnit.ne_zero
  have hB : IsClopen (HorizontalField.powerSeriesSubring K : Set (HorizontalField K)) := by
    rw [show (HorizontalField.powerSeriesSubring K : Set (HorizontalField K)) =
      ((Valued.v (R := LaurentSeries K)).integer : Set (LaurentSeries K)) from
      Set.ext horizontal_mem_plus]
    exact Valued.isClopen_integer (LaurentSeries K)
  refine ⟨(fun β ↦ u * f β) ⁻¹' _, hB.preimage (continuous_const.mul f.continuous), ?_, ?_⟩
  · exact show u * f α ∈ HorizontalField.powerSeriesSubring K by rw [hα, mul_zero]; exact zero_mem _
  · intro β hβ
    exact ⟨u * f β, hβ, by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hz), one_mul]⟩

private def readConst (W : Test F H) : HorizontalField Hur →+* W.S.carrier :=
  W.read.symm.toRingHom.comp (algebraMap (HorizontalField Hur) Functions)

private theorem read_readConst (x : HorizontalField Hur) (α : Dhat) :
    W.read (readConst W x) α = x := by
  exact congrArg (fun f : Functions ↦ f α) (W.read.apply_symm_apply _)

private theorem continuous_readConst : Continuous (readConst W) :=
  (W.read.toEquiv.isHomeomorph_iff.mp W.topology).2.comp ContinuousMap.continuous_const'

private def clopenCharacteristic {U : Set Dhat} (hU : IsClopen U) : W.S.carrier :=
  W.read.symm (LocallyConstant.charFn (HorizontalField Hur) hU : Functions)

private theorem read_characteristic {U : Set Dhat} (hU : IsClopen U) (α : Dhat) :
    W.read (clopenCharacteristic W hU) α = U.indicator 1 α := by
  exact congrArg (fun f : Functions ↦ f α) (W.read.apply_symm_apply _)

private theorem exists_characteristic_point (p : ↥(spa W.S.plus)) :
    ∃ α : Dhat, ∀ (U : Set Dhat) (hU : IsClopen U),
      α ∈ U → p.val.valuation (clopenCharacteristic W hU) ≠ 0 := by
  classical
  let I := {U : {V : Set Dhat // IsClopen V} //
    p.val.valuation (clopenCharacteristic W U.property) ≠ 0}
  let U (i : I) : Set Dhat := i.val.val
  have hfinite (s : Finset I) : (⋂ i ∈ s, U i).Nonempty := by
    let b (i : I) := clopenCharacteristic W i.val.property
    have hp : p.val.valuation (∏ i ∈ s, b i) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ i.property
    have hprod : (∏ i ∈ s, b i) ≠ 0 := fun h ↦ hp (h ▸ map_zero _)
    obtain ⟨α, hα⟩ : ∃ α, W.read (∏ i ∈ s, b i) α ≠ 0 := by
      by_contra! h
      exact hprod (W.read.injective (by rw [map_zero]; exact ContinuousMap.ext h))
    refine ⟨α, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    by_contra h
    apply hα
    let ev := (FunLike.evalRingHom Functions α).comp W.read.toRingHom
    change ev (∏ i ∈ s, b i) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero hi (by
      change W.read (b i) α = 0
      rw [read_characteristic, Set.indicator_of_notMem h])
  obtain ⟨α, hα⟩ := CompactSpace.iInter_nonempty (fun i : I ↦ i.val.property.1) hfinite
  refine ⟨α, fun V hV hαV ↦ ?_⟩
  have hzero (hc : p.val.valuation (clopenCharacteristic W hV.compl) ≠ 0) : False :=
    (Set.mem_iInter.mp hα (⟨⟨Vᶜ, hV.compl⟩, hc⟩ : I)) hαV
  have heq : clopenCharacteristic W hV + clopenCharacteristic W hV.compl = 1 := by
    apply W.read.injective
    rw [map_add, map_one]
    ext β
    simp only [add_apply, read_characteristic, one_apply]
    by_cases h : β ∈ V
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show β ∉ Vᶜ from not_not_intro h),
        add_zero]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (show β ∈ Vᶜ from h), zero_add]
      rfl
  intro hz
  have hh := p.val.valuation.map_add (clopenCharacteristic W hV) (clopenCharacteristic W hV.compl)
  rw [heq, map_one, hz, not_ne_iff.mp hzero, max_self] at hh
  exact not_le_of_gt zero_lt_one hh

private theorem valuation_eq_at_characteristic_point (p : ↥(spa W.S.plus)) (α : Dhat)
    (hα : ∀ (U : Set Dhat) (hU : IsClopen U),
      α ∈ U → p.val.valuation (clopenCharacteristic W hU) ≠ 0) (f : W.S.carrier) :
    p.val.valuation f = p.val.valuation (readConst W (W.read f α)) := by
  let v := p.val.valuation
  have hcont := (isContinuous_def _).mp ((mem_spa_iff _ _).mp p.property).1
  have hvanish (g : W.S.carrier) (hg : W.read g α = 0) : v g = 0 := by
    by_contra hz
    let z := readConst W (HorizontalField.ofPowerSeries Hur PowerSeries.X)
    have hzp : IsPseudoUniformizer z :=
      (horizontal_X_pseudoUniformizer Hur).map (continuous_readConst W)
    obtain ⟨m, hm⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent (v := v)
      ((Valuation.isContinuous_def.mp hcont g).mem_nhds
        (by rw [Set.mem_ofPred_eq, map_zero]; exact pos_iff_ne_zero.mpr hz))
      hzp.isTopologicallyNilpotent
    obtain ⟨U, hU, hαU, hdiv⟩ := exists_clopen_divisible (W.read g) α hg m
    let b := clopenCharacteristic W hU
    have hb : v b = 1 := by
      have hi : b * b = b := by
        apply W.read.injective
        rw [map_mul]
        ext β
        simp only [mul_apply, b, read_characteristic]
        by_cases h : β ∈ U
        · simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one]
        · simp only [Set.indicator_of_notMem h, mul_zero]
      exact mul_left_cancel₀ (hα U hU hαU) (by rw [← map_mul, hi, mul_one])
    obtain ⟨u, hu⟩ := hzp.isUnit
    have hab : (↑(u⁻¹) : W.S.carrier) ^ m * (b * g) ∈ W.S.plus := by
      apply (W.plus _).mpr
      intro β
      have hu' : W.read (↑(u⁻¹) : W.S.carrier) β =
          (HorizontalField.ofPowerSeries Hur PowerSeries.X)⁻¹ := by
        have he := congrArg (fun x ↦ W.read x β) (Units.inv_mul u)
        simp only [map_mul, map_one, mul_apply, one_apply, hu] at he
        rw [show W.read z β = _ from read_readConst W _ β] at he
        exact eq_inv_of_mul_eq_one_left he
      simp only [map_mul, map_pow, mul_apply, pow_apply, hu', b, read_characteristic]
      by_cases hβ : β ∈ U
      · obtain ⟨a, ha, h⟩ := hdiv β hβ
        rw [Set.indicator_of_mem hβ, Pi.one_apply, one_mul, h, ← mul_assoc,
          inv_pow, inv_mul_cancel₀ (pow_ne_zero m (horizontal_X_pseudoUniformizer Hur).isUnit.ne_zero),
          one_mul]
        exact ha
      · rw [Set.indicator_of_notMem hβ, zero_mul, mul_zero]
        exact zero_mem _
    let a := (↑(u⁻¹) : W.S.carrier) ^ m * (b * g)
    have heq : (u : W.S.carrier) ^ m * a = b * g := by
      rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, one_mul]
    have hle : v (b * g) ≤ v (z ^ m) := by
      rw [← heq, map_mul, hu]
      exact mul_le_of_le_one_right zero_le (valuation_le_one_of_mem_spa p.property hab)
    rw [map_mul, hb, one_mul] at hle
    exact (not_lt_of_ge hle) (by rwa [map_pow])
  let k := readConst W (W.read f α)
  have hd : v (f - k) = 0 := hvanish _ (by rw [map_sub, sub_apply, read_readConst, sub_self])
  apply le_antisymm
  · have hh := v.map_add (f - k) k
    rwa [sub_add_cancel, hd, max_eq_right zero_le] at hh
  · have hh := v.map_sub f (f - k)
    rwa [sub_sub_cancel, hd, max_eq_left zero_le] at hh

private theorem valuation_constant_compare (p : ↥(spa W.S.plus)) (x y : HorizontalField Hur) :
    p.val.valuation (readConst W x) ≤ p.val.valuation (readConst W y) ↔
      horizontalOrder Hur x ≤ horizontalOrder Hur y := by
  let v := p.val.valuation.comap (readConst W)
  have hcont := ((isContinuous_def _).mp ((mem_spa_iff _ _).mp p.property).1).comap
    (continuous_readConst W)
  change v x ≤ v y ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hxy
    have hx : x ≠ 0 := fun e ↦ by
      rw [e, map_zero] at hxy
      exact (not_lt_of_ge zero_le) hxy
    have hsmall : horizontalOrder Hur (y / x) < 1 := by
      rw [map_div₀]
      exact (div_lt_one₀ (zero_le.trans_lt hxy)).mpr hxy
    have hn : IsTopologicallyNilpotent (y / x) :=
      Valued.tendsto_zero_pow_of_v_lt_one (R := LaurentSeries Hur) hsmall
    have hvx : v x ≠ 0 := (isUnit_iff_ne_zero.mpr hx).map v.toMonoidHom |>.ne_zero
    have hlt : v (y / x) < 1 := hcont.lt_one_of_isTopologicallyNilpotent hn
    rw [map_div₀] at hlt
    exact (not_lt_of_ge h) ((div_lt_one₀ (pos_iff_ne_zero.mpr hvx)).mp hlt)
  · obtain ⟨a, ha, rfl⟩ := (horizontalOrder_compare x y).mp h
    rw [map_mul]
    refine mul_le_of_le_one_left zero_le (valuation_le_one_of_mem_spa p.property ?_)
    exact (W.plus _).mpr fun α ↦ (read_readConst W a α).symm ▸ ha

private def testOrderAt (α : Dhat) : Valuation W.S.carrier (WithZero (Multiplicative ℤ)) :=
  (horizontalOrder Hur).comap ((FunLike.evalRingHom Functions α).comp W.read.toRingHom)

private theorem testOrderAt_vle (α : Dhat) (f g : W.S.carrier) :
    (ofValuation (testOrderAt W α)).valuation f ≤ (ofValuation (testOrderAt W α)).valuation g ↔
      horizontalOrder Hur (W.read f α) ≤ horizontalOrder Hur (W.read g α) := by
  rw [valuation_le_iff, vle_ofValuation]
  rfl

private theorem testOrderAt_mem (α : Dhat) : ofValuation (testOrderAt W α) ∈ spa W.S.plus := by
  refine (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff _).mpr ?_, fun f hf ↦ ?_⟩
  · exact (horizontalOrder_continuous Hur).comap ((continuous_eval_const α).comp W.topology.continuous)
  · rw [← valuation_le_iff, testOrderAt_vle, map_one, one_apply, map_one]
    exact (horizontal_mem_plus _).mp ((W.plus _).mp hf α)

private theorem testOrderAt_continuous :
    Continuous (fun α : Dhat ↦ ofValuation (testOrderAt W α)) := by
  rw [instTopologicalSpace_eq_generateFrom, continuous_generateFrom_iff]
  rintro _ ⟨f, g, rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro α hα
  have hmem (β : Dhat) : β ∈ (fun γ ↦ ofValuation (testOrderAt W γ)) ⁻¹' basicOpen f g ↔
      horizontalOrder Hur (W.read f β) ≤ horizontalOrder Hur (W.read g β) ∧
        horizontalOrder Hur (W.read g β) ≠ 0 := by
    rw [Set.mem_preimage, mem_basicOpen_iff, vle_ofValuation, vle_ofValuation, map_zero,
      nonpos_iff_eq_zero]
    rfl
  obtain ⟨hf, hg⟩ := (hmem α).mp hα
  have hc := horizontalOrder_continuous Hur
  have hball : IsOpen {β : Dhat | horizontalOrder Hur (W.read f β) ≤
      horizontalOrder Hur (W.read g α)} := (hc.isOpen_le hg).preimage (W.read f).continuous
  have hsphere : IsOpen {β : Dhat | horizontalOrder Hur (W.read g β) =
      horizontalOrder Hur (W.read g α)} := by
    let v := Valued.v (R := LaurentSeries Hur)
    have hn : v.restrict (HorizontalField.toLaurentSeries Hur (W.read g α)) ≠ 0 :=
      fun he ↦ hg (v.restrict_eq_zero_iff.mp he)
    have h : IsOpen {β : Dhat | v.restrict (HorizontalField.toLaurentSeries Hur (W.read g β)) =
        v.restrict (HorizontalField.toLaurentSeries Hur (W.read g α))} :=
      (Valued.isOpen_sphere (LaurentSeries Hur) hn).preimage (W.read g).continuous
    simp only [Valuation.restrict_inj] at h
    exact h
  exact Filter.mem_of_superset ((hball.inter hsphere).mem_nhds ⟨hf, rfl⟩) fun β hβ ↦
    (hmem β).mpr ⟨hβ.1.trans_eq hβ.2.symm, hβ.2.symm ▸ hg⟩

end

/-- Paper: Complete IV.1.10.1.2, p. 405. Every valuation is evaluation at a unique
profinite point followed by order in z, expressed by comparison on every pair. -/
theorem test_points :
    ∃ e : Dhat ≃ₜ ↥(spa W.S.plus), ∀ α f g,
      (e α).val.valuation f ≤ (e α).val.valuation g ↔
        ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α := by
  let f (α : Dhat) : ↥(spa W.S.plus) := ⟨ofValuation (testOrderAt W α), testOrderAt_mem W α⟩
  have preimage_open {U : Set Dhat} (hU : IsClopen U) :
      U = f ⁻¹' (Subtype.val ⁻¹' basicOpen (clopenCharacteristic W hU) (clopenCharacteristic W hU)) := by
    ext α
    rw [Set.mem_preimage, Set.mem_preimage, mem_basicOpen_iff]
    have he : (f α).val.toValuativeRel.vle (clopenCharacteristic W hU) 0 ↔ α ∉ U := by
      rw [← valuation_le_iff]
      change (ofValuation (testOrderAt W α)).valuation _ ≤ _ ↔ _
      rw [testOrderAt_vle, read_characteristic, map_zero, zero_apply, map_zero]
      by_cases h : α ∈ U
      · simp only [Set.indicator_of_mem h, Pi.one_apply, map_one, not_le_of_gt zero_lt_one, h,
          not_true_eq_false]
      · simp only [Set.indicator_of_notMem h, map_zero, le_refl, h, not_false_eq_true]
    exact iff_of_eq (by rw [and_iff_right ((f α).val.toValuativeRel.vle_refl _), he, not_not])
  have hinj : Function.Injective f := by
    intro α β h
    by_contra hn
    obtain ⟨U, hU, hα, hβ⟩ := exists_isClopen_of_totally_separated hn
    rw [preimage_open hU, Set.mem_preimage, h, ← Set.mem_preimage, ← preimage_open hU] at hα
    exact hβ hα
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨α, hα⟩ := exists_characteristic_point W p
    refine ⟨α, Subtype.ext (ValuationSpectrum.ext' fun x y ↦ ?_)⟩
    rw [← valuation_le_iff, ← valuation_le_iff]
    change (ofValuation (testOrderAt W α)).valuation x ≤ _ ↔ _
    rw [testOrderAt_vle, valuation_eq_at_characteristic_point W p α hα x,
      valuation_eq_at_characteristic_point W p α hα y, valuation_constant_compare]
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he : Continuous e := (testOrderAt_continuous W).subtype_mk _
  have he' : Continuous e.symm := isTopologicalBasis_isClopen.continuous_iff.mpr fun U hU ↦ by
    have hh := preimage_open hU
    rw [hh, ← Set.preimage_comp, show f ∘ e.symm = id from e.apply_symm_apply |> funext, Set.preimage_id]
    exact (isOpen_basicOpen _ _).preimage continuous_subtypeVal
  exact ⟨⟨e, he, he'⟩, fun α x y ↦ (testOrderAt_vle W α x y).trans (horizontalOrder_compare _ _)⟩

/-- Paper: Complete IV.1.10.1.2, p. 405. Approximation by locally constant functions. -/
theorem dense_locally_constant : Dense {f : Functions | IsLocallyConstant f} := by
  refine LocallyConstant.denseRange_toContinuousMap.mono ?_
  rintro _ ⟨f, rfl⟩
  exact f.isLocallyConstant

/-- Paper: Complete IV.1.10.1.2, p. 405. Clopen local divisibility at a zero. -/
theorem divisible_at_zero (f : Functions) (α : Dhat) (h : f α = 0) (m : ℕ) :
    ∃ V : Set Dhat, IsClopen V ∧ α ∈ V ∧ ∀ β ∈ V,
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur,
        f β = (HorizontalField.ofPowerSeries Hur PowerSeries.X) ^ m * a :=
  exists_clopen_divisible f α h m

section

private theorem horizontal_lt_open (f g : Functions) :
    IsOpen {α | horizontalOrder Hur (f α) < horizontalOrder Hur (g α)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro α h
  let v := Valued.v (R := LaurentSeries Hur)
  have hn : v.restrict (HorizontalField.toLaurentSeries Hur (g α)) ≠ 0 :=
    fun e ↦ ((lt_of_le_of_lt zero_le (show horizontalOrder Hur (f α) <
      horizontalOrder Hur (g α) from h)).ne') (v.restrict_eq_zero_iff.mp e)
  have hs : IsOpen {β : Dhat | v.restrict (HorizontalField.toLaurentSeries Hur (g β)) =
      v.restrict (HorizontalField.toLaurentSeries Hur (g α))} :=
    (Valued.isOpen_sphere (LaurentSeries Hur) hn).preimage g.continuous
  have hf : IsOpen {β : Dhat | horizontalOrder Hur (f β) < horizontalOrder Hur (g α)} :=
    ((Valuation.isContinuous_def.mp (horizontalOrder_continuous Hur) (g α)).preimage f.continuous)
  refine Filter.mem_of_superset ((hf.inter hs).mem_nhds ⟨h, rfl⟩) fun β hβ ↦ ?_
  exact hβ.1.trans_eq (v.restrict_inj.mp hβ.2).symm

private theorem read_rational_mem (T : Finset W.S.carrier) (s : W.S.carrier)
    (hT : Ideal.span (T : Set W.S.carrier) = ⊤) (e : Dhat ≃ₜ ↥(spa W.S.plus))
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α)
    (α : Dhat) :
    e α ∈ spaBasicOpen W.S.plus T s ↔
      ∀ t ∈ T, horizontalOrder Hur (W.read t α) ≤ horizontalOrder Hur (W.read s α) := by
  have hle (f g : W.S.carrier) : (e α).val.toValuativeRel.vle f g ↔
      horizontalOrder Hur (W.read f α) ≤ horizontalOrder Hur (W.read g α) :=
    (valuation_le_iff _ _ _).symm.trans ((he _ _ _).trans (horizontalOrder_compare _ _).symm)
  rw [mem_spaBasicOpen, mem_rationalSubset_iff, and_iff_right (e α).property]
  refine ⟨fun h t ht ↦ (hle _ _).mp (h.1 t ht), fun h ↦ ⟨fun t ht ↦ (hle _ _).mpr (h t ht), ?_⟩⟩
  intro hz
  have hz' := (hle _ _).mp hz
  rw [map_zero, zero_apply, map_zero, nonpos_iff_eq_zero] at hz'
  let ev := (FunLike.evalRingHom Functions α).comp W.read.toRingHom
  have hk : Ideal.span (T : Set W.S.carrier) ≤ RingHom.ker ev := Ideal.span_le.mpr fun t ht ↦ by
    change t ∈ RingHom.ker ev
    rw [RingHom.mem_ker]
    have hh := h t ht
    rw [hz', nonpos_iff_eq_zero, Valuation.zero_iff] at hh
    exact hh
  have hone := hk (show (1 : W.S.carrier) ∈ Ideal.span (T : Set W.S.carrier) from
    hT.symm ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at hone
  exact one_ne_zero hone

end

/-- Paper: Complete IV.1.10.1.2, p. 405. The rational loci are clopen. -/
theorem rational_clopen (T : Finset W.S.carrier) (s : W.S.carrier)
    (h : Ideal.span (T : Set W.S.carrier) = ⊤) :
    IsClopen (spaBasicOpen W.S.plus T s : Set ↥(spa W.S.plus)) := by
  refine ⟨?_, (spaBasicOpen W.S.plus T s).isOpen⟩
  obtain ⟨e, he⟩ := test_points W
  apply e.isClosed_preimage.mp
  rw [show e ⁻¹' (spaBasicOpen W.S.plus T s : Set ↥(spa W.S.plus)) =
    ⋂ t : T, {α | horizontalOrder Hur (W.read t α) ≤ horizontalOrder Hur (W.read s α)} from
    Set.ext fun α ↦ by
      rw [Set.mem_iInter]
      exact (read_rational_mem W T s h e he α).trans
        ⟨fun hα t ↦ hα t.val t.property, fun hα t ht ↦ hα ⟨t, ht⟩⟩]
  apply isClosed_iInter
  intro t
  rw [← isOpen_compl_iff, show {α : Dhat | horizontalOrder Hur (W.read t α) ≤
    horizontalOrder Hur (W.read s α)}ᶜ = {α : Dhat | horizontalOrder Hur (W.read s α) <
      horizontalOrder Hur (W.read t α)} from Set.ext fun _ ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le]]
  exact horizontal_lt_open (W.read s) (W.read t)

section LocalFunctions

open Huber.PairOfDefinition _root_.TopologicalSpace

private theorem test_integral : IsRingOfIntegralElements W.S.plus :=
  ⟨W.S.isOpen_plus, Subring.isIntegrallyClosedIn_iff.mpr
    (fun {_} ↦ W.S.isIntegrallyClosed_plus _), W.S.le_powerBounded⟩

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  {P : PairOfDefinition A} {J : Subring A}

private def locMap (p : P.Presentation) : TopCommRingCat.of A ⟶ p.completionLocObj.obj := by
  letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  exact (⟨_, continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower⟩ :
    TopCommRingCat.of A ⟶ TopCommRingCat.of
      (UniformSpace.Completion (Localization.Away p.den))) ≫
    eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower).symm

private theorem loc_res {p q : P.Presentation} (h : p ≤ q) :
    (Presentation.restrictionHom h).hom.val.comp (locMap p).val = (locMap q).val := by
  suffices locMap p ≫ (Presentation.restrictionHom h).hom = locMap q from congrArg Subtype.val this
  obtain ⟨r, hr, ht⟩ := Presentation.le_def.mp h
  rw [Presentation.restrictionHom_eq h r hr ht, restrictionObjHom_eq_completionLocObjHom,
    completionLocObjHom_hom]
  simp only [locMap]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc]
  congr 1
  exact Subtype.ext (restrictionRingHom_comp_toCompletionLoc P _ _ _ _ _ _ _ _ r hr ht)

/-- If `b` is one on the rational locus, then its image in the completed localization
is a unit. Divide `1 - b` by a pseudouniformizer and test integrality at every point. -/
private theorem loc_unit (hJ : IsRingOfIntegralElements J) (hp : P.ringOfDefinition ≤ J)
    (p : P.Presentation) (b : A) (hb : ∀ v ∈ rationalSubset J p.num p.den,
      v.toValuativeRel.vle (1 - b) 0) : IsUnit ((locMap p).val b) := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isHuberRing_completion_locTopology P p.num p.den _ p.hasDenominatorPower
  let a := toCompletionLoc P p.num p.den _ p.hasDenominatorPower
  let L := completedPlusSubring P J p.num p.den _ p.hasDenominatorPower
  have hL := isRingOfIntegralElements_completedPlusSubring P J (fun j _ ↦ hp j.property)
    hJ.isPowerBounded_of_mem p.num p.den _ p.hasDenominatorPower
  obtain ⟨z, hz⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hu := hz.map (φ := a) (continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower)
  have hm : a (1 - b) * ↑hu.isUnit.unit⁻¹ ∈ L := by
    apply hL.mem_of_forall_vle_one
    intro v hv
    have h := hb _ (spaComapLoc_mem_rationalSubset P J p.num p.den _ p.hasDenominatorPower ⟨v, hv⟩)
    rw [spaComapLoc_val, comap_vle, map_zero, ← valuation_le_iff, map_zero,
      nonpos_iff_eq_zero] at h
    rw [← valuation_le_iff, map_mul, h, zero_mul]
    exact zero_le
  have hn := (hL.isPowerBounded_of_mem hm).isTopologicallyNilpotent_mul hu.isTopologicallyNilpotent
  rw [mul_assoc, show ↑hu.isUnit.unit⁻¹ * a z = 1 from hu.isUnit.unit.inv_mul, mul_one] at hn
  have hunit := hn.isUnit_one_sub
  rw [map_sub, map_one, sub_sub_cancel] at hunit
  exact hunit.map (eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower).symm).val

private theorem loc_lift (p : P.Presentation) (f : A →+* A) (hf : Continuous f)
    (h : IsUnit (f p.den)) (hpb : ∀ t ∈ p.num, IsPowerBounded (f t * ↑h.unit⁻¹)) :
    ∃ g : p.completionLocObj →+* A, Continuous g ∧ g.comp (locMap p).val = f := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have transport (X Y : TopCommRingCat.{0}) (e : X = Y) (a : TopCommRingCat.of A ⟶ X)
      (ha : ∃ g : X →+* A, Continuous g ∧ g.comp a.val = f) :
      ∃ g : Y →+* A, Continuous g ∧ g.comp (a ≫ eqToHom e).val = f := by subst Y; exact ha
  apply transport
  exact (existsUnique_continuous_ringHom_completion_locTopology P p.num p.den _
    p.hasDenominatorPower hf.continuousAt h hpb).exists

private theorem loc_ext (p : P.Presentation) (f g : p.completionLocObj →+* p.completionLocObj)
    (hf : Continuous f) (hg : Continuous g) (h : f.comp (locMap p).val = g.comp (locMap p).val) :
    f = g := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have transport (X Y : TopCommRingCat.{0}) (e : X = Y) (a : TopCommRingCat.of A ⟶ X)
      (ha : ∀ f g : X →+* p.completionLocObj, Continuous f → Continuous g →
        f.comp a.val = g.comp a.val → f = g) :
      ∀ f g : Y →+* p.completionLocObj, Continuous f → Continuous g →
        f.comp (a ≫ eqToHom e).val = g.comp (a ≫ eqToHom e).val → f = g := by subst Y; exact ha
  refine transport _ _ _ _ ?_ f g hf hg h
  exact completion_locTopology_ringHom_ext_of_continuous P p.num p.den _ p.hasDenominatorPower

private theorem clopen_retract {X : Type} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) (x : U) : ∃ r : C(X, U), ∀ y : U, r y = y := by
  classical
  let r (y : X) : U := if h : y ∈ U then ⟨y, h⟩ else x
  have h (y : U) : r y = y := dite_eq_left y.property
  have hc : ContinuousOn r U := continuousOn_iff_continuous_domRestrict.mpr
    ((funext h : U.domRestrict r = id).symm ▸ continuous_id)
  have hd : ContinuousOn r Uᶜ := continuousOn_const.congr fun _ hy ↦ dite_eq_right hy
  exact ⟨⟨r, continuousOn_univ.mp (Set.union_compl_self U ▸
    hc.union_of_isOpen hd hU.isOpen hU.isClosed.isOpen_compl)⟩, h⟩

private theorem factor_equiv {B C : Type} [CommRing B] [CommRing C]
    [TopologicalSpace B] [TopologicalSpace C] (a : A →+* B) (ha : Continuous a)
    (q : A →+* C) (d : C →+* A) (hd : Continuous d) (hs : ∀ x, q (d x) = x)
    (hk : ∀ x y, q x = q y → a x = a y)
    (he : ∀ f g : B →+* B, Continuous f → Continuous g → f.comp a = g.comp a → f = g)
    (u : B →+* C) (hu : Continuous u) (h : ∀ x, u (a x) = q x) :
    ∃ r : B ≃+* C, IsHomeomorph r ∧ ∀ x, r (a x) = q x := by
  let v := a.comp d
  have hv : Continuous v := ha.comp hd
  have hl : v.comp u = RingHom.id B := by
    apply he _ _ (hv.comp hu) continuous_id
    exact RingHom.ext fun x ↦ hk _ _ ((congrArg (fun c ↦ q (d c)) (h x)).trans (hs _))
  let r := RingEquiv.ofRingHom u v (RingHom.ext fun x ↦ (h (d x)).trans (hs x)) hl
  exact ⟨r, r.toEquiv.isHomeomorph_iff.mpr ⟨hu, hv⟩, h⟩

variable {P' : PairOfDefinition W.S.carrier}
local notation "Kz" => HorizontalField Hur

private def pull {X : Type} [TopologicalSpace X] (r : C(X, Dhat)) :
    W.S.carrier →+* C(X, Kz) :=
  (ContinuousMap.compRightAlgHom Kz Kz r).toRingHom.comp W.read.toRingHom

private theorem pull_cont {X : Type} [TopologicalSpace X] (r : C(X, Dhat)) :
    Continuous (pull W r) := (ContinuousMap.continuous_precomp r).comp W.topology.continuous

/-- Pullback along a map into the rational locus inverts the denominator, and the
pointwise inequalities put all numerator ratios in the plus ring. -/
private theorem pull_lift (p : P'.Presentation) (r : C(Dhat, Dhat))
    (e : Dhat ≃ₜ ↥(spa W.S.plus))
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α)
    (hr : ∀ x, e (r x) ∈ spaBasicOpen W.S.plus p.num p.den) :
    ∃ g : p.completionLocObj →+* W.S.carrier, Continuous g ∧
      ∀ x, g ((locMap p).val x) = W.read.symm (pull W r x) := by
  let f := W.read.symm.toRingHom.comp (pull W r)
  have hf (t x) : W.read (f t) x = W.read t (r x) :=
    congrArg (fun y : Functions ↦ y x) (W.read.apply_symm_apply _)
  have hh (x) := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp (hr x))
  have hn (x) : W.read (f p.den) x ≠ 0 := by
    rw [hf]
    intro hz
    apply (hh x).2.2
    rw [← valuation_le_iff, he]
    exact ⟨0, zero_mem _, hz.trans (zero_mul _).symm⟩
  let : ContinuousInv₀ Kz := inferInstanceAs (ContinuousInv₀ (LaurentSeries Hur))
  have hu : IsUnit (f p.den) := by
    apply (isUnit_map_iff W.read (f p.den)).mp
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, (W.read (f p.den)).continuous.inv₀ hn⟩, ?_⟩
    exact ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hn x)
  have hpb (t) (ht : t ∈ p.num) : IsPowerBounded (f t * ↑hu.unit⁻¹) := by
    apply (test_integral W).isPowerBounded_of_mem
    rw [W.plus]
    intro x
    obtain ⟨a, ha, heq⟩ := (he _ t p.den).mp ((valuation_le_iff _ _ _).mpr ((hh x).2.1 t ht))
    rw [map_mul, mul_apply, hf, heq, ← hf, mul_assoc,
      ← mul_apply, ← map_mul, show f p.den * ↑hu.unit⁻¹ = 1 from hu.unit.mul_inv,
      map_one, one_apply, mul_one]
    exact ha
  obtain ⟨g, hg, heq⟩ := loc_lift p f
    ((W.read.toEquiv.isHomeomorph_iff.mp W.topology).2.comp (pull_cont W r)) hu hpb
  exact ⟨g, hg, fun x ↦ DFunLike.congr_fun heq x⟩

private theorem loc_kernel (hp : P'.ringOfDefinition ≤ W.S.plus)
    (p : P'.Presentation) (e : Dhat ≃ₜ ↥(spa W.S.plus))
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α)
    {U : Set Dhat} (hU : IsClopen U)
    (h : ∀ α, α ∈ U ↔ e α ∈ spaBasicOpen W.S.plus p.num p.den)
    (x y : W.S.carrier) (hxy : ∀ α ∈ U, W.read x α = W.read y α) :
    (locMap p).val x = (locMap p).val y := by
  let b := clopenCharacteristic W hU
  have hb : IsUnit ((locMap p).val b) := by
    apply loc_unit (test_integral W) hp
    intro v hv
    obtain ⟨α, hα⟩ := e.surjective ⟨v, rationalSubset_subset_spa _ _ _ hv⟩
    have hm := (h α).mpr (by rw [hα]; exact mem_spaBasicOpen.mpr hv)
    rw [← show (e α).val = v from congrArg Subtype.val hα, ← valuation_le_iff, he]
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_sub, sub_apply, map_one, one_apply,
      read_characteristic, Set.indicator_of_mem hm, Pi.one_apply, sub_self, zero_mul]
  apply hb.mul_right_cancel
  rw [← map_mul, ← map_mul]
  apply congrArg (locMap p).val
  apply W.read.injective
  ext α
  rw [map_mul, map_mul, mul_apply, mul_apply, read_characteristic]
  by_cases hm : α ∈ U
  · rw [hxy α hm]
  · rw [Set.indicator_of_notMem hm, mul_zero, mul_zero]

/-- A retraction of the profinite space onto a nonempty clopen gives a multiplicative
extension operator. Its composite with localization is independent of the extension. -/
private theorem loc_chart (hp : P'.ringOfDefinition ≤ W.S.plus)
    (p : P'.Presentation) (e : Dhat ≃ₜ ↥(spa W.S.plus))
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α)
    {U : Set Dhat} (hU : IsClopen U)
    (h : ∀ α, α ∈ U ↔ e α ∈ spaBasicOpen W.S.plus p.num p.den) :
    ∃ r : p.completionLocObj ≃+* C(↥U, Kz), IsHomeomorph r ∧
      ∀ x (α : U), r ((locMap p).val x) α = W.read x α := by
  let i : C(↥U, Dhat) := ⟨_, continuous_subtypeVal⟩
  have hk := loc_kernel W hp p e he hU h
  cases isEmpty_or_nonempty ↥U with
  | inl ht =>
    have : Subsingleton p.completionLocObj :=
      subsingleton_of_zero_eq_one ((map_zero (locMap p).val).symm.trans
        ((hk 0 1 fun α ha ↦ (ht.false ⟨α, ha⟩).elim).trans (map_one _)))
    let r : p.completionLocObj ≃+* C(↥U, Kz) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }
    exact ⟨r, r.toEquiv.isHomeomorph_iff.mpr ⟨continuous_const,
      continuous_const⟩, fun _ α ↦ (ht.false α).elim⟩
  | inr ht =>
    obtain ⟨d, hd⟩ := clopen_retract hU ht.some
    let ext := W.read.symm.toRingHom.comp (ContinuousMap.compRightAlgHom Kz Kz d).toRingHom
    have hc : Continuous ext := (W.read.toEquiv.isHomeomorph_iff.mp W.topology).2.comp
      (ContinuousMap.continuous_precomp d)
    obtain ⟨g, hg, hgx⟩ := pull_lift W p (i.comp d) e he fun x ↦ (h _).mp (d x).property
    have hs (x) : pull W i (ext x) = x := by
      have hext : W.read (ext x) = x.comp d := W.read.apply_symm_apply _
      exact ContinuousMap.ext fun α ↦ (DFunLike.congr_fun hext α.val).trans (congrArg x (hd α))
    obtain ⟨r, hr, hx⟩ := factor_equiv (locMap p).val (locMap p).property (pull W i) ext hc hs
      (fun x y hxy ↦ hk x y fun α ha ↦ DFunLike.congr_fun hxy ⟨α, ha⟩) (loc_ext p)
      ((pull W i).comp g) ((pull_cont W i).comp hg)
      (fun x ↦ (congrArg (pull W i) (hgx x)).trans (hs (pull W i x)))
    exact ⟨r, hr, fun x α ↦ DFunLike.congr_fun (hx x) α⟩

/-- Coordinates on all admissible presentations, with the same restriction formula. -/
private structure Coordinates (Q : PairOfDefinition W.S.carrier) (e : Dhat ≃ₜ ↥(spa W.S.plus)) where
  read (p : Q.Presentation) (ho : IsOpen (Ideal.span (p.num : Set W.S.carrier) : Set W.S.carrier)) :
    p.completionLocObj ≃+* C(↥(e ⁻¹' (spaBasicOpen W.S.plus p.num p.den : Set ↥(spa W.S.plus))), Kz)
  homeo : ∀ p ho, IsHomeomorph (read p ho)
  apply : ∀ p ho x α, read p ho ((locMap p).val x) α = W.read x α.val
  onto : ∀ p : Q.Presentation, IsOpen (Ideal.span (p.num : Set W.S.carrier) : Set W.S.carrier) →
    Function.Surjective (locMap p).val

private theorem coordinates_exist (hp : P'.ringOfDefinition ≤ W.S.plus) (e : Dhat ≃ₜ ↥(spa W.S.plus))
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α) :
    Nonempty (Coordinates W P' e) := by
  have hc (p : P'.Presentation) (ho : IsOpen (Ideal.span (p.num : Set W.S.carrier) : Set W.S.carrier)) :=
    (rational_clopen W p.num p.den (IsTateRing.eq_top_of_isOpen ho)).preimage e.continuous
  choose r hr hx using fun p ho ↦ loc_chart W hp p e he (hc p ho) (fun _ ↦ Iff.rfl)
  refine ⟨⟨r, hr, hx, fun p ho y ↦ ?_⟩⟩
  let U := e ⁻¹' (spaBasicOpen W.S.plus p.num p.den : Set ↥(spa W.S.plus))
  cases isEmpty_or_nonempty ↥U with
  | inl ht => exact ⟨0, (r p ho).injective (ContinuousMap.ext fun α ↦ (ht.false α).elim)⟩
  | inr ht =>
    obtain ⟨d, hd⟩ := clopen_retract (hc p ho) ht.some
    refine ⟨W.read.symm ((r p ho y).comp d), (r p ho).injective (ContinuousMap.ext fun α ↦ ?_)⟩
    rw [hx, W.read.apply_symm_apply, ContinuousMap.comp_apply, hd]

namespace Coordinates

variable {W}
variable {e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) ≃ₜ ↥(spa W.S.plus)}
variable {V Z : Opens ↥(spa W.S.plus)} {E : CompleteSeparatedTopCommRingCat.{0}}
local notation "Idx" => PresentationIndex (P := P') W.S.plus
local notation "Lim" => presentationLimit (P := P') W.S.plus

private def region (i : Idx V) := e ⁻¹' (spaBasicOpen W.S.plus i.pres.num i.pres.den : Set ↥(spa W.S.plus))

private theorem refine_read (D : Coordinates W P' e) {i j : Idx V} (h : i ≤ j) (x : i.pres.completionLocObj)
    (α : Dhat) (hi : α ∈ region (e := e) i) (hj : α ∈ region (e := e) j) :
    D.read j.pres j.isOpen_span ((Presentation.restrictionHom h) x) ⟨α, hj⟩ =
      D.read i.pres i.isOpen_span x ⟨α, hi⟩ := by
  obtain ⟨f, rfl⟩ := D.onto i.pres i.isOpen_span x
  have h' : (Presentation.restrictionHom h) ((locMap i.pres).val f) = (locMap j.pres).val f :=
    DFunLike.congr_fun (loc_res (show i.pres ≤ j.pres from h)) f
  rw [h', D.apply, D.apply]

private def value (D : Coordinates W P' e) (i : Idx V) (x : Lim V) (α : Dhat) (h : α ∈ region (e := e) i) : Kz :=
  D.read i.pres i.isOpen_span (presentationLimitπToPresentation W.S.plus V i x) ⟨α, h⟩

private theorem agree (D : Coordinates W P' e) (i j : Idx V) (x : Lim V) (α : Dhat)
    (hi : α ∈ region (e := e) i) (hj : α ∈ region (e := e) j) :
    D.value i x α hi = D.value j x α hj := by
  let k := i.commonRefinement j
  have hk : α ∈ region (e := e) k := by
    apply mem_spaBasicOpen.mpr
    rw [PresentationIndex.commonRefinement_pres, rationalSubset_commonRefinement]
    exact ⟨mem_spaBasicOpen.mp hi, mem_spaBasicOpen.mp hj⟩
  have aux (l : Idx V) (hl : α ∈ region (e := e) l) (h : l ≤ k) :
      D.value l x α hl = D.value k x α hk := by
    have heq := ConcreteCategory.congr_hom (presentationLimitπ_comp_restriction h) x
    exact (D.refine_read h _ α hl hk).symm.trans
      (congrArg (fun z ↦ D.read k.pres k.isOpen_span z ⟨α, hk⟩) heq)
  exact (aux i hi (i.le_commonRefinement_left j)).trans
    (aux j hj (i.le_commonRefinement_right j)).symm

private theorem restrict_value (D : Coordinates W P' e) (h : Z ≤ V) (i : Idx Z) (x : Lim V) (α : Dhat)
    (hi : α ∈ region (e := e) i) :
    D.value i (presentationLimitMap h x) α hi =
      D.value (V := V) ⟨i.pres, i.isOpen_span, i.le_open.trans h⟩ x α hi := by
  let j : Idx V := ⟨i.pres, i.isOpen_span, i.le_open.trans h⟩
  have heq : (presentationIndexRestrict h).obj i = j :=
    PresentationIndex.ext (presentationIndexRestrict_obj_pres h i)
  have hh : presentationLimitMap h ≫ presentationLimitπToPresentation W.S.plus Z i =
      presentationLimitπToPresentation W.S.plus V j := by
    rw [presentationLimitMap_comp_πToPresentation]
    simpa only [eqToHom_refl, Category.comp_id] using
      (presentationLimitπToPresentation_comp_eqToHom_congr heq
        (congrArg Presentation.completionLocObj (presentationIndexRestrict_obj_pres h i)) rfl)
  exact congrArg (fun z ↦ D.read i.pres i.isOpen_span z ⟨α, hi⟩) (ConcreteCategory.congr_hom hh x)

private theorem value_ext (D : Coordinates W P' e) {f g : E ⟶ Lim V}
    (h : ∀ i x α hi, D.value i (f x) α hi = D.value i (g x) α hi) : f = g := by
  refine presentationLimit_hom_ext_toPresentation fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact (D.read i.pres i.isOpen_span).injective (ContinuousMap.ext fun α ↦ h i x α.val α.property)

/-- A pointwise compatible family of continuous homomorphisms on the rational loci
determines a morphism to the presentation limit. -/
private theorem assemble (D : Coordinates W P' e) (t : ∀ i : Idx V, E →+* C(↥(region (e := e) i), Kz))
    (ht : ∀ i, Continuous (t i))
    (hc : ∀ (i j : Idx V) x α hi hj, t i x ⟨α, hi⟩ = t j x ⟨α, hj⟩) :
    ∃ f : E ⟶ Lim V, ∀ i x α hi, D.value i (f x) α hi = t i x ⟨α, hi⟩ := by
  let a (i : Idx V) : E ⟶ i.pres.completionLocObj :=
    ObjectProperty.homMk (⟨(D.read i.pres i.isOpen_span).symm.toRingHom.comp (t i),
      ((D.read i.pres i.isOpen_span).toEquiv.isHomeomorph_iff.mp
        (D.homeo _ _)).2.comp (ht i)⟩ : E.obj ⟶ i.pres.completionLocObj.obj)
  have ha (i : Idx V) (x : E) : D.read i.pres i.isOpen_span (a i x) = t i x :=
    (D.read i.pres i.isOpen_span).apply_symm_apply _
  have hn {i j : Idx V} (h : i ⟶ j) : a i ≫ Presentation.restrictionHom h.le = a j := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ (D.read j.pres j.isOpen_span).injective
      (ContinuousMap.ext fun α ↦ ?_)
    have hi : α.val ∈ region (e := e) i := mem_spaBasicOpen.mpr
      (rationalSubset_subset_rationalSubset_of_le W.S.plus (show i.pres ≤ j.pres from h.le)
        (mem_spaBasicOpen.mp α.property))
    exact (D.refine_read h.le (a i x) α.val hi α.property).trans (by rw [ha, ha]; exact hc _ _ _ _ _ _)
  refine ⟨eqToHom (presentationIndexCone_pt W.S.plus V E a hn).symm ≫
    presentationLimitLift W.S.plus V (presentationIndexCone W.S.plus V E a hn), fun i x α hi ↦ ?_⟩
  have heq := presentationIndexCone_lift_comp_πToPresentation W.S.plus V E a hn i
  exact (congrArg (fun y ↦ D.read i.pres i.isOpen_span y ⟨α, hi⟩)
    (ConcreteCategory.congr_hom heq x)).trans (DFunLike.congr_fun (ha i x) _)

private theorem full_chart (D : Coordinates W P' e) (i : Idx V)
    (h : V ≤ spaBasicOpen W.S.plus i.pres.num i.pres.den) :
    ∃ r : Lim V ≃+* C(↥(region (e := e) i), Kz),
      IsHomeomorph r ∧ ∀ x α, r x α = D.value i x α.val α.property := by
  let B := i.pres.completionLocObj
  let a := D.read i.pres i.isOpen_span
  let π := presentationLimitπToPresentation W.S.plus V i
  let inc (j : Idx V) : C(↥(region (e := e) j), ↥(region (e := e) i)) :=
    ⟨fun α ↦ ⟨α.val, h (j.le_open α.property)⟩, continuous_subtypeVal.subtype_mk _⟩
  let t (j : Idx V) := (ContinuousMap.compRightAlgHom Kz Kz (inc j)).toRingHom.comp a.toRingHom
  obtain ⟨g, hg⟩ := D.assemble (E := B) t
    (fun j ↦ (ContinuousMap.continuous_precomp (inc j)).comp (D.homeo _ _).continuous)
    (fun _ _ _ _ _ _ ↦ rfl)
  have hl : π ≫ g = 𝟙 _ := by
    refine D.value_ext fun j x α hj ↦ ?_
    exact (hg j (π x) α hj).trans (D.agree i j x α (h (j.le_open hj)) hj)
  have hr : g ≫ π = 𝟙 _ :=
    ConcreteCategory.hom_ext _ _ fun x ↦ a.injective
      (ContinuousMap.ext fun α ↦ hg i x α.val α.property)
  let b := RingEquiv.ofRingHom π.hom.val g.hom.val (congrArg (fun z ↦ z.hom.val) hr)
    (congrArg (fun z ↦ z.hom.val) hl)
  have hb : IsHomeomorph b := b.toEquiv.isHomeomorph_iff.mpr ⟨π.hom.property, g.hom.property⟩
  exact ⟨b.trans a, (D.homeo _ _).comp hb, fun _ _ ↦ rfl⟩

private theorem global_chart (D : Coordinates W P' e)
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α) :
    ∃ j : W.S.carrier ≃+* Lim ⊤, ∀ i f α hi, D.value i (j f) α hi = W.read f α := by
  let T : Finset W.S.carrier := {1}
  have ht : Ideal.span (T : Set W.S.carrier) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_singleton_self 1)) isUnit_one
  have ho := (IsTateRing.isOpen_iff_eq_top _).mpr ht
  let i : Idx ⊤ := ⟨⟨T, 1, hasDenominatorPower_of_isOpen_span P' _ 1 _ ho⟩, ho, le_top⟩
  have hi (α : Dhat) : α ∈ region (e := e) i := by
    apply (read_rational_mem W T 1 ht e he α).mpr
    intro t h
    rw [Finset.mem_singleton.mp h]
  have h : (⊤ : Opens ↥(spa W.S.plus)) ≤ spaBasicOpen W.S.plus i.pres.num i.pres.den := by
    intro v _
    obtain ⟨α, rfl⟩ := e.surjective v
    exact hi α
  obtain ⟨r, _, hr⟩ := D.full_chart i h
  let u : C(↥(region (e := e) i), Dhat) := ⟨_, continuous_subtypeVal⟩
  let d : C(Dhat, ↥(region (e := e) i)) := ⟨fun α ↦ ⟨α, hi α⟩, continuous_id.subtype_mk _⟩
  have hb : Function.Bijective (pull W u) := by
    refine ⟨fun x y heq ↦ W.read.injective (ContinuousMap.ext fun α ↦
      DFunLike.congr_fun heq (d α)), fun x ↦ ⟨W.read.symm (x.comp d), ?_⟩⟩
    exact ContinuousMap.ext fun α ↦ DFunLike.congr_fun (W.read.apply_symm_apply (x.comp d)) α.val
  let b := RingEquiv.ofBijective (pull W u) hb
  refine ⟨b.trans r.symm, fun k f α hk ↦ ?_⟩
  rw [D.agree k i _ α hk (hi α), ← hr _ ⟨α, hi α⟩, RingEquiv.trans_apply, r.apply_symm_apply]
  rfl

end Coordinates
end LocalFunctions

/-- Paper: Complete IV.1.10.1.2, p. 405. Rational section rings are the continuous
function rings on these clopens, compatibly with restriction from W. -/
theorem rational_sections (P : PairOfDefinition W.S.carrier)
    (hp : P.ringOfDefinition ≤ W.S.plus)
    (e : Dhat ≃ₜ ↥(spa W.S.plus))
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α) :
    ∃ j : W.S.carrier ≃+* presentationLimit (P := P) W.S.plus ⊤,
      ∀ (T : Finset W.S.carrier) (s : W.S.carrier), Ideal.span (T : Set W.S.carrier) = ⊤ →
        let U := spaBasicOpen W.S.plus T s
        ∃ r : presentationLimit (P := P) W.S.plus U ≃+*
            C(↥(e ⁻¹' (U : Set ↥(spa W.S.plus))), HorizontalField Hur),
          IsHomeomorph r ∧ ∀ f α, r ((presentationLimitMap (P := P)
            (show U ≤ ⊤ from le_top)) (j f)) α = W.read f α.val := by
  obtain ⟨D⟩ := coordinates_exist W hp e he
  obtain ⟨j, hj⟩ := D.global_chart he
  refine ⟨j, fun T s h ↦ ?_⟩
  let U := spaBasicOpen W.S.plus T s
  have ho := (IsTateRing.isOpen_iff_eq_top _).mpr h
  let i : PresentationIndex (P := P) W.S.plus U :=
    ⟨⟨T, s, P.hasDenominatorPower_of_isOpen_span _ s _ ho⟩, ho, le_rfl⟩
  obtain ⟨r, hr, hx⟩ := D.full_chart i le_rfl
  exact ⟨r, hr, fun f α ↦ (hx _ α).trans ((D.restrict_value le_top i (j f) α.val α.property).trans
    (hj _ f _ _))⟩

section FunctionGluing

open Huber.PairOfDefinition _root_.TopologicalSpace Opposite Filter Topology

namespace Coordinates

variable {W} {P' : PairOfDefinition W.S.carrier}
variable {e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) ≃ₜ ↥(spa W.S.plus)}
variable {V Z : Opens ↥(spa W.S.plus)} {E : CompleteSeparatedTopCommRingCat.{0}}
local notation "Idx" => PresentationIndex (P := P') W.S.plus
local notation "Lim" => presentationLimit (P := P') W.S.plus
local notation "Kz" => HorizontalField Hur

private theorem index_cover
    (he : ∀ α f g, (e α).val.valuation f ≤ (e α).val.valuation g ↔
      ∃ a ∈ HorizontalField.powerSeriesSubring Hur, W.read f α = a * W.read g α)
    (V : Opens ↥(spa W.S.plus)) (α : Dhat) (hα : e α ∈ V) :
    ∃ i : Idx V, α ∈ region (e := e) i := by
  obtain ⟨U, hU, hu, hUV⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    ((V.isOpen.preimage e.continuous).mem_nhds hα)
  let b := clopenCharacteristic W hU
  let T : Finset W.S.carrier := {1}
  have ht : Ideal.span (T : Set W.S.carrier) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_singleton_self 1)) isUnit_one
  have ho := (IsTateRing.isOpen_iff_eq_top _).mpr ht
  have hm (β : Dhat) : e β ∈ spaBasicOpen W.S.plus T b ↔ β ∈ U := by
    rw [read_rational_mem W T b ht e he]
    constructor
    · intro h
      by_contra hn
      have h1 := h 1 (Finset.mem_singleton_self _)
      rw [map_one, one_apply, map_one, read_characteristic, Set.indicator_of_notMem hn,
        map_zero] at h1
      exact not_le_of_gt zero_lt_one h1
    · intro hy t h
      rw [Finset.mem_singleton.mp h, map_one, one_apply, read_characteristic,
        Set.indicator_of_mem hy, Pi.one_apply]
  have hl : spaBasicOpen W.S.plus T b ≤ V := by
    intro v hv
    obtain ⟨β, rfl⟩ := e.surjective v
    exact hUV ((hm β).mp hv)
  exact ⟨⟨⟨T, b, hasDenominatorPower_of_isOpen_span P' _ b _ ho⟩, ho, hl⟩, (hm α).mpr hu⟩

private theorem local_continuity (D : Coordinates W P' e)
    (i : Idx V) (j : Idx Z) (s : E ⟶ Lim Z)
    (f : ↥(region (e := e) i) → E →+* Kz)
    (hf : ∀ x (β : region (e := e) i) (h : β.val ∈ region (e := e) j),
      f β x = D.value j (s x) β.val h)
    (p : E × ↥(region (e := e) i)) (hp : p.2.val ∈ region (e := e) j) :
    ContinuousAt (fun q : E × ↥(region (e := e) i) ↦ f q.2 q.1) p := by
  have hj : IsClopen (region (e := e) j) :=
    (rational_clopen W _ _ (IsTateRing.eq_top_of_isOpen j.isOpen_span)).preimage e.continuous
  have : CompactSpace ↥(e ⁻¹' (spaBasicOpen W.S.plus j.pres.num j.pres.den : Set ↥(spa W.S.plus))) :=
    isCompact_iff_compactSpace.mp hj.isClosed.isCompact
  obtain ⟨d, hd⟩ := clopen_retract hj ⟨_, hp⟩
  let a := s ≫ presentationLimitπToPresentation W.S.plus Z j
  have hc : Continuous (fun q : E × ↥(region (e := e) i) ↦
      D.read j.pres j.isOpen_span (a q.1) (d q.2.val)) :=
    ((D.homeo _ _).continuous.comp (a.hom.property.comp continuous_fst)).eval
      (d.continuous.comp (continuous_subtypeVal.comp continuous_snd))
  apply hc.continuousAt.congr_of_eventuallyEq
  have hn : ∀ᶠ q : E × ↥(region (e := e) i) in 𝓝 p, q.2.val ∈ region (e := e) j :=
    (hj.isOpen.preimage (continuous_subtypeVal.comp continuous_snd)).mem_nhds hp
  filter_upwards [hn] with q hq
  rw [hf q.1 q.2 hq, hd ⟨q.2.val, hq⟩]
  rfl

private theorem bundle_values {X : Type} [TopologicalSpace X] (f : X → E →+* Kz)
    (hf : Continuous fun p : E × X ↦ f p.2 p.1) :
    ∃ t : E →+* C(X, Kz), Continuous t ∧ ∀ x α, t x α = f α x := by
  let t : E →+* C(X, Kz) :=
    { toFun := fun x ↦ ⟨fun α ↦ f α x, hf.comp (continuous_const.prodMk continuous_id)⟩
      map_zero' := ContinuousMap.ext fun α ↦ map_zero (f α)
      map_one' := ContinuousMap.ext fun α ↦ map_one (f α)
      map_add' := fun x y ↦ ContinuousMap.ext fun α ↦ map_add (f α) x y
      map_mul' := fun x y ↦ ContinuousMap.ext fun α ↦ map_mul (f α) x y }
  exact ⟨t, ContinuousMap.continuous_of_continuous_uncurry _ hf, fun _ _ ↦ rfl⟩

variable {ι : Type} {U : ι → Opens ↥(spa W.S.plus)}

private theorem overlap (D : Coordinates W P' e)
    (hb : ∀ (V : Opens ↥(spa W.S.plus)) α, e α ∈ V → ∃ i : Idx V, α ∈ region (e := e) i)
    (s : ∀ k, E ⟶ Lim (U k))
    (hs : ∀ k l Z (h : Z ≤ U k) (h' : Z ≤ U l),
      s k ≫ presentationLimitMap h = s l ≫ presentationLimitMap h')
    (k l : ι) (i : Idx (U k)) (j : Idx (U l)) (x : E) (α : Dhat)
    (hi : α ∈ region (e := e) i) (hj : α ∈ region (e := e) j) :
    D.value i (s k x) α hi = D.value j (s l x) α hj := by
  obtain ⟨m, hm⟩ := hb (U k ⊓ U l) α ⟨i.le_open hi, j.le_open hj⟩
  have h : presentationLimitMap inf_le_left (s k x) = presentationLimitMap inf_le_right (s l x) :=
    ConcreteCategory.congr_hom (hs k l (U k ⊓ U l) inf_le_left inf_le_right) x
  have h' := congrArg (fun z ↦ D.value m z α hm) h
  rw [D.restrict_value, D.restrict_value] at h'
  exact (D.agree i _ _ α hi hm).trans (h'.trans (D.agree _ j _ α hm hj))

/-- Choose a chart through each point. Agreement on intersections makes the values
independent of the chart, and local joint continuity gives continuity into each
compact-open function space. -/
private theorem glue_values (D : Coordinates W P' e)
    (hb : ∀ (V : Opens ↥(spa W.S.plus)) α, e α ∈ V → ∃ i : Idx V, α ∈ region (e := e) i)
    (hc : ∀ α, e α ∈ V → ∃ k, e α ∈ U k)
    (s : ∀ k, E ⟶ Lim (U k))
    (hs : ∀ k l Z (h : Z ≤ U k) (h' : Z ≤ U l),
      s k ≫ presentationLimitMap h = s l ≫ presentationLimitMap h') :
    ∃ z : E ⟶ Lim V, ∀ (i : Idx V) k (j : Idx (U k)) x α hi hj,
      D.value i (z x) α hi = D.value j (s k x) α hj := by
  have pick (α : Dhat) (h : e α ∈ V) : ∃ k, ∃ j : Idx (U k), α ∈ region (e := e) j := by
    obtain ⟨k, hk⟩ := hc α h
    exact ⟨k, hb _ α hk⟩
  choose k j hj using pick
  let f (α : Dhat) (h : e α ∈ V) : E →+* Kz :=
    (FunLike.evalRingHom _ ⟨α, hj α h⟩).comp
      ((D.read (j α h).pres (j α h).isOpen_span).toRingHom.comp
        (s (k α h) ≫ presentationLimitπToPresentation W.S.plus _ (j α h)).hom.val)
  have hf (α) (h : e α ∈ V) (l) (m : Idx (U l)) (x : E) (hm : α ∈ region (e := e) m) :
      f α h x = D.value m (s l x) α hm :=
    D.overlap hb s hs _ _ (j α h) m x α (hj α h) hm
  let g (i : Idx V) (α : region (e := e) i) := f α.val (i.le_open α.property)
  have hg (i : Idx V) : Continuous fun p : E × ↥(region (e := e) i) ↦ g i p.2 p.1 := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have h := i.le_open p.2.property
    exact D.local_continuity i (j _ h) (s (k _ h)) (g i)
      (fun x β ↦ hf β.val _ _ _ x) p (hj _ h)
  choose t ht heq using fun i ↦ bundle_values (g i) (hg i)
  obtain ⟨z, hz⟩ := D.assemble t ht (fun i l x α hi hl ↦
    (heq i x ⟨α, hi⟩).trans (heq l x ⟨α, hl⟩).symm)
  exact ⟨z, fun i l m x α hi hm ↦ (hz i x α hi).trans
    ((heq i x _).trans (hf α _ l m x hm))⟩

private theorem glue (D : Coordinates W P' e)
    (hb : ∀ (V : Opens ↥(spa W.S.plus)) α, e α ∈ V → ∃ i : Idx V, α ∈ region (e := e) i)
    (hU : ∀ k, U k ≤ V) (hc : ∀ α, e α ∈ V → ∃ k, e α ∈ U k)
    (s : ∀ k, E ⟶ Lim (U k))
    (hs : ∀ k l Z (h : Z ≤ U k) (h' : Z ≤ U l),
      s k ≫ presentationLimitMap h = s l ≫ presentationLimitMap h') :
    ∃! z : E ⟶ Lim V, ∀ k, z ≫ presentationLimitMap (hU k) = s k := by
  obtain ⟨z, hz⟩ := D.glue_values hb hc s hs
  refine ⟨z, fun k ↦ D.value_ext fun j x α hj ↦ ?_, fun y hy ↦ D.value_ext fun i x α hi ↦ ?_⟩
  · exact (D.restrict_value (hU k) j (z x) α hj).trans (hz _ k j x α hj hj)
  · obtain ⟨k, hk⟩ := hc α (i.le_open hi)
    obtain ⟨j, hj⟩ := hb _ α hk
    have heq : presentationLimitMap (hU k) (y x) = s k x := ConcreteCategory.congr_hom (hy k) x
    rw [hz i k j x α hi hj, ← heq, D.restrict_value]
    exact D.agree _ _ _ _ _ _

private theorem sheaf (D : Coordinates W P' e)
    (hb : ∀ (V : Opens ↥(spa W.S.plus)) α, e α ∈ V → ∃ i : Idx V, α ∈ region (e := e) i) :
    Presheaf.IsSheaf (_root_.Opens.grothendieckTopology ↥(spa W.S.plus))
      (presentationLimitPresheaf P' W.S.plus) := by
  intro E V S hS
  obtain ⟨ι, U, π, rfl⟩ := S.exists_eq_ofArrows
  have hc (α : Dhat) (h : e α ∈ V) : ∃ k, e α ∈ U k := by
    obtain ⟨_, _, ⟨_, b, _, ⟨i⟩, _⟩, hv⟩ := hS (e α) h
    exact ⟨i, b.le hv⟩
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff]
  intro s hs
  let L := presentationLimitPresheaf P' W.S.plus
  change ∀ i, E ⟶ L.obj (op (U i)) at s
  let a (X : Opens ↥(spa W.S.plus)) := eqToHom (presentationLimitPresheaf_obj P' W.S.plus (op X))
  have natural {X Y : Opens ↥(spa W.S.plus)} (f : X ⟶ Y) (t : E ⟶ L.obj (op Y)) :
      (t ≫ a Y) ≫ presentationLimitMap f.le = (t ≫ L.map f.op) ≫ a X := by
    simp only [L, a, presentationLimitPresheaf_map, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  let t := fun i ↦ s i ≫ a (U i)
  have ht (i j) (Z) (h : Z ≤ U i) (k : Z ≤ U j) :
      t i ≫ presentationLimitMap h = t j ≫ presentationLimitMap k := by
    have h' : s i ≫ L.map (homOfLE h).op = s j ≫ L.map (homOfLE k).op :=
      hs i j Z (homOfLE h) (homOfLE k) (Subsingleton.elim _ _)
    exact (natural (homOfLE h) _).trans ((congrArg (· ≫ a Z) h').trans (natural (homOfLE k) _).symm)
  obtain ⟨z, hz, hu⟩ := D.glue hb (fun i ↦ (π i).le) hc t ht
  let b := eqToHom (presentationLimitPresheaf_obj P' W.S.plus (op V)).symm
  have hz' : (z ≫ b) ≫ a V = z := by simp only [b, a, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  refine ⟨z ≫ b, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · change (z ≫ b) ≫ L.map (π i).op = s i
    apply (cancel_mono (a (U i))).mp
    rw [← natural, hz']
    exact hz i
  · apply (cancel_mono (a V)).mp
    rw [hz']
    exact hu _ fun i ↦ (natural (π i) y).trans (congrArg (· ≫ a (U i)) (hy i))

end Coordinates
end FunctionGluing

/-- Paper: Complete IV.1.10.1.2, p. 405. W is sheafy for the specified plus ring. -/
theorem test_sheafy : IsSheafyWithIntegralElements W.S.plus := by
  refine ⟨test_integral W, fun P hp ↦ ?_⟩
  obtain ⟨e, he⟩ := test_points W
  obtain ⟨D⟩ := coordinates_exist W hp e he
  exact D.sheaf (Coordinates.index_cover he)

/-- Paper: Complete IV.1.10.1.2, p. 405. Pullback under (α,z) ↦ (dα,dz). -/
structure Scaling (W : Test F H) where
  pull : Fˣ → (W.S ⟶ W.S)
  formula : ∀ d f α, W.read ((pull d).toRingHom f) α =
    zScaleEquiv (Units.map (algebraMap F Hur).toMonoidHom d) (W.read f (translate d α))

/-- Paper: Complete IV.1.10.1.2, p. 405. Scaling preserves the Huber pair. -/
theorem scaling_exists : Nonempty (Scaling W) := by
  let scale (d : Fˣ) := zScaleEquiv (Units.map (algebraMap F Hur).toMonoidHom d)
  let k (d : Fˣ) : C(HorizontalField Hur, HorizontalField Hur) :=
    ⟨scale d, zScaleEquiv_continuous _⟩
  let q (d : Fˣ) : Functions →+* Functions :=
    { toFun := fun f ↦ (k d).comp (f.comp (translate d))
      map_zero' := ContinuousMap.ext fun _ ↦ (scale d).map_zero
      map_one' := ContinuousMap.ext fun _ ↦ (scale d).map_one
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ (scale d).map_add _ _
      map_mul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ (scale d).map_mul _ _ }
  let p (d : Fˣ) := W.read.symm.toRingHom.comp ((q d).comp W.read.toRingHom)
  have hp (d : Fˣ) (f : W.S.carrier) (α : Dhat) :
      W.read (p d f) α = scale d (W.read f (translate d α)) :=
    congrArg (fun f : Functions ↦ f α) (W.read.apply_symm_apply _)
  refine ⟨{ pull := fun d ↦
              { toRingHom := p d
                continuous_toRingHom := (W.read.toEquiv.isHomeomorph_iff.mp W.topology).2.comp
                  ((k d).continuous_postcomp.comp
                    ((ContinuousMap.continuous_precomp (translate d)).comp W.topology.continuous))
                map_mem_plus := fun f hf ↦ (W.plus _).mpr fun α ↦
                  (hp d f α).symm ▸ zScaleEquiv_mem_plus _ _ ((W.plus _).mp hf _)
                commutes := RingHom.ext fun b ↦ W.read.injective (ContinuousMap.ext fun α ↦ by
                  change W.read (p d (W.S.algebraMapB b)) α = W.read (W.S.algebraMapB b) α
                  rw [hp, W.constants, W.constants]
                  exact (scale d).commutes _) }
            formula := hp }⟩

/-- Paper: Complete IV.1.10.1.2, p. 405. The lift to X_* uses ℓ⁻¹(z/n) and evaluation
at α. Pullback by scaling is the diagonal translate, hence the map to the quotient is fixed. -/
theorem test_map (a : Scaling W) :
    ∃ y : Atlas M W.S BigBase,
      (∀ n α, W.read (y.x.coord n) α = (genericPoint M Hur).coord n) ∧
      (∀ t α, W.read (y.base t : W.S.carrier) α = algebraMap Hur _ (t α : Hur)) ∧
      (∀ d, y.x.map (a.pull d) = (descend W.S d y).x ∧
        ∀ t, (a.pull d).toRingHom (y.base t : W.S.carrier) =
          ((descend W.S d y).base t : W.S.carrier)) := by
  let j := W.read.symm.toRingHom.comp (algebraMap (HorizontalField Hur) Functions)
  have hj (t : HorizontalField Hur) (α : Dhat) : W.read (j t) α = t := by
    change W.read (W.read.symm _) α = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  let φ : (genericTest Hur).restrictBase (ringOfIntegersToField H Hur) ⟶ W.S :=
    { toRingHom := j
      continuous_toRingHom := ((W.read.toEquiv.isHomeomorph_iff.mp W.topology).2.comp
        (ContinuousMap.continuous_const' (X := Dhat) (Y := HorizontalField Hur)))
      map_mem_plus := fun t ht ↦ (W.plus _).mpr fun α ↦ by
        exact (hj t α).symm ▸ (show t ∈ HorizontalField.powerSeriesSubring Hur from ht)
      commutes := RingHom.ext fun b ↦ W.read.injective (ContinuousMap.ext fun α ↦ by
        exact (hj _ α).trans (W.constants b α).symm) }
  let ev : BigBase →+* Functions :=
    { toFun := fun t ↦ ⟨fun α ↦ algebraMap Hur _ (t α : Hur),
        (t.isLocallyConstant.comp (fun u ↦ algebraMap Hur (HorizontalField Hur) (u : Hur))).continuous⟩
      map_zero' := ContinuousMap.ext fun _ ↦ map_zero (algebraMap Hur (HorizontalField Hur))
      map_one' := ContinuousMap.ext fun _ ↦ map_one (algebraMap Hur (HorizontalField Hur))
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ map_add (algebraMap Hur (HorizontalField Hur)) _ _
      map_mul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ map_mul (algebraMap Hur (HorizontalField Hur)) _ _ }
  let b := (W.read.symm.toRingHom.comp ev).codRestrict W.S.plus (fun t ↦ (W.plus _).mpr
    fun α ↦ by
      change W.read (W.read.symm (ev t)) α ∈ _
      rw [RingEquiv.apply_symm_apply]
      exact (genericTest Hur).map_mem_plus (t α : Hur))
  have hb (t : BigBase) (α : Dhat) :
      W.read (b t : W.S.carrier) α = algebraMap Hur _ (t α : Hur) := by
    change W.read (W.read.symm (ev t)) α = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  have over : b.comp (algebraMap (𝓞 H) BigBase) = W.S.plusRingHom := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    apply W.read.injective
    apply ContinuousMap.ext
    intro α
    change W.read (b _ : W.S.carrier) α = W.read (W.S.algebraMapB r) α
    rw [hb, W.constants]
    rfl
  refine ⟨⟨(genericPoint M Hur).map φ, b, over⟩, fun n ↦ hj _, hb, fun d ↦ ⟨?_, ?_⟩⟩
  · change ((genericPoint M Hur).map φ).map (a.pull d) = d • (genericPoint M Hur).map φ
    rw [← scalarAct_map, ← genericPoint_equivariant, ← PuncturedTowerPoint.map_comp,
      ← PuncturedTowerPoint.map_comp]
    congr 1
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro t
    apply W.read.injective
    apply ContinuousMap.ext
    intro α
    change W.read ((a.pull d).toRingHom (j t)) α = W.read (j _) α
    rw [a.formula]
    exact (congrArg (zScaleEquiv _) (hj t _)).trans (hj _ α).symm
  · intro t
    apply W.read.injective
    apply ContinuousMap.ext
    intro α
    change W.read ((a.pull d).toRingHom (b t)) α =
      W.read (b (LocallyConstant.comap (translate d) t)) α
    rw [a.formula, hb, hb, AlgEquiv.commutes]
    rfl

/-- Paper: Complete IV.1.10.1.2, p. 406. Coefficient of zʲ in the continuous family. -/
@[expose] def coeff (f : Functions) (j : ℤ) (α : Dhat) : Hur :=
  (HorizontalField.toLaurentSeries Hur (f α)).coeff j

/-- Paper: Complete IV.1.10.1.2, p. 406. The coefficient functions have finite image. -/
theorem coeff_finite (f : Functions) (j : ℤ) :
    IsLocallyConstant (coeff f j) ∧ (Set.range (coeff f j)).Finite := by
  let _ : UniformSpace Hur := ⊥
  have lc : IsLocallyConstant (coeff f j) := by
    apply (IsLocallyConstant.iff_continuous _).mpr
    exact (LaurentSeries.uniformContinuous_coeff (K := Hur) j).continuous.comp f.continuous
  exact ⟨lc, lc.range_finite⟩

/-- Paper: Complete IV.1.10.1.2, p. 406. The invariant subring for simultaneous
translation and scaling. -/
@[expose] def invariants (a : Scaling W) : Subring W.S.carrier :=
  ⨅ d, ((a.pull d).toRingHom.eqLocus (RingHom.id _))

/-- Paper: Complete IV.1.10.1.2, p. 406. Coefficient form of the invariance equation. -/
theorem invariant_iff (a : Scaling W) (f : W.S.carrier) :
    f ∈ invariants W a ↔ ∀ j d α, coeff (W.read f) j (translate d α) *
      algebraMap F Hur (d : F) ^ j = coeff (W.read f) j α := by
  have scaled (d : Fˣ) (j : ℤ) (α : Dhat) :
      coeff (W.read ((a.pull d).toRingHom f)) j α =
        coeff (W.read f) j (translate d α) * algebraMap F Hur (d : F) ^ j := by
    unfold coeff
    rw [a.formula, mul_comm]
    change ((Units.map (algebraMap F Hur).toMonoidHom d ^ j : Hurˣ) : Hur) * _ = _
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  rw [invariants, Subring.mem_iInf]
  constructor
  · intro h j d α
    rw [← scaled, show (a.pull d).toRingHom f = f from h d]
  · intro h d
    apply RingHom.mem_eqLocus.mpr
    apply W.read.injective
    apply ContinuousMap.ext
    intro α
    apply (HorizontalField.toLaurentSeries Hur).injective
    exact HahnSeries.coeff_injective (funext fun j ↦ (scaled d j α).trans (h j d α))

/-- Paper: Complete IV.1.10.1.2, p. 406. The powers of two force a finite-image
coefficient of nonzero weight to vanish. -/
theorem nonzero_weight {j : ℤ} (hj : j ≠ 0) (b : Dhat → Hur) (hb : (Set.range b).Finite)
    (h : ∀ (m : ℕ), 1 ≤ m → ∀ α, b (translate (Units.mk0 (2 : F) two_ne_zero ^ m) α) *
      ((2 : Hur) ^ m) ^ j = b α) : b = 0 := by
  funext α
  change b α = 0
  by_contra hn
  let t (m : ℕ) := translate (Units.mk0 (2 : F) two_ne_zero ^ (m + 1)) α
  have hi : Function.Injective (b ∘ t) := by
    intro m n he
    change b (t m) = b (t n) at he
    have eq (m : ℕ) : b (t m) * ((2 : Hur) ^ (m + 1)) ^ j = b α :=
      h (m + 1) (Nat.succ_pos m) α
    have hm := eq m
    rw [he] at hm
    have hb' : b (t n) ≠ 0 := left_ne_zero_of_mul (hm.trans_ne hn)
    have hp := mul_left_cancel₀ hb' (hm.trans (eq n).symm)
    have hq : ((2 : ℚ) ^ (m + 1)) ^ j = ((2 : ℚ) ^ (n + 1)) ^ j := by
      apply (algebraMap ℚ Hur).injective
      simpa only [map_zpow₀, map_pow, map_ofNat] using hp
    rw [← zpow_natCast, ← zpow_natCast (2 : ℚ) (n + 1), ← zpow_mul, ← zpow_mul] at hq
    have heq := zpow_right_injective₀ (by decide : (0 : ℚ) < 2) (by decide) hq
    exact Nat.add_right_cancel (Nat.cast_injective (R := ℤ) (mul_right_cancel₀ hj heq))
  exact Set.infinite_range_of_injective hi (hb.subset (Set.range_comp_subset_range _ _))

/-- Paper: Complete IV.1.10.1.2, p. 406. Every discrete scalar orbit is dense. -/
theorem dense_orbit (α : Dhat) : DenseRange (fun d : Fˣ ↦ translate d α) :=
  (Homeomorph.mulRight α).surjective.denseRange.comp
    (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Fˣ))
    (Homeomorph.mulRight α).continuous

/-- Paper: Complete IV.1.10.1.2, p. 406. Every nonempty invariant open is all of P. -/
theorem invariant_open (V : Set Dhat) (ho : IsOpen V) (hn : V.Nonempty)
    (hi : ∀ d α, translate d α ∈ V ↔ α ∈ V) : V = Set.univ := by
  apply Set.eq_univ_of_forall
  intro α
  obtain ⟨_, hd, ⟨d, rfl⟩⟩ := (dense_orbit α).inter_open_nonempty V ho hn
  exact (hi d α).mp hd

/-- Paper: Complete IV.1.10.1.2, p. 406. The invariant ring consists exactly of K. -/
theorem invariant_ring (a : Scaling W) (f : W.S.carrier) :
    f ∈ invariants W a ↔ ∃ b : Hur, ∀ α, W.read f α = algebraMap Hur _ b := by
  constructor
  · intro hf
    have eq := (invariant_iff W a f).mp hf
    have h0 : ∀ α, coeff (W.read f) 0 α = coeff (W.read f) 0 1 := by
      intro α
      apply closure_minimal _ ((coeff_finite (W.read f) 0).1.isClosed_fiber
        (coeff (W.read f) 0 1)) (dense_orbit 1 α)
      rintro _ ⟨d, rfl⟩
      simpa only [Set.mem_ofPred_eq, zpow_zero, mul_one] using eq 0 d 1
    refine ⟨coeff (W.read f) 0 1, fun α ↦ ?_⟩
    apply (HorizontalField.toLaurentSeries Hur).injective
    apply HahnSeries.coeff_injective
    funext j
    rw [HorizontalField.algebraMap_eq, HorizontalField.toLaurentSeries_ofPowerSeries,
      HahnSeries.ofPowerSeries_C]
    change coeff (W.read f) j α = (HahnSeries.single (0 : ℤ) (coeff (W.read f) 0 1)).coeff j
    rw [HahnSeries.coeff_single]
    split
    · next h => subst j; exact h0 α
    · next hj =>
        have vanish := nonzero_weight hj (coeff (W.read f) j) (coeff_finite (W.read f) j).2
          (fun m _ β ↦ by
            simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, map_ofNat]
              using eq j (Units.mk0 (2 : F) two_ne_zero ^ m) β)
        exact congrFun vanish α
  · rintro ⟨b, hb⟩
    apply Subring.mem_iInf.mpr
    intro d
    apply RingHom.mem_eqLocus.mpr
    apply W.read.injective
    apply ContinuousMap.ext
    intro α
    rw [a.formula, hb, RingHom.id_apply, hb, AlgEquiv.commutes]

/-- Paper: Complete IV.1.10.1.2, p. 406. The only invariant topologically nilpotent
function is zero, including when the function is a division coordinate. -/
theorem invariant_nilpotent (a : Scaling W) (f : W.S.carrier)
    (inv : ∀ d, (a.pull d).toRingHom f = f) (hn : IsTopologicallyNilpotent f) :
    f = 0 := by
  have hf : f ∈ invariants W a := Subring.mem_iInf.mpr inv
  obtain ⟨b, hb⟩ := (invariant_ring W a f).mp hf
  let _ : UniformSpace Hur := ⊥
  have hcoeff : Continuous (fun x : W.S.carrier ↦ coeff (W.read x) 0 1) :=
    (LaurentSeries.uniformContinuous_coeff (K := Hur) 0).continuous.comp
      ((continuous_eval_const (1 : Dhat)).comp W.topology.continuous)
  have open_zero := isOpen_discrete ({0} : Set Hur)
  obtain ⟨n, hn'⟩ := (hn.eventually ((open_zero.preimage hcoeff).mem_nhds
    (show coeff (W.read 0) 0 1 = 0 by rw [map_zero]; rfl))).exists
  change coeff (W.read (f ^ n)) 0 1 = 0 at hn'
  unfold coeff at hn'
  rw [map_pow, pow_apply, hb, ← map_pow, HorizontalField.algebraMap_eq,
    HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_C] at hn'
  have hz : b = 0 := eq_zero_of_pow_eq_zero (n := n) (by
    change (HahnSeries.single (0 : ℤ) (b ^ n)).coeff 0 = 0 at hn'
    rwa [HahnSeries.coeff_single_same] at hn')
  apply W.read.injective
  rw [map_zero]
  exact ContinuousMap.ext fun α ↦ by rw [hb, hz, map_zero]; rfl

/-- Paper: Complete IV.1.10.1.2, p. 406. No invariant topologically nilpotent unit. -/
theorem no_invariant_unit (a : Scaling W) (f : W.S.carrier)
    (inv : ∀ d, (a.pull d).toRingHom f = f) : ¬IsPseudoUniformizer f := by
  let : Nontrivial W.S.carrier := W.read.symm.injective.nontrivial
  intro h
  exact h.isUnit.ne_zero (invariant_nilpotent W a f inv h.isTopologicallyNilpotent)

variable (a : Scaling W) (Y : UniformTateTest (𝓞 H) ⥤ Type)

/-- Paper: Complete IV.1.10.1.2, p. 405. A morphism out of [X_*/D] on sheafy tests
is a natural family on the atlas respecting descent. The target is used only on sheafy tests. -/
structure FromLimit where
  app : ∀ S : UniformTateTest (𝓞 H), IsSheafyWithIntegralElements S.plus →
    Atlas M S BigBase → Y.obj S
  natural : ∀ {S T} (hS hT) (φ : S ⟶ T) (y : Atlas M S BigBase) (z : Atlas M T BigBase),
    y.x.map φ = z.x → (∀ t, φ.toRingHom (y.base t : S.carrier) = (z.base t : T.carrier)) →
      Y.map φ (app S hS y) = app T hT z
  descent : ∀ S hS d y, app S hS (descend S d y) = app S hS y

/-- Paper: Complete IV.1.10.1.2, p. 405. Restriction of any morphism to the test is fixed. -/
theorem fixed_section (f : FromLimit M Y) :
    ∃ t : Y.obj W.S, ∀ d, Y.map (a.pull d) t = t := by
  obtain ⟨y, _, _, h⟩ := test_map M W a
  refine ⟨f.app W.S (test_sheafy W) y, fun d ↦ ?_⟩
  exact (f.natural _ (test_sheafy W) (a.pull d) y (descend W.S d y)
    (h d).1 (h d).2).trans (f.descent _ _ d y)

/-- Paper: Complete IV.1.10.1.2, p. 406. Data used of an analytic adic target on W.
Its Tate charts cover the underlying space. Sections landing in one chart pull back its
functions continuously and functorially. No uniformity of the target is assumed. -/
structure AnalyticCharts where
  space : Type
  [topology : TopologicalSpace space]
  points : Y.obj W.S → C(Dhat, space)
  points_pull : ∀ d t α, points (Y.map (a.pull d) t) α = points t (translate d α)
  chart : Type
  locus : chart → Set space
  isOpen : ∀ i, IsOpen (locus i)
  covers : ∀ x, ∃ i, x ∈ locus i
  ring : chart → Type
  [commRing : ∀ i, CommRing (ring i)]
  [top : ∀ i, TopologicalSpace (ring i)]
  [topRing : ∀ i, IsTopologicalRing (ring i)]
  [tate : ∀ i, IsTateRing (ring i)]
  pull : ∀ i t, (∀ α, points t α ∈ locus i) → ring i →+* W.S.carrier
  continuous : ∀ i t h, Continuous (pull i t h)
  natural : ∀ i d t h h', pull i (Y.map (a.pull d) t) h' =
    (a.pull d).toRingHom.comp (pull i t h)

attribute [instance] AnalyticCharts.topology AnalyticCharts.commRing AnalyticCharts.top
  AnalyticCharts.topRing AnalyticCharts.tate

/-- Paper: Complete IV.1.10.1.2, p. 406. A fixed section factors through one Tate affinoid. -/
theorem one_chart (A : AnalyticCharts W a Y) (t : Y.obj W.S)
    (ht : ∀ d, Y.map (a.pull d) t = t) : ∃ i, ∀ α, A.points t α ∈ A.locus i := by
  obtain ⟨i, hi⟩ := A.covers (A.points t 1)
  have hall := invariant_open (A.points t ⁻¹' A.locus i)
    ((A.isOpen i).preimage (A.points t).continuous) ⟨1, hi⟩ (fun d α ↦ by
      simp only [Set.mem_preimage, ← A.points_pull, ht])
  exact ⟨i, fun α ↦ Set.eq_univ_iff_forall.mp hall α⟩

/-- Paper: Complete IV.1.10.1.2, p. 405. No morphism from the explicit limit to any
analytic adic target with its Tate charts. This uses no cofinality hypothesis. -/
theorem no_analytic_map (A : AnalyticCharts W a Y) : IsEmpty (FromLimit M Y) := by
  constructor
  intro f
  obtain ⟨t, ht⟩ := fixed_section M W a Y f
  obtain ⟨i, h⟩ := one_chart W a Y A t ht
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := A.ring i)
  apply no_invariant_unit W a (A.pull i t h u) _ (hu.map (A.continuous i t h))
  intro d
  have e := A.natural i d t h (by rw [ht]; exact h)
  have aux (t' : Y.obj W.S) (h' : ∀ α, A.points t' α ∈ A.locus i)
      (eq : t' = t) : A.pull i t' h' = A.pull i t h := by subst t'; rfl
  exact DFunLike.congr_fun (e.symm.trans (aux _ _ (ht d))) u

/-- Paper: Complete IV.1.10.1.2, p. 405. No analytic representation, in particular no
ordinary punctured analytic formal disc. Even the forward map of a presentation fails. -/
theorem not_representable (A : AnalyticCharts W a Y) :
    ¬ Nonempty (FromLimit M Y) := by
  rintro ⟨f⟩
  exact (no_analytic_map M W a Y A).false f

/-- Paper: Complete IV.1.10.1.2, p. 406. The puncture condition on global division
coordinates rules out a quotient-free presentation, even without using the division relations. -/
theorem no_global_parameter (coord : Y.obj W.S → ℕ+ → W.S.carrier)
    (hn : ∀ t n, IsTopologicallyNilpotent (coord t n))
    (hp : ∀ t, Ideal.span (Set.range (coord t)) = ⊤)
    (pull : ∀ t d n, coord (Y.map (a.pull d) t) n = (a.pull d).toRingHom (coord t n)) :
    IsEmpty (FromLimit M Y) := by
  constructor
  intro f
  obtain ⟨t, ht⟩ := fixed_section M W a Y f
  have hz (n : ℕ+) : coord t n = 0 :=
    invariant_nilpotent W a _ (fun d ↦ by rw [← pull, ht]) (hn t n)
  have le : Ideal.span (Set.range (coord t)) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact hz n
  let : Nontrivial W.S.carrier := W.read.symm.injective.nontrivial
  rw [hp] at le
  exact top_ne_bot (le.antisymm bot_le)

/-- Paper: Complete IV.1.10.1.2, p. 406. With the discrete set D the inverse scalar
gives an invariant retraction to the identity slice, hence a section of orbit projection. -/
theorem discrete_section {X : Type*} [MulAction Fˣ X] (x : X) (d b : Fˣ) :
    (d * b)⁻¹ • (d • x) = b⁻¹ • x ∧ (1 : Fˣ)⁻¹ • x = x := by
  simp only [← mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, inv_one, one_smul,
    and_self]

/-- Paper: Complete IV.1.10.1.2, p. 406. The invariant ring contains a nonzero constant
and the ambient ring has a nonconstant Laurent monomial which is a pseudouniformizer. -/
theorem test_witness :
    (1 : W.S.carrier) ∈ invariants W a ∧ (1 : W.S.carrier) ≠ 0 ∧
    ∃ z : W.S.carrier, IsPseudoUniformizer z ∧ z ∉ invariants W a ∧
      ∀ α, coeff (W.read z) 1 α = 1 := by
  let : Nontrivial W.S.carrier := W.read.symm.injective.nontrivial
  let j := W.read.symm.toRingHom.comp (algebraMap (HorizontalField Hur) Functions)
  have hc : Continuous j := (W.read.toEquiv.isHomeomorph_iff.mp W.topology).2.comp
    (ContinuousMap.continuous_const' (X := Dhat) (Y := HorizontalField Hur))
  let z := HorizontalField.ofPowerSeries Hur PowerSeries.X
  have hv := (LaurentSeries.valuation_X_pow (K := Hur) 1).le
  rw [pow_one, Nat.cast_one] at hv
  have hz : IsPseudoUniformizer z :=
    isPseudoUniformizer_iff.mpr ⟨isUnit_iff_ne_zero.mpr (by
      change (HahnSeries.ofPowerSeries ℤ Hur PowerSeries.X : LaurentSeries Hur) ≠ 0
      simp), Valued.tendsto_zero_pow_of_le_exp_neg_one hv⟩
  refine ⟨one_mem _, one_ne_zero, j z, hz.map hc, fun h ↦
    no_invariant_unit W a _ (Subring.mem_iInf.mp h) (hz.map hc), fun α ↦ ?_⟩
  unfold coeff
  have hj : W.read (j z) = algebraMap (HorizontalField Hur) Functions z := W.read.apply_symm_apply _
  rw [hj]
  change (HahnSeries.ofPowerSeries ℤ Hur PowerSeries.X).coeff 1 = 1
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.coeff_single_same]

section

private theorem horizontalOrder_scale {K : Type} [Field K] (u : Kˣ) (x : HorizontalField K) :
    horizontalOrder K (zScaleEquiv u x) = horizontalOrder K x := by
  change Valued.v (HorizontalField.toLaurentSeries K (zScaleEquiv u x)) =
    Valued.v (HorizontalField.toLaurentSeries K x)
  by_cases hx : x = 0
  · simp only [hx, map_zero]
  have hle (r : WithZero (Multiplicative ℤ)) (hr : r ≠ 0) :
      Valued.v (HorizontalField.toLaurentSeries K (zScaleEquiv u x)) ≤ r ↔
        Valued.v (HorizontalField.toLaurentSeries K x) ≤ r := by
    simp only [LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hr, zScaleEquiv_coeff,
      mul_eq_zero, Units.ne_zero, false_or]
  exact le_antisymm ((hle _ (by simpa only [ne_eq, map_eq_zero] using hx)).2 le_rfl)
    ((hle _ (by simpa only [ne_eq, map_eq_zero] using hx)).1 le_rfl)

end

/-- Paper: Complete IV.1.10.1.2, p. 406. W itself is a nonempty analytic target satisfying
the chart hypotheses, and its identity section is detected on the test. -/
theorem charts_witness :
    ∃ A : AnalyticCharts W a (coyoneda.obj (Opposite.op W.S)), Nonempty A.space := by
  let ev (α : Dhat) : ↥(spa W.S.plus) :=
    ⟨ofValuation (testOrderAt W α), testOrderAt_mem W α⟩
  have hev : Continuous ev := (testOrderAt_continuous W).subtype_mk _
  let points (t : W.S ⟶ W.S) : C(Dhat, ↥(spa W.S.plus)) :=
    ⟨spaComap t.toRingHom t.continuous_toRingHom W.S.plus W.S.plus t.map_mem_plus ∘ ev,
      (continuous_spaComap t.toRingHom t.continuous_toRingHom _ _ t.map_mem_plus).comp hev⟩
  have hpoint (t : W.S ⟶ W.S) (α : Dhat) (f g : W.S.carrier) :
      (points t α).val.toValuativeRel.vle f g ↔
        horizontalOrder Hur (W.read (t.toRingHom f) α) ≤
          horizontalOrder Hur (W.read (t.toRingHom g) α) := by
    change (spaComap t.toRingHom t.continuous_toRingHom W.S.plus W.S.plus
      t.map_mem_plus (ev α)).val.toValuativeRel.vle f g ↔ _
    rw [spaComap_val, comap_vle]
    exact vle_ofValuation (testOrderAt W α) _ _
  refine ⟨{ space := ↥(spa W.S.plus)
            points := points
            points_pull := ?_
            chart := Unit
            locus := fun _ ↦ Set.univ
            isOpen := fun _ ↦ isOpen_univ
            covers := fun _ ↦ ⟨(), Set.mem_univ _⟩
            ring := fun _ ↦ W.S.carrier
            pull := fun _ t _ ↦ (show W.S ⟶ W.S from t).toRingHom
            continuous := fun _ t _ ↦ (show W.S ⟶ W.S from t).continuous_toRingHom
            natural := fun _ _ _ _ _ ↦ rfl }, ⟨points (𝟙 W.S) 1⟩⟩
  intro d t α
  change points (t ≫ a.pull d) α = points t (translate d α)
  apply Subtype.ext
  apply ValuationSpectrum.ext'
  intro f g
  rw [hpoint, hpoint]
  change horizontalOrder Hur (W.read ((a.pull d).toRingHom (t.toRingHom f)) α) ≤
    horizontalOrder Hur (W.read ((a.pull d).toRingHom (t.toRingHom g)) α) ↔
      horizontalOrder Hur (W.read (t.toRingHom f) (translate d α)) ≤
        horizontalOrder Hur (W.read (t.toRingHom g) (translate d α))
  simp only [a.formula, horizontalOrder_scale]

end Masullo.PartIV.Chapter1.UniversalCovers
