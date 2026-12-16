module

public import Masullo.PartIV.Chapter1.LocalCompletionFinite
public import Masullo.PartIV.Chapter1.LocalCompletionDescent
public import Masullo.PartIV.Chapter1.LocalCompletionGerms
import Masullo.PartIV.Chapter1.LocalCompletion_Imports

/-! Complete IV.1.6 (2026-12-13), joint witnesses for the local comparison (pp. 390–394). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct WithZero

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)

/-- Paper: Complete IV.1.6.2, p. 391. A stable test with a nontrivial
scalar moving a division coordinate, and a cover with distinct endomorphisms.
This tests both the Banach continuity condition and base change along a
nonidentity scalar arrow on the same nonzero finite algebra. -/
@[expose] def HasStableExample (M : IntegralModel c) (Q : Presentation D) : Prop :=
  ∃ (U : X M Q.base) (S : Stable Q U) (a : S.group) (n : ℕ+)
    (Y : Cover M Q) (f h : Y ⟶ Y),
    a ≠ 1 ∧ (S.act a).φ.toRingHom (U.pt.coord n) ≠ U.pt.coord n ∧
    Nontrivial (Y.alg U).obj ∧ f.app U ≠ h.app U ∧ Y.toFamily.Descent ∧
    Y.ContinuousAction ∧ Cartesian (R := Y.alg U) (S := Y.alg U)
      (S.act a) (Y.pull (S.act a))

-- Take the orbit of a test under the compact open unit group. Functions on that
-- group carry the translation action, and the coefficient maps are constant.

section

open Filter Huber
open scoped Pointwise

variable {R L : Type u} [CommRing R] [TopologicalSpace L] [CompactSpace L]
  [T2Space L] (T : UniformTateTest R)

private def sectionEval (a : L) : C(L, T.carrier) →+* T.carrier where
  toFun f := f a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def sectionPlus (L : Type u) [TopologicalSpace L] : Subring C(L, T.carrier) where
  carrier := {f | ∀ a, f a ∈ T.plus}
  zero_mem' _ := T.plus.zero_mem
  one_mem' _ := T.plus.one_mem
  add_mem' hf hg a := T.plus.add_mem (hf a) (hg a)
  neg_mem' hf a := T.plus.neg_mem (hf a)
  mul_mem' hf hg a := T.plus.mul_mem (hf a) (hg a)

private theorem sectionBounded {s : Set C(L, T.carrier)}
    (hs : ∀ f ∈ s, ∀ a, f a ∈ powerBoundedSubring T.carrier) : IsBounded s := by
  have hb := (nhds (0 : T.carrier)).basis_sets.nhds_continuousMapConst (X := L)
  refine isBounded_iff.mpr fun U hU ↦ ?_
  obtain ⟨⟨K', W⟩, ⟨_, hw⟩, hsub⟩ := hb.mem_iff.mp hU
  obtain ⟨V', hv, hmul⟩ := isBounded_iff.mp (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) W hw
  refine ⟨_, hb.mem_iff.mpr ⟨(Set.univ, V'), ⟨isCompact_univ, hv⟩, Set.Subset.rfl⟩, ?_⟩
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact hsub fun a _ ↦ hmul (Set.mul_mem_mul (hf (Set.mem_univ a)) (hs g hg a))

private def sectionTest (L : Type u) [TopologicalSpace L] [CompactSpace L] [T2Space L] :
    UniformTateTest R := by
  let i : T.carrier →+* C(L, T.carrier) := ContinuousMap.C
  have hi : Continuous i := ContinuousMap.continuous_const'
  have ho : IsOpen (sectionPlus T L : Set C(L, T.carrier)) := by
    have h := ContinuousMap.isOpen_setOfPred_range_subset (X := L) T.isOpen_plus
    simp only [Set.range_subset_iff] at h
    exact h
  have hb : IsBounded (sectionPlus T L : Set C(L, T.carrier)) :=
    sectionBounded T fun _ hf a ↦ T.le_powerBounded (hf a)
  have ht := (IsTateRing.exists_isPseudoUniformizer (A := T.carrier)).choose_spec
  have ht' : IsPseudoUniformizer (i _) := ht.map (φ := i) hi
  have : IsTateRing C(L, T.carrier) := IsTateRing.of_isOpen_isBounded _ ho hb ht'
  have : IsUniform C(L, T.carrier) := by
    refine ⟨sectionBounded T fun f hf a ↦ mem_powerBoundedSubring.mpr ?_⟩
    exact IsPowerBounded.map_of_isPseudoUniformizer ht' (φ := sectionEval T a)
      (continuous_eval_const a).continuousAt hf
  have : IsUniformAddGroup C(L, T.carrier) := by
    have he := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := L) (β := T.carrier)
    exact ⟨he.uniformContinuous_iff.mpr ((he.uniformContinuous.comp uniformContinuous_fst).sub
      (he.uniformContinuous.comp uniformContinuous_snd))⟩
  refine { carrier := C(L, T.carrier)
           plus := sectionPlus T L
           isOpen_plus := ho
           le_powerBounded := ?_
           isIntegrallyClosed_plus := ?_
           algebraMapB := i.comp T.algebraMapB
           map_mem_plus := fun b _ ↦ T.map_mem_plus b }
  · intro f hf
    exact mem_powerBoundedSubring.mpr (isPowerBounded_iff.mpr
      (hb.subset (Set.range_subset_iff.mpr fun n ↦ (sectionPlus T L).pow_mem hf n)))
  · intro f hf a
    let j := ((sectionEval T a).comp (sectionPlus T L).subtype).codRestrict T.plus
      (fun h ↦ h.property a)
    exact T.isIntegrallyClosed_plus _ (hf.map_of_comp_eq j (sectionEval T a) rfl)

end

section

open Filter Huber

variable {R L : Type u} [CommRing R] [TopologicalSpace L] (T : UniformTateTest R)

private theorem sectionNilpotent (f : C(L, T.carrier)) {x : T.carrier}
    (hx : IsTopologicallyNilpotent x) (h : ∀ a, ∃ u : T.plusˣ, f a = x * (u.val : T.carrier)) :
    IsTopologicallyNilpotent f := by
  have hb := (nhds (0 : T.carrier)).basis_sets.nhds_continuousMapConst (X := L)
  refine hb.tendsto_right_iff.mpr ?_
  rintro ⟨K', W⟩ ⟨_, hw⟩
  obtain ⟨V', hv, hmul⟩ := isBounded_iff.mp
    (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) W hw
  filter_upwards [hx.eventually_mem hv] with n hn
  intro a _
  obtain ⟨u, hu⟩ := h a
  rw [pow_apply, hu, mul_pow]
  exact hmul (Set.mul_mem_mul hn (T.le_powerBounded (T.plus.pow_mem u.val.property n)))

-- The pointwise unit factors need not be chosen continuously. Their inverses
-- lie in the bounded plus ring, so the difference of two inverses tends to zero.
private theorem sectionUnit (f : C(L, T.carrier)) {x : T.carrier}
    (hx : IsUnit x) (h : ∀ a, ∃ u : T.plusˣ, f a = x * (u.val : T.carrier)) :
    IsUnit f := by
  choose u hu using h
  let v (a : L) : T.carrier := (↑(u a)⁻¹ : T.plus)
  let b (a : L) : T.carrier := (↑hx.unit⁻¹ : T.carrier) * v a
  have he (a : L) : f a * b a = 1 := by
    rw [hu, mul_mul_mul_comm, hx.mul_val_inv, one_mul]
    exact congrArg Subtype.val (u a).val_inv
  have hc : Continuous b := by
    refine continuous_iff_continuousAt.mpr fun a ↦ ?_
    have hd : Tendsto (fun y ↦ f a - f y) (nhds a) (nhds 0) :=
      sub_self (f a) ▸ (tendsto_const_nhds (x := f a)).sub (f.continuous.tendsto a)
    have ht := (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)).tendsto_mul hd
      (b := v) (Eventually.of_forall fun y ↦ T.le_powerBounded (↑(u y)⁻¹ : T.plus).property)
    have heq : b = fun y ↦ b a + b a * (↑hx.unit⁻¹ : T.carrier) * ((f a - f y) * v y) := by
      funext y
      calc
        b y = b a + b a * (f a - f y) * b y := by
          rw [mul_sub, sub_mul, mul_comm (b a) (f a), he, one_mul, mul_assoc, he, mul_one,
            add_sub_cancel]
        _ = _ := by dsimp only [b]; ring
    have ht' := (tendsto_const_nhds (x := b a)).add
      ((tendsto_const_nhds (x := b a * (↑hx.unit⁻¹ : T.carrier))).mul ht)
    rw [mul_zero, add_zero] at ht'
    exact ht'.congr' (Eventually.of_forall fun y ↦ (congrFun heq y).symm)
  let g : C(L, T.carrier) := ⟨b, hc⟩
  have hfg : f * g = 1 := ContinuousMap.ext he
  exact ⟨⟨f, g, hfg, (mul_comm _ _).trans hfg⟩, rfl⟩

end

section

private theorem orbit_multiple (W : IntegralLocalTest M D.w.w) (m : ℕ+) (a : Eˣ) (ha : a ∈ D.units) :
    ∃ u : W.test.plusˣ, (translate D a W).pt.coord m = W.pt.coord m * (u.val : W.test.carrier) := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  obtain ⟨b, hb⟩ := ha
  let f := series D M (b : O)
  have h0 : f.constantCoeff = 0 := ((completedAction D M).act (b : O)).zero_constantCoeff
  obtain ⟨P, hP⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hP₁ : P.constantCoeff = D.loc.intMap (b : O) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0, ← hP]
    exact (completedAction D M).coeff_one_act (b : O)
  have hp : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP₁ ▸ b.isUnit.map D.loc.intMap)
  let ι : V →+* W.test.plus := W.toV.codRestrict W.test.plus W.map_plus
  obtain ⟨ψ, hψ, _, hs⟩ := chart_eval_series_plus W.test ι (W.pt.isTopologicallyNilpotent m)
  have hb' : ((b : O) : E) = (a : E) * (D.w.p : E) ^ 0 := by
    rw [pow_zero, mul_one]
    exact congrArg Units.val hb
  have htrans := translate_spec D a W 0 (b : O) hb' m
  have hseries : HasSum (fun n : ℕ ↦ W.toV (PowerSeries.coeff n f) * W.pt.coord m ^ n)
      ((translate D a W).pt.coord m : W.test.carrier) := by
    simpa only [pow_zero, PNat.mk_one, mul_one] using htrans
  obtain ⟨u, hu⟩ := hp.map ψ
  refine ⟨u, ?_⟩
  have he : (ψ f : W.test.carrier) = (translate D a W).pt.coord m := (hs f).unique hseries
  rw [← he, hP, map_mul, Subring.coe_mul, hψ, hu]

end

section

variable [CompactSpace D.units]

private def orbitEval (T : UniformTateTest (𝓞 H)) (a : D.units) :
    sectionTest T D.units ⟶ T where
  toRingHom := sectionEval T a
  continuous_toRingHom := (show Continuous (fun f : C(D.units, T.carrier) ↦ f a) from
    continuous_eval_const a)
  map_mem_plus _ hf := hf a
  commutes := rfl

private def orbitCoord (W : IntegralLocalTest M D.w.w) (n : ℕ+) :
    C(D.units, W.test.carrier) :=
  ⟨fun a ↦ (translate D a.val W).pt.coord n,
    (translate_continuous D W n).comp continuous_subtypeVal⟩

private def orbitPoint (W : IntegralLocalTest M D.w.w) :
    PuncturedTowerPoint M.action (sectionTest W.test D.units) where
  coord := orbitCoord (D := D) W
  isTopologicallyNilpotent n := sectionNilpotent W.test _ (W.pt.isTopologicallyNilpotent n)
    (fun a : D.units ↦ orbit_multiple W n a.val a.property)
  compat n r := by
    apply ContinuousMap.ext
    intro a
    have he := UniformTateTest.evalFormalEndo_map (orbitEval (D := D) W.test a)
      (M.action.act (r : 𝓞 F)) (orbitCoord (D := D) W (n * r))
      (sectionNilpotent W.test _ (W.pt.isTopologicallyNilpotent (n * r))
        (fun b : D.units ↦ orbit_multiple W (n * r) b.val b.property))
    exact ((translate D a.val W).pt.compat n r).trans he.symm
  punctured := by
    obtain ⟨n, hn⟩ := W.pt.exists_isUnit
    have hu := sectionUnit W.test (orbitCoord (D := D) W n) hn
      (fun a ↦ orbit_multiple W n a.val a.property)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self n)) hu

variable {B : Base D} (U : X M B)

private def orbitTest : X M B where
  test := sectionTest U.test D.units
  pt := orbitPoint U.toIntegralLocalTest
  toV := ContinuousMap.C.comp U.toV
  continuous_toV := ContinuousMap.continuous_const'.comp U.continuous_toV
  map_plus b _ := U.map_plus b
  commutes := congrArg
    (RingHom.comp (ContinuousMap.C : U.test.carrier →+* C(D.units, U.test.carrier))) U.commutes
  coeff := ContinuousMap.C.comp U.coeff
  cont := ContinuousMap.continuous_const'.comp U.cont
  bounded b hb _ := U.bounded b hb
  comm := congrArg (RingHom.comp (ContinuousMap.C : U.test.carrier →+* C(D.units, U.test.carrier))) U.comm

private def orbitAt (a : D.units) : IntegralLocalTest.Hom
    (orbitTest U).toIntegralLocalTest (translate D a.val U.toIntegralLocalTest) where
  hom := orbitEval U.test a
  map_pt := rfl
  comm_toV := rfl

end

-- A fixed point of formal negation is killed by doubling. Applying this one
-- level further up the division tower would annihilate each coordinate.

section

private theorem double_zero_of_neg_fixed (S : UniformTateTest (𝓞 H)) {x : S.carrier}
    (hx : IsTopologicallyNilpotent x)
    (h : S.evalFormalEndo (M.action.act (-1)) x hx = x) :
    S.evalFormalEndo (M.action.act 2) x hx = 0 := by
  let _ : Algebra (𝓞 H) S.plus := S.plusRingHom.toAlgebra
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have : M.law.IsComm := M.action.isComm
  let p : M.law.TopNilpotentPoint S.plus :=
    ⟨⟨x, S.mem_plus_of_isTopologicallyNilpotent hx⟩, S.isTopologicallyNilpotent_plus hx⟩
  let e (r : 𝓞 F) := (M.action.act r).toTopNilpotentPointHom S.plus p
  have hadd (r s : 𝓞 F) : e (r + s) = e r + e s := by
    let _ : UniformSpace (𝓞 H) := ⊥
    apply FormalGroup.TopNilpotentPoint.ext
    simp only [e, FormalGroup.TopNilpotentPoint.val_add_eq_eval₂,
      FormalGroupHom.val_toTopNilpotentPointHom, M.action.act_add, PowerSeries.eval₂]
    exact MvPowerSeries.eval₂_subst_finTwo (M.action.act r).hasSubst
      (M.action.act s).hasSubst (PowerSeries.hasEval p.hasEval) M.law.toPowerSeries
  have he : e (-1) = e 1 := by
    apply FormalGroup.TopNilpotentPoint.ext
    apply S.plus.subtype_injective
    simp only [e, M.action.act_one, FormalGroupHom.toTopNilpotentPointHom_id, AddMonoidHom.id_apply]
    exact h
  have h0 : e 0 = 0 := add_left_cancel ((hadd 0 0).symm.trans (by rw [add_zero, add_zero]))
  have h2 : e 2 = 0 := by
    have hh := hadd 1 (-1)
    rw [add_neg_cancel, h0, he] at hh
    rw [← one_add_one_eq_two, hadd, ← hh]
  exact congrArg (fun y : M.law.TopNilpotentPoint S.plus ↦ (y.val : S.carrier)) h2

private theorem neg_moves (S : UniformTateTest (𝓞 H)) [Nontrivial S.carrier]
    (p : PuncturedTowerPoint M.action S) :
    ∃ n, ((-1 : Fˣ) • p).coord n ≠ p.coord n := by
  by_contra! h
  obtain ⟨n, hn⟩ := p.exists_isUnit
  apply hn.ne_zero
  rw [p.compat n 2]
  have hh := h (n * 2)
  have hneg : algebraMap (𝓞 F) F (-1) = ((1 : ℕ+) : F) * ((-1 : Fˣ) : F) := by simp
  rw [scalarAct_coord_of_mul_eq M S p _ hneg, one_mul] at hh
  simpa only [PNat.val_ofNat, Nat.cast_ofNat] using double_zero_of_neg_fixed S _ hh

end

section

variable [CompactSpace D.units] {B : Base D} (U : X M B)

private theorem orbit_coord_congr {W W' : IntegralLocalTest M D.w.w} (h : W = W') (n : ℕ+) :
    HEq (W.pt.coord n) (W'.pt.coord n) := by
  cases h
  rfl

private def orbitArrow (a : D.units) : Arrow ⟨B, ⊤⟩ (orbitTest U) (orbitTest U) where
  a := a.val
  allowed := Subgroup.mem_top _
  φ :=
    { toRingHom := (ContinuousMap.compRightAlgHom U.test.carrier U.test.carrier
        (⟨fun b ↦ a * b,
          ((continuous_const (y := a.val)).mul continuous_subtypeVal).subtype_mk _⟩ : C(D.units, D.units))).toRingHom
      continuous_toRingHom := ContinuousMap.compRightAlgHom_continuous _ _ _
      map_mem_plus := fun _ hf b ↦ hf (a * b)
      commutes := rfl }
  coeff := rfl
  point := by
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro b
    have h := congrArg (fun p ↦ p.coord n) (translate_natural D a.val (orbitAt U b))
    exact (eq_of_heq (orbit_coord_congr (translate_mul D a.val b.val U.toIntegralLocalTest) n)).trans h.symm

private def orbitStable : Stable ⟨B, ⊤⟩ (orbitTest U) where
  group := D.units.comap (⊤ : Subgroup Eˣ).subtype
  isOpen := D.density.2.2.1.preimage continuous_subtypeVal
  act a := orbitArrow U ⟨a.val.val, a.property⟩
  scalar _ := rfl
  one := by
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro f
    apply ContinuousMap.ext
    intro b
    exact congrArg (fun c : D.units ↦ sectionEval U.test c f) (one_mul b)
  mul a b := by
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro f
    apply ContinuousMap.ext
    intro d
    exact congrArg (fun c : D.units ↦ sectionEval U.test c f)
      (mul_assoc (⟨a.val.val, a.property⟩ : D.units) ⟨b.val.val, b.property⟩ d)
  continuous f := by
    let G := D.units.comap (⊤ : Subgroup Eˣ).subtype
    let i : G → D.units := fun a ↦ ⟨a.val.val, a.property⟩
    have hi : Continuous i := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((f : C(D.units, U.test.carrier)).continuous.comp
        (((continuous_subtypeVal.comp (hi.comp continuous_fst)).mul
          (continuous_subtypeVal.comp continuous_snd)).subtype_mk _))

end

section

variable {B : Base D}

private theorem stable_orbit (U : X M B) [Nontrivial U.test.carrier] :
    ∃ (W : X M B) (S : Stable (⟨B, ⊤⟩ : Presentation D) W) (a : S.group) (n : ℕ+),
      a.val.val ∈ D.denseScalars ∧ (S.act a).φ.toRingHom (W.pt.coord n) ≠ W.pt.coord n := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let W := orbitTest U
  let S := orbitStable U
  let a := Units.map (algebraMap F E).toMonoidHom (-1 : Fˣ)
  have ha : a ∈ D.units := by
    refine ⟨-1, Units.ext ?_⟩
    simp only [a, Units.coe_map, Units.val_neg, Units.val_one, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, map_neg, map_one]
  let b : S.group := ⟨⟨a, Subgroup.mem_top _⟩, ha⟩
  have : Nontrivial W.test.carrier := (orbitEval U.test (1 : D.units)).toRingHom.domain_nontrivial
  obtain ⟨n, hn⟩ := neg_moves W.test W.pt
  refine ⟨W, S, b, n, ⟨-1, rfl⟩, ?_⟩
  have hp := (S.act b).point
  rw [S.scalar] at hp
  have hg := orbit_coord_congr (translate_global D (-1 : Fˣ) W.toIntegralLocalTest) n
  exact fun h ↦ hn ((eq_of_heq hg).symm.trans
    ((congrArg (fun p ↦ p.coord n) hp).symm.trans h))

end

-- The split two-sheet cover detects the distinction between the identity and the swap.

section

variable {Q : Presentation D}

private def twoSheetFamily (M : IntegralModel c) (Q : Presentation D) : Family M Q where
  alg U := CommAlgCat.FiniteEtale.of U.test.carrier (Bool → U.test.carrier)
  pull f := RingHom.pi fun i ↦ f.φ.toRingHom.comp (Pi.evalRingHom _ i)

private theorem twoSheetCartesian {U W : X M Q.base} (f : Arrow Q U W) :
    Cartesian (R := (twoSheetFamily M Q).alg U) (S := (twoSheetFamily M Q).alg W)
      f ((twoSheetFamily M Q).pull f) := by
  let := f.φ.toRingHom.toAlgebra
  refine ⟨Algebra.TensorProduct.piScalarRight U.test.carrier W.test.carrier
    W.test.carrier Bool, ?_⟩
  intro x
  funext i
  have h := Algebra.TensorProduct.piScalarRight_tmul_apply U.test.carrier W.test.carrier
    W.test.carrier (1 : W.test.carrier) (show Bool → U.test.carrier from x) i
  exact h.trans (by rw [Algebra.smul_def, mul_one]; rfl)

private theorem twoSheetContinuity : (twoSheetFamily M Q).ContinuousAction := by
  intro U S x
  have ht : IsModuleTopology U.test.carrier (Bool → U.test.carrier) := inferInstance
  have htop := eq_moduleTopology U.test.carrier (Bool → U.test.carrier)
  have hh : Continuous (fun (a : S.group) (i : Bool) ↦ (S.act a).φ.toRingHom (x i)) :=
    continuous_pi fun i ↦ S.continuous (x i)
  exact htop ▸ hh

private def twoSheetCover (M : IntegralModel c) (Q : Presentation D) : Cover M Q where
  toFamily := twoSheetFamily M Q
  descent :=
    { cartesian := twoSheetCartesian
      identity := fun f _ hp ↦ by
        apply RingHom.ext
        intro x
        funext i
        exact DFunLike.congr_fun (congrArg UniformTateTest.Hom.toRingHom hp) (x i)
      composition := fun f h j _ hp ↦ by
        apply RingHom.ext
        intro x
        funext i
        exact DFunLike.congr_fun (congrArg UniformTateTest.Hom.toRingHom hp) (x i)
      continuous := twoSheetContinuity }

private def twoSheetSwitch (M : IntegralModel c) (Q : Presentation D) :
    (twoSheetCover M Q).Hom (twoSheetCover M Q) where
  app U := AlgHom.pi fun i ↦ Pi.evalAlgHom U.test.carrier _ (!i)
  natural := fun _ _ ↦ rfl

private def twoSheetIdentity (M : IntegralModel c) (Q : Presentation D) :
    (twoSheetCover M Q).Hom (twoSheetCover M Q) where
  app U := AlgHom.id U.test.carrier _
  natural := fun _ _ ↦ rfl

private theorem twoSheetSwitch_ne (U : X M Q.base) [Nontrivial U.test.carrier] :
    (twoSheetSwitch M Q).app U ≠ (twoSheetIdentity M Q).app U := by
  intro h
  have hh := congrFun (DFunLike.congr_fun h (fun i ↦ if i then 1 else 0)) false
  exact one_ne_zero hh

private theorem stable_example_of_moved_coord
    (U : X M Q.base) (S : Stable Q U) (a : S.group) (n : ℕ+)
    (hm : (S.act a).φ.toRingHom (U.pt.coord n) ≠ U.pt.coord n) :
    HasStableExample M Q := by
  have : Nontrivial U.test.carrier := nontrivial_of_ne _ _ hm
  have ha : a ≠ 1 := by
    intro h
    apply hm
    rw [h, S.one]
    rfl
  let Y := twoSheetCover M Q
  refine ⟨U, S, a, n, Y, twoSheetSwitch M Q, twoSheetIdentity M Q, ha, hm, ?_,
    twoSheetSwitch_ne U, Y.descent, Y.descent.continuous, Y.descent.cartesian (S.act a)⟩
  exact inferInstanceAs (Nontrivial (Bool → U.test.carrier))

private def restrictStable {B : Base D} {U : X M B}
    (S : Stable (⟨B, ⊤⟩ : Presentation D) U) : Stable (Zv B) U :=
  let i : (Zv B).scalars →* (⟨B, ⊤⟩ : Presentation D).scalars := Subgroup.inclusion le_top
  let j : S.group.comap i →* S.group :=
    { toFun := fun a ↦ ⟨i a.val, a.property⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b ↦ Subtype.ext (map_mul i a.val b.val) }
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hj : Continuous j := (hi.comp continuous_subtypeVal).subtype_mk _
  { group := S.group.comap i
    isOpen := S.isOpen.preimage hi
    act := fun a ↦
      { a := (S.act (j a)).a
        allowed := S.scalar (j a) ▸ a.val.property
        φ := (S.act (j a)).φ
        coeff := (S.act (j a)).coeff
        point := (S.act (j a)).point }
    scalar := fun a ↦ S.scalar (j a)
    one := by
      show (S.act (j 1)).φ = _
      rw [map_one, S.one]
    mul := fun a b ↦ by
      show (S.act (j (a * b))).φ = (S.act (j a)).φ ≫ (S.act (j b)).φ
      rw [map_mul, S.mul]
    continuous := fun b ↦ (S.continuous b).comp hj }

private theorem stable_examples_of_moved_dense_coord {B : Base D}
    (U : X M B) (S : Stable (⟨B, ⊤⟩ : Presentation D) U) (a : S.group) (n : ℕ+)
    (hd : a.val.val ∈ D.denseScalars)
    (hm : (S.act a).φ.toRingHom (U.pt.coord n) ≠ U.pt.coord n) :
    HasStableExample M ⟨B, ⊤⟩ ∧ HasStableExample M (Zv B) ∧
      ∃ (Y : Cover M ⟨B, ⊤⟩) (W : X M B) (f h : Y ⟶ Y),
        Nontrivial (Y.alg W).obj ∧
        ((denseMap B).restrict M).map f ≠ ((denseMap B).restrict M).map h := by
  let S' := restrictStable S
  let a' : S'.group := ⟨⟨a.val.val, hd⟩, a.property⟩
  have hm' : (S'.act a').φ.toRingHom (U.pt.coord n) ≠ U.pt.coord n := hm
  have : Nontrivial U.test.carrier := nontrivial_of_ne _ _ hm
  let Y := twoSheetCover M (⟨B, ⊤⟩ : Presentation D)
  let T := (denseMap B).restrict M
  refine ⟨stable_example_of_moved_coord U S a n hm,
    stable_example_of_moved_coord U S' a' n hm', Y, U, twoSheetSwitch _ _, twoSheetIdentity _ _,
    inferInstanceAs (Nontrivial (Bool → U.test.carrier)), ?_⟩
  intro h
  have hh := congrArg (fun m : (T.obj Y).Hom (T.obj Y) ↦ m.app U) h
  have : Nontrivial ((denseMap B).onTest U).test.carrier := ‹Nontrivial U.test.carrier›
  exact twoSheetSwitch_ne ((denseMap B).onTest U) hh

end

/-- Test all three cases of iv:dense with both groups on the same bases. -/
theorem stable_examples (M : IntegralModel c) {B : Base D} (hB : MainBase B) :
    HasStableExample M ⟨B, ⊤⟩ ∧ HasStableExample M (Zv B) ∧
    ∃ (Y : Cover M ⟨B, ⊤⟩) (U : X M B) (f h : Y ⟶ Y),
      Nontrivial (Y.alg U).obj ∧
      ((denseMap B).restrict M).map f ≠ ((denseMap B).restrict M).map h := by
  have hp : Nonempty (Point M ⟨B, ⊤⟩) := by
    obtain ⟨A⟩ := closureData_nonempty D
    obtain ⟨p⟩ := points_nonempty M A
    rcases hB with rfl | rfl | ⟨A', rfl⟩
    · exact ⟨(p.pb.over (barToS D)).over (sToV D)⟩
    · exact ⟨p.pc.over (cToη A)⟩
    · obtain ⟨p'⟩ := points_nonempty M A'
      exact ⟨p'.pc⟩
  obtain ⟨P⟩ := hp
  have : Nontrivial P.x.test.carrier := (algebraMap P.x.test.carrier P.Ω).domain_nontrivial
  obtain ⟨U, S, a, n, hd, hm⟩ := stable_orbit P.x
  exact stable_examples_of_moved_dense_coord U S a n hd hm

-- Start with the rank-one special point of an integral Laurent chart. Extend
-- its residue constants inside the algebraic closure before completing.
section

private theorem extend_residue {J : Type u} [Field J] [IsAlgClosed J] (j : V →+* J)
    (hj : j D.w.π = 0) :
    ∃ l : AlgebraicClosure k →+* J, l.comp (geometricSpecial D).ι = j := by
  have hmax : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    Valuation.maximalIdeal_eq_span_of_map_eq_exp_neg_one Valued.v D.w.uniformizer
  have hker : IsLocalRing.maximalIdeal V ≤ RingHom.ker j := by
    rw [hmax, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hj
  let i : k →+* J := Ideal.Quotient.lift _ j (fun _ hb ↦ hker hb)
  let : Algebra k J := i.toAlgebra
  let l : AlgebraicClosure k →ₐ[k] J := IsAlgClosed.lift
  exact ⟨l.toRingHom, RingHom.ext fun x ↦ l.commutes (IsLocalRing.residue V x)⟩

private theorem bounded_residue (S : UniformTateTest (𝓞 H))
    (f : AlgebraicClosure k →+* S.carrier) (hf : ∀ b, f ((geometricSpecial D).ι b) ∈ S.plus)
    (b : AlgebraicClosure k) : f b ∈ S.plus := by
  let i := f.comp (algebraMap k (AlgebraicClosure k))
  have hi (y : k) : i y ∈ S.plus := by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    exact hf x
  exact S.isIntegrallyClosed_plus _ (IsIntegral.map_of_comp_eq (i.codRestrict _ hi) f rfl
    (Algebra.IsIntegral.isIntegral (R := k) b))

private theorem geometric_test_at {S : UniformTateTest (𝓞 H)} {t : S.carrier} {ρ : ℝ}
    (z : RankOneSpectrum S t ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (i : V →+* S.carrier) (hz : z.seminorm (i D.w.π) = 0) :
    ∃ (R : UniformTateTest (𝓞 H)) (f : S ⟶ R) (l : AlgebraicClosure k →+* R.carrier),
      Nontrivial R.carrier ∧ l.comp (geometricSpecial D).ι = f.toRingHom.comp i := by
  let L := z.CompletedResidueField
  let : NormedField L := inferInstanceAs (NormedField z.CompletedResidueField)
  let : CompleteSpace L := inferInstanceAs (CompleteSpace z.CompletedResidueField)
  let : IsUltrametricDist L := z.isUltrametricDist_completedResidueField
  let t₀ : L := z.residueMap t
  have ht₀ : ‖t₀‖ = ρ := (z.norm_residueMap t).trans z.normalized
  let : NontriviallyNormedField L :=
    { ‹NormedField L› with
      non_trivial := ⟨t₀⁻¹, by rw [norm_inv, ht₀]; exact (one_lt_inv₀ hρ₀).mpr hρ₁⟩ }
  let J := AlgebraicClosure L
  let : NormedField J := spectralNorm.normedField L J
  let : NormedAlgebra L J := spectralNorm.normedAlgebra L J
  let : IsUltrametricDist J := IsUltrametricDist.of_normedAlgebra L
  let C := UniformSpace.Completion J
  let : NormedField C := inferInstanceAs (NormedField (UniformSpace.Completion J))
  let : CompleteSpace C := inferInstanceAs (CompleteSpace (UniformSpace.Completion J))
  let : IsUltrametricDist C := inferInstanceAs (IsUltrametricDist (UniformSpace.Completion J))
  let j : L →+* C := UniformSpace.Completion.coeRingHom.comp (algebraMap L J)
  have hj (x : L) : ‖j x‖ = ‖x‖ := by
    exact (UniformSpace.Completion.norm_coe (algebraMap L J x)).trans (norm_algebraMap' J x)
  have hc : Continuous j := (AddMonoidHomClass.isometry_of_norm j hj).continuous
  let f := j.comp z.residueMap
  have hf : Continuous f := hc.comp z.continuous_residueMap
  have hnorm (a : S.carrier) : ‖f a‖ = z.seminorm a := (hj (z.residueMap a)).trans (z.norm_residueMap a)
  have htn : ‖f t‖ = ρ := (hnorm t).trans z.normalized
  let R := normedFieldTest C (f t) (htn ▸ hρ₁) (norm_pos_iff.mp (htn ▸ hρ₀))
    (f.comp S.algebraMapB) (fun b ↦ (hnorm _).trans_le (z.le_one_on_plus _ (S.map_mem_plus b)))
  let fR : S ⟶ R := ⟨f, hf, fun a ha ↦ (hnorm a).trans_le (z.le_one_on_plus a ha), rfl⟩
  let iJ := (algebraMap L J).comp (z.residueMap.comp i)
  have hiJ : iJ D.w.π = 0 := by
    have h : z.residueMap (i D.w.π) = 0 := norm_eq_zero.mp ((z.norm_residueMap _).trans hz)
    exact (congrArg (algebraMap L J) h).trans (map_zero _)
  obtain ⟨l, hl⟩ := extend_residue (D := D) iJ hiJ
  let q : J →+* C := UniformSpace.Completion.coeRingHom
  exact ⟨R, fR, q.comp l, inferInstanceAs (Nontrivial C), congrArg q.comp hl⟩

private theorem geometric_special_test (M : IntegralModel c) (D : Place g) :
    ∃ U : X M (geometricSpecial D), Nontrivial U.test.carrier := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨_, P, _⟩ := (LocalChart.factors_witness T).1
  obtain ⟨s, hs⟩ := (LocalChart.unique_special_point P).exists
  have hp : (1 : ℝ) < D.w.p := by exact_mod_cast D.w.prime.one_lt
  obtain ⟨R, f, l, hR, hl⟩ := geometric_test_at (D := D) s
    (inv_pos.mpr (zero_lt_one.trans hp)) (inv_lt_one_of_one_lt₀ hp) P.toV hs
  let W : IntegralLocalTest M D.w.w :=
    ⟨⟨R, P.pt.map f⟩, f.toRingHom.comp P.toV, f.continuous_toRingHom.comp P.continuous,
      fun b ↦ f.map_mem_plus _ (P.plus b), by
        rw [RingHom.comp_assoc, P.commutes]; exact f.commutes⟩
  have hb := bounded_residue (D := D) R l fun b ↦
    (RingHom.congr_fun hl b).symm ▸ W.map_plus b
  exact ⟨⟨W, l, continuous_bot, fun b _ ↦ hb b, hl⟩, hR⟩

end

/-- The closed, geometric closed and integral geometric bases also admit
nontrivial continuous descent. -/
theorem closed_examples (M : IntegralModel c) (A : ClosureData D) :
    HasStableExample M (Zs D) ∧ HasStableExample M (Zbar D) ∧
    HasStableExample M (ZOC A) := by
  obtain ⟨U, hU⟩ := geometric_special_test M D
  have example_of_test {B : Base D} (W : X M B) (h : Nontrivial W.test.carrier) :
      HasStableExample M ⟨B, ⊤⟩ := by
    obtain ⟨W', S, a, n, _, hm⟩ := stable_orbit W
    exact stable_example_of_moved_coord W' S a n hm
  exact ⟨example_of_test ((barToS D).onTest U) hU, example_of_test U hU,
    example_of_test ((barToOC A).onTest U) hU⟩


variable {A : ClosureData D} (p : Points M A)

section

private theorem exists_nontrivial_frobenius (L : Type*) [Field L] [Finite L] :
    ∃ σ : Gal(AlgebraicClosure L / L), σ ≠ 1 := by
  let := Fintype.ofFinite L
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic L (AlgebraicClosure L)
  refine ⟨σ, ?_⟩
  intro hσ
  have hn : 1 < Fintype.card L := Fintype.one_lt_card
  let f : Polynomial (AlgebraicClosure L) := Polynomial.X ^ Fintype.card L - Polynomial.X
  have hf : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hn
  have hroot : {b | f.IsRoot b} = Set.univ := by
    refine Set.eq_univ_of_forall fun b ↦ ?_
    have hb := DFunLike.congr_fun hσ b
    rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, AlgEquiv.one_apply] at hb
    simpa only [Set.mem_ofPred_eq, f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X] using sub_eq_zero.mpr hb
  exact Set.infinite_univ (hroot ▸ Polynomial.finite_setOfPred_isRoot hf)

private theorem moved_constant_sheet {Q : Presentation D} {L : Type u} [Field L]
    [PerfectField L] (P : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* P.Ω)
    (r : Aut P.fiber →ₜ* Gal(AlgebraicClosure L / L))
    (hr : OnConstants P l j r) (γ : Aut P.fiber) (hγ : r γ ≠ 1) :
    ∃ (T : CommAlgCat.FiniteEtale.{u} L) (Y : Cover M Q) (x : P.fiber.obj Y),
      Nonempty (Constants l T Y) ∧ γ.asIso.hom.app Y x ≠ x := by
  classical
  have ⟨b, hb⟩ : ∃ b : AlgebraicClosure L, r γ b ≠ b := by
    by_contra! h
    exact hγ (AlgEquiv.ext fun x ↦ (h x).trans (AlgEquiv.one_apply x).symm)
  let J := IntermediateField.adjoin L {b}
  let t : J := ⟨b, IntermediateField.subset_adjoin L _ (Set.mem_singleton b)⟩
  have : Algebra.Etale L J :=
    ⟨Algebra.FormallyEtale.of_isSeparable L J, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let T := CommAlgCat.FiniteEtale.of L J
  obtain ⟨Y, ⟨s⟩⟩ := constants_exist (Q := Q) M l T
  let : Algebra L P.x.test.carrier := (P.x.coeff.comp l).toAlgebra
  let : Algebra L P.Ω := (j.comp (algebraMap L (AlgebraicClosure L))).toAlgebra
  have : IsScalarTower L P.x.test.carrier P.Ω := IsScalarTower.of_algebraMap_eq' hr.1
  obtain ⟨e, he⟩ := s.baseChange P.x
  let i : J →ₐ[L] P.Ω :=
    { toRingHom := j.comp J.val.toRingHom
      commutes' := fun _ ↦ rfl }
  let x : P.fiber.obj Y := (AlgHom.liftEquiv L P.x.test.carrier J P.Ω i).comp e.symm.toAlgHom
  have hx : P.value Y x (s.inc P.x t) = j b := by
    have h := e.symm_apply_eq.mpr (he t).symm
    show (AlgHom.liftEquiv L P.x.test.carrier J P.Ω i) (e.symm (s.inc P.x t)) = j b
    rw [h, AlgHom.liftEquiv_tmul, one_smul]
    rfl
  refine ⟨T, Y, x, ⟨s⟩, fun h ↦ hb (j.injective ?_)⟩
  exact (hr.2 T Y s γ x t b hx).symm.trans ((congrArg (fun z ↦ P.value Y z (s.inc P.x t)) h).trans hx)

end

/-- Both projections are tested on actual coefficient covers with sheets
permuted nontrivially by the same element and its specialization. -/
theorem coefficient_examples :
    ∃ (T : CommAlgCat.FiniteEtale.{u} K) (R : CommAlgCat.FiniteEtale.{u} k)
      (Y : Cover M (Zη D)) (W : Cover M (Zs D))
      (x : p.η.obj Y) (y : p.s.obj W) (γ : Aut p.η),
      Nonempty (Constants (RingHom.id K) T Y) ∧ Nonempty (Constants (RingHom.id k) R W) ∧
      OnConstants (p.pc.over (cToη A)) (RingHom.id K) p.genericEmbedding p.genericProjection ∧
      OnConstants (p.pb.over (barToS D)) (RingHom.id k) p.specialEmbedding p.specialProjection ∧
      γ.asIso.hom.app Y x ≠ x ∧ (p.specialize γ).asIso.hom.app W y ≠ y ∧
      res A (p.genericProjection γ) ≠ 1 := by
  obtain ⟨τ, hτ⟩ := exists_nontrivial_frobenius k
  obtain ⟨σ, hσ⟩ := res_surjective A τ
  obtain ⟨e, he⟩ := localK p
  let γ := e.symm (1, σ)
  have hg : p.genericProjection γ = σ := by
    rw [← he, ContinuousMulEquiv.apply_symm_apply]
  have hres : res A (p.genericProjection γ) ≠ 1 := by rw [hg, hσ]; exact hτ
  have hgeneric : p.genericProjection γ ≠ 1 := fun h ↦ hres (by rw [h, map_one])
  have hspecial : p.specialProjection (p.specialize γ) ≠ 1 := p.coefficient_residue γ ▸ hres
  obtain ⟨T, Y, x, hT, hx⟩ := moved_constant_sheet (p.pc.over (cToη A))
    (RingHom.id K) p.genericEmbedding p.genericProjection p.genericProjection_spec γ hgeneric
  obtain ⟨R, W, y, hR, hy⟩ := moved_constant_sheet (p.pb.over (barToS D))
    (RingHom.id k) p.specialEmbedding p.specialProjection p.specialProjection_spec
    (p.specialize γ) hspecial
  exact ⟨T, R, Y, W, x, y, γ, hT, hR, p.genericProjection_spec, p.specialProjection_spec,
    hx, hy, hres⟩

section

open ValuativeRel in
private theorem embedded_valuation (A : ClosureData D)
    (L : IntermediateField K (AlgebraicClosure K)) [ValuativeRel L] [ValuativeExtension K L] :
    ((NormedField.valuation : Valuation A.C NNReal).comap
      (A.emb.comp L.val.toRingHom)).IsEquiv (valuation L) := by
  let w := (NormedField.valuation : Valuation A.C NNReal).comap (A.emb.comp L.val.toRingHom)
  have h₁ : (w.comap (algebraMap K L)).IsEquiv (valuation K) := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro x
    have he : A.emb (algebraMap K (AlgebraicClosure K) x) = A.inc x :=
      DFunLike.congr_fun A.extendsK x
    have h := ValuativeRel.isEquiv (Valued.v : Valuation K ℤᵐ⁰) (valuation K)
    have hx : L.val (algebraMap K L x) = algebraMap K (AlgebraicClosure K) x :=
      L.val.commutes x
    show ‖A.emb (L.val (algebraMap K L x))‖₊ ≤ 1 ↔ valuation K x ≤ 1
    rw [hx, he, ← NNReal.coe_le_one, coe_nnNorm]
    exact (A.bounded x).trans (Valuation.isEquiv_iff_val_le_one.mp h)
  exact algebraicExtensionValuation_isEquiv h₁ Valuation.HasExtension.val_isEquiv_comap.symm

open ValuativeRel in
private theorem unramified_pair (A : ClosureData D) (n : ℕ) (hn : n ≠ 0) :
    ∃ l : IntermediateField k (AlgebraicClosure k),
      FiniteDimensional k l ∧ Module.finrank k l = n ∧
        FiniteChange.ResidueOf A (unramifiedExtension K (AlgebraicClosure K) n) l := by
  let L := unramifiedExtension K (AlgebraicClosure K) n
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  have : IsUnramified K L := isUnramified_unramifiedExtension
  have hv := embedded_valuation A L
  let ι : 𝒪[L] →+* normedFieldPlus A.C :=
    (A.emb.comp L.val.toRingHom |>.comp (algebraMap 𝒪[L] L)).codRestrict _ fun x ↦ by
      have hx := (Valuation.isEquiv_iff_val_le_one.mp hv).mpr x.property
      exact_mod_cast hx
  have hker (x : 𝒪[L]) : A.red (ι x) = 0 ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    rw [A.kernel, IsLocalRing.mem_maximalIdeal]
    have hx := Valuation.isEquiv_iff_val_lt_one.mp hv (x := (x : L))
    have hnorm : ‖(ι x : A.C)‖ < 1 ↔ valuation L x < 1 := by exact_mod_cast hx
    exact hnorm.trans Valuation.Integer.not_isUnit_iff_valuation_lt_one.symm
  have : IsLocalHom (A.red.comp ι) := ⟨fun x hx ↦ by
    by_contra h
    exact hx.ne_zero ((hker x).mpr h)⟩
  let ρ := IsLocalRing.ResidueField.lift (A.red.comp ι)
  let e : 𝒪[K] ≃+* V := D.w.w.integerEquivAdicCompletionIntegers
  let e₀ := IsLocalRing.ResidueField.mapEquiv e.symm
  let a := (algebraMap 𝓀[K] 𝓀[L]).comp e₀.toRingHom
  let : Algebra k 𝓀[L] := a.toAlgebra
  have hρ (b : 𝒪[L]) : ρ (IsLocalRing.residue _ b) = A.red (ι b) :=
    IsLocalRing.ResidueField.lift_residue_apply _ _
  have hbase (b : V) : ι (algebraMap 𝒪[K] 𝒪[L] (e.symm b)) = A.integers b := by
    apply Subtype.ext
    have h := Valuation.HasExtension.val_algebraMap (vA := valuation L) (e.symm b)
    have he : ((e.symm b : 𝒪[K]) : K) = b :=
      D.w.w.coe_integerEquivAdicCompletionIntegers_symm b
    show A.emb (L.val (↑(algebraMap 𝒪[K] 𝒪[L] (e.symm b)) : L)) = _
    rw [h, he, AlgHom.commutes]
    exact (DFunLike.congr_fun A.extendsK (b : K)).trans (DFunLike.congr_fun A.over b).symm
  let r : 𝓀[L] →ₐ[k] AlgebraicClosure k :=
    { toRingHom := ρ
      commutes' := by
        intro y
        obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
        show ρ (a (IsLocalRing.residue V b)) = _
        rw [RingHom.comp_apply]
        show ρ (algebraMap 𝓀[K] 𝓀[L] (e₀ (IsLocalRing.residue V b))) = _
        rw [IsLocalRing.ResidueField.mapEquiv_apply,
          IsLocalRing.ResidueField.map_residue, ValuativeExtension.residueField_algebraMap_residue,
          hρ]
        show A.red (ι (algebraMap 𝒪[K] 𝒪[L] (e.symm b))) = _
        rw [hbase]
        exact DFunLike.congr_fun A.residue b }
  let l := r.fieldRange
  have hcard : Nat.card l = Nat.card k ^ n := by
    rw [← Nat.card_congr r.equivFieldRange.toEquiv]
    rw [natCard_residueField K L, IsUnramified.inertiaDegree_eq_finrank,
      finrank_unramifiedExtension hn, Nat.card_congr e₀.toEquiv]
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have : Finite l := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (by omega))
  have hdim : FiniteDimensional k l := Module.Finite.of_finite
  refine ⟨l, hdim, Nat.pow_right_injective hq (Module.natCard_eq_pow_finrank.symm.trans hcard), ?_⟩
  intro y
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective b
    exact ⟨x.val, ι x, rfl, (hρ x).symm⟩
  · rintro ⟨x, z, hz, rfl⟩
    have hx : valuation L x ≤ 1 := (Valuation.isEquiv_iff_val_le_one.mp hv).mp (by
      have hz' : ‖(z : A.C)‖ ≤ 1 := z.property
      rw [← hz] at hz'
      show ‖A.emb (x : AlgebraicClosure K)‖₊ ≤ 1
      exact_mod_cast hz')
    let b : 𝒪[L] := ⟨x, hx⟩
    have hb : ι b = z := Subtype.ext hz
    exact ⟨IsLocalRing.residue _ b, (hρ b).trans (congrArg A.red hb)⟩

end

section

private theorem mem_of_finite_field_power {R L : Type*} [Field R] [Finite R]
    [Field L] [Algebra R L] {z : L} (hz : z ^ Nat.card R = z) :
    z ∈ Set.range (algebraMap R L) := by
  let := Fintype.ofFinite R
  let f : Polynomial R := Polynomial.X ^ Fintype.card R - Polynomial.X
  have : Polynomial.IsSplittingField R R f := FiniteField.isSplittingField_sub R R
  have hsplit := Polynomial.IsSplittingField.splits R f
  rw [Algebra.algebraMap_self, Polynomial.map_id] at hsplit
  have hroot : (f.map (algebraMap R L)).IsRoot z := by
    rw [Nat.card_eq_fintype_card] at hz
    simpa only [Polynomial.IsRoot, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] using sub_eq_zero.mpr hz
  exact hsplit.mem_range_of_isRoot (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) hroot

private theorem exists_in_fixingSubgroup {R : Type*} [Field R] [CharZero R]
    (L : IntermediateField R (AlgebraicClosure R)) (hL : L ≠ ⊤) :
    ∃ σ ∈ L.fixingSubgroup, σ ≠ 1 := by
  by_contra! h
  exact hL (IntermediateField.fixingSubgroup_eq_bot_iff.mp
    (le_antisymm (fun _ hσ ↦ Subgroup.mem_bot.mpr (h _ hσ)) bot_le))

private theorem downstairs_galois_nontrivial :
    ∃ σ : GE, σ ≠ 1 := by
  let L := unramifiedExtension E (AlgebraicClosure E) 2
  have hdeg : Module.finrank E L = 2 := finrank_unramifiedExtension (by decide)
  have hproper : (⊥ : IntermediateField E (AlgebraicClosure E)) ≠ ⊤ := by
    intro h
    have hL : L = ⊥ := le_antisymm (h ▸ le_top) bot_le
    rw [hL, IntermediateField.finrank_bot] at hdeg
    omega
  obtain ⟨σ, _, hσ⟩ := exists_in_fixingSubgroup _ hproper
  exact ⟨σ, hσ⟩

private theorem inertia_nontrivial (A : ClosureData D) :
    ∃ σ ∈ inertia A, σ ≠ 1 := by
  let U := TauCeti.maximalUnramifiedExtension K (AlgebraicClosure K)
  have hproper : U ≠ ⊤ := by
    have hπ : (D.w.π : K) ≠ 0 := by
      intro h
      have hv := D.w.uniformizer
      rw [h, map_zero] at hv
      exact WithZero.exp_ne_zero hv.symm
    let π : Kˣ := Units.mk0 (D.w.π : K) hπ
    have hu : IsUniformizer K π :=
      D.w.w.isUniformizer_iff_valued_eq_exp_neg_one.mpr D.w.uniformizer
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) π) zero_lt_two
    intro h
    let x : U := ⟨z, h ▸ IntermediateField.mem_top⟩
    let f : Polynomial U := Polynomial.X ^ 2 - Polynomial.C (algebraMap K U π)
    have hirr : Irreducible f := X_pow_sub_C_irreducible_maximalUnramifiedExtension hu (by decide)
    have hx : f.IsRoot x := by
      apply U.val.injective
      show U.val (Polynomial.eval x f) = U.val 0
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, map_sub, map_pow, AlgHom.commutes, map_zero]
      exact sub_eq_zero.mpr hz
    have hfdeg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
    exact hirr.not_isRoot_of_natDegree_ne_one
      (fun h ↦ (by decide : 2 ≠ 1) (hfdeg.symm.trans h)) hx
  obtain ⟨σ, hσ, hσne⟩ := exists_in_fixingSubgroup U hproper
  refine ⟨σ, ?_, hσne⟩
  show res A σ = 1
  apply AlgEquiv.ext
  intro b
  let J := IntermediateField.adjoin k {b}
  let t : J := ⟨b, IntermediateField.subset_adjoin k _ (Set.mem_singleton b)⟩
  let n := Module.finrank k J
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨l, _, hldeg, hl⟩ := unramified_pair A n hn
  have hcardl : Nat.card l = Nat.card k ^ Module.finrank k l := Module.natCard_eq_pow_finrank
  have hcardJ : Nat.card J = Nat.card k ^ n := Module.natCard_eq_pow_finrank
  have hcard : Nat.card l = Nat.card J := hcardl.trans (hldeg ▸ hcardJ).symm
  let : Finite l := Module.finite_of_finite k
  let : Finite J := Module.finite_of_finite k
  let := Fintype.ofFinite J
  have hb : b ^ Nat.card l = b := by
    rw [hcard, Nat.card_eq_fintype_card]
    show J.val t ^ Fintype.card J = J.val t
    simpa only [map_pow] using congrArg J.val (FiniteField.pow_card t)
  obtain ⟨s, hs⟩ := mem_of_finite_field_power (R := l) hb
  obtain ⟨x, y, hx, hy⟩ := (hl b).mp (hs ▸ s.property)
  have hfix : σ x.val = x.val :=
    IntermediateField.mem_fixingSubgroup_iff _ _ |>.mp hσ _
      (unramifiedExtension_le_maximalUnramifiedExtension K (AlgebraicClosure K) n x.property)
  obtain ⟨z, hz, hz'⟩ := res_spec A σ x y hx
  have hzy : z = y := Subtype.ext (hz.symm.trans ((congrArg A.emb hfix).trans hx))
  rw [hzy, hy] at hz'
  exact hz'.symm

end

/-- Joint test of the diagram. Both factors survive, while a nonidentity
element of the actual generic group specializes to the identity. -/
theorem specialization_examples :
    ∃ (e : Coordinates p) (x : Aut p.pc.fiber) (y z : Aut p.η),
      e.overC x ≠ 1 ∧ e.overBar (p.geometricSpecialize x) = e.overC x ∧
      p.fromBar (p.geometricSpecialize x) = p.specialize (p.fromC x) ∧
      p.fromS (p.specialize (p.fromC x)) ≠ 1 ∧
      y ≠ 1 ∧ p.specialize y = 1 ∧ (e.overK y).1 = 1 ∧
      (e.overK y).2 ∈ inertia A ∧ (e.overK y).2 ≠ 1 ∧
      (e.overSpecial (p.specialize z)).2 ≠ 1 := by
  obtain ⟨e⟩ := localComparison p
  obtain ⟨α, hα⟩ := downstairs_galois_nontrivial (D := D)
  obtain ⟨σ, hσ, hσne⟩ := inertia_nontrivial A
  obtain ⟨τ, hτ⟩ := exists_nontrivial_frobenius k
  obtain ⟨ρ, hρ⟩ := res_surjective A τ
  let x := e.overC.symm α
  let y := e.overK.symm (1, σ)
  let z := e.overK.symm (1, ρ)
  have hx : e.overC x = α := e.overC.apply_symm_apply _
  have hy : e.overK y = (1, σ) := e.overK.apply_symm_apply _
  have hz : e.overK z = (1, ρ) := e.overK.apply_symm_apply _
  have hres : res A σ = 1 := hσ
  have hys : p.specialize y = 1 := e.overSpecial.injective (by
    rw [e.right, hy, hres, map_one]
    rfl)
  refine ⟨e, x, y, z, hx ▸ hα, e.left x, ?_, ?_, ?_, hys, ?_, ?_, ?_, ?_⟩
  · exact (DFunLike.congr_fun (p.specialization_square) x).symm
  · rw [p.specialize_spec]
    intro h
    have hh := congrArg e.overV h
    simp only [e.toIntegral, e.toGeneric, hx, map_one] at hh
    exact hα (congrArg Prod.fst hh)
  · intro h
    have hh := congrArg e.overK h
    rw [hy, map_one] at hh
    exact hσne (congrArg Prod.snd hh)
  · rw [hy]
  · rw [hy]
    exact hσ
  · rw [hy]
    exact hσne
  · rw [e.right, hz, hρ]
    exact hτ

section

open FiniteChange in
private theorem generic_coefficient_maps (A : ClosureData D)
    (L : IntermediateField K (AlgebraicClosure K)) :
    ∃ (i : Map (upstairs A L) (Zη D)) (j : Map (ZC A) (upstairs A L)),
      i.coeff.hom = algebraMap K L ∧ j.coeff.hom = A.emb.comp L.val.toRingHom := by
  let f := A.emb.comp L.val.toRingHom
  have hcomp (x : K) : f (algebraMap K L x) = A.inc x :=
    (congrArg A.emb (L.val.commutes x)).trans (DFunLike.congr_fun A.extendsK x)
  let i : Change (generic D) (upstairs A L).base :=
    { hom := algebraMap K L
      cont := continuous_induced_rng.mpr (by
        show Continuous (fun x : K ↦ f (algebraMap K L x))
        rw [show (fun x : K ↦ f (algebraMap K L x)) = A.inc from funext hcomp]
        exact A.topology.continuous)
      bounded := fun (x : K) hx ↦
        show ‖f (algebraMap K L x)‖ ≤ 1 from (hcomp x).symm ▸ (A.bounded x).mpr hx
      comm := rfl }
  let j : Change (upstairs A L).base (geometric A) :=
    { hom := f
      cont := continuous_induced_dom
      bounded := fun _ hx ↦ hx
      comm := RingHom.ext fun x ↦ hcomp x }
  exact ⟨⟨i, le_rfl⟩, ⟨j, le_rfl⟩, rfl, rfl⟩

open FiniteChange in
private theorem special_coefficient_maps (l : IntermediateField k (AlgebraicClosure k)) :
    ∃ (r : Map (residueUpstairs l) (Zs D)) (s : Map (Zbar D) (residueUpstairs l)),
      r.coeff.hom = algebraMap k l ∧ s.coeff.hom = l.val.toRingHom := by
  let r : Change (special D) (residueUpstairs l).base :=
    ⟨algebraMap k l, continuous_bot, fun _ _ ↦ trivial, rfl⟩
  let s : Change (residueUpstairs l).base (geometricSpecial D) :=
    ⟨l.val.toRingHom, continuous_bot, fun _ _ ↦ trivial, RingHom.ext fun _ ↦ l.val.commutes _⟩
  exact ⟨⟨r, le_rfl⟩, ⟨s, le_rfl⟩, rfl, rfl⟩

end

open FiniteChange in
/-- An unramified quadratic extension tests both finite changes with
nontrivial degrees and the actual inclusions into C and the geometric residue field. -/
theorem finite_examples (A : ClosureData D) :
    ∃ (L : IntermediateField K (AlgebraicClosure K))
      (l : IntermediateField k (AlgebraicClosure k))
      (i : Map (upstairs A L) (Zη D)) (j : Map (ZC A) (upstairs A L))
      (r : Map (residueUpstairs l) (Zs D)) (s : Map (Zbar D) (residueUpstairs l)),
      FiniteDimensional K L ∧ FiniteDimensional k l ∧ ResidueOf A L l ∧
      Module.finrank K L = 2 ∧ Module.finrank k l = 2 ∧
      i.coeff.hom = algebraMap K L ∧ j.coeff.hom = A.emb.comp L.val.toRingHom ∧
      r.coeff.hom = algebraMap k l ∧ s.coeff.hom = l.val.toRingHom := by
  let L := unramifiedExtension K (AlgebraicClosure K) 2
  obtain ⟨l, hl, hldeg, hred⟩ := unramified_pair A 2 (by decide)
  obtain ⟨i, j, hi, hj⟩ := generic_coefficient_maps A L
  obtain ⟨r, s, hr, hs⟩ := special_coefficient_maps l
  exact ⟨L, l, i, j, r, s, inferInstance, hl, hred, finrank_unramifiedExtension (by decide),
    hldeg, hi, hj, hr, hs⟩

section

private theorem rational_action_two {g : Ground ℚ ℚ} {c : CoherentGenerators g} {M : IntegralModel c}
    (v : HeightOneSpectrum (𝓞 ℚ)) (hπ : c.pi v = 2)
    (hφ : (M.idealHom (primeIdeal v)).toPowerSeries = 2 * PowerSeries.X - PowerSeries.X ^ 2) :
    (M.action.act 2).toPowerSeries = 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
  have hσ : g.sigma (primeIdeal v) = 1 := Subsingleton.elim _ _
  have htwist : (idealLog c).map (g.sigma (primeIdeal v)).toRingHom = idealLog c := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, hσ]
    rfl
  have hisog : isogenySeries c (primeIdeal v) = scalarSeries c 2 := by
    have hp := congrArg Prod.fst (primePairProduct_eq c (primeIdeal v) [v] (by simp only
      [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]))
    have hprin : idealPrincipalizer c (primeIdeal v) = c.pi v := by
      show idealPrincipalizer c (primeIdeal v) = _
      have he : c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) 1 =
          idealPrincipalizer c (primeIdeal v) := hp
      rw [map_one, mul_one] at he
      exact he.symm
    have hl : ((idealPrincipalizer c (primeIdeal v) : 𝓞 ℚ) : ℚ) =
        algebraMap (𝓞 ℚ) ℚ 2 := by rw [hprin, hπ]
    rw [isogenySeries, scalarSeries]
    dsimp only
    rw [hl]
    congr 1
    exact PowerSeries.substInvOfIsUnit_congr htwist _ _
  apply PowerSeries.map_injective _ RingOfIntegers.coe_injective
  rw [M.action_map, ← hisog, ← M.idealHom_map, hφ]

private theorem rational_two_uniformizer (g : Ground ℚ ℚ) (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v) (hπ : c.pi v = 2) :
    Irreducible (2 : v.adicCompletionIntegers ℚ) ∧ (2 : 𝓞 ℚ) ∈ v.asIdeal := by
  have hprime : Irreducible (2 : v.adicCompletionIntegers ℚ) := by
    have h := primeGenerator_uniformizer (v := v) (w := v) c s.liesOver
    simpa only [hπ, map_ofNat] using h
  refine ⟨hprime, ?_⟩
  by_contra hn
  have hunit : IsUnit ((2 : ℕ) : v.adicCompletionIntegers ℚ) :=
    (v.isUnit_natCast_adicCompletionIntegers_iff 2).mpr hn
  exact hprime.not_isUnit hunit

private theorem rational_place (g : Ground ℚ ℚ) (c : CoherentGenerators g)
    (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v)
    (hπ : c.pi v = 2) (hv : v.asIdeal.absNorm = 2) :
    ∃ D : Place g, D.w.p = 2 ∧ D.q = 2 ∧ D.π = 2 ∧
      (2 : IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers ℚ)) = 0 := by
  obtain ⟨hprime, habove⟩ := rational_two_uniformizer g c v s hπ
  have hval := v.valued_algebraMap_eq_exp_neg_one_of_irreducible hprime
  let w : ChartPlace ℚ := ⟨v, 2, Nat.prime_two, habove, 2, by exact hval⟩
  have hc : s.intMap (2 : v.adicCompletionIntegers ℚ) = 2 := map_ofNat s.intMap 2
  let D : Place g := ⟨v, w, s, 2, hprime, hc⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) 2 :=
    v.charP_residueField_adicCompletionIntegers 2 habove
  have hz : (2 : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 :=
    CharP.cast_eq_zero _ 2
  refine ⟨D, rfl, ?_, rfl, ?_⟩
  · exact hv
  · exact hz

private theorem rational_scalar (g : Ground ℚ ℚ) (D : Place g) (hπ : D.π = 2) :
    ∃ a : (D.v.adicCompletion ℚ)ˣ,
      (a : D.v.adicCompletion ℚ) = D.π ∧ a ∈ D.denseScalars ∧ a ∉ D.units := by
  let b : ℚˣ := Units.mk0 2 (by norm_num)
  let a := Units.map (algebraMap ℚ (D.v.adicCompletion ℚ)).toMonoidHom b
  have ha : (a : D.v.adicCompletion ℚ) = D.π := by
    rw [hπ]
    show algebraMap ℚ (D.v.adicCompletion ℚ) 2 =
      (D.v.adicCompletionIntegers ℚ).subtype 2
    rw [map_ofNat, map_ofNat]
  have hd : a ∈ D.denseScalars := by
    rw [Place.denseScalars]
    refine ⟨b, Units.ext ?_⟩
    simp only [a, Units.coe_map, b, Units.val_mk0]
    exact congrArg (fun f : ℚ →+* D.v.adicCompletion ℚ ↦ f 2) (Subsingleton.elim _ _)
  refine ⟨a, ha, hd, ?_⟩
  rintro ⟨t, ht⟩
  have he : (↑t : D.v.adicCompletionIntegers ℚ) = D.π :=
    Subtype.ext ((congrArg Units.val ht).trans ha)
  exact D.prime.not_isUnit (he ▸ t.isUnit)

private theorem pseudoUniformizer_sq_ne {R : Type*} [CommRing R] [Nontrivial R]
    [TopologicalSpace R] [T2Space R] {t : R} (ht : Huber.IsPseudoUniformizer t) : t ^ 2 ≠ t := by
  intro h
  have ht₁ : t = 1 := ht.isUnit.mul_left_cancel (by simpa only [pow_two, mul_one] using h)
  have hlim : Filter.Tendsto (fun _ : ℕ ↦ (1 : R)) Filter.atTop (nhds 0) := by
    simpa only [IsTopologicallyNilpotent, ht₁, one_pow] using ht.isTopologicallyNilpotent
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end

/-- Paper: Complete IV.1.6, pp. 390–394. A joint rational instance at 2
with a standard parameter, nonconstant scalar series and distinct geometric
and inertia elements. The same coefficients and points are used throughout. -/
theorem jointLocalCompletion :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (D : Place g) (A : ClosureData D) (p : Points M A) (e : Coordinates p)
      (T : TowerParameter D.w M) (a : (D.v.adicCompletion ℚ)ˣ)
      (γ : Aut p.pc.fiber) (δ : Aut p.η),
      D.w.p = 2 ∧ D.q = 2 ∧ (a : D.v.adicCompletion ℚ) = D.π ∧
      a ∈ D.denseScalars ∧ a ∉ D.units ∧
      Extends D M (completedAction D M) ∧ series D M 0 ≠ series D M 1 ∧
      (series D M D.π).map (IsLocalRing.residue _) = PowerSeries.X ^ D.q ∧
      FrobeniusParameter (D := D) T ∧
      MainBase (integral D) ∧ MainBase (generic D) ∧ MainBase (geometric A) ∧
      Translates D a p.pb.x.toIntegralLocalTest (translate D a p.pb.x.toIntegralLocalTest).pt ∧
      Band (D := D) T 2 p.pb.x.toIntegralLocalTest ∧
      T.root p.pb.x.toIntegralLocalTest 0 ≠ 0 ∧
      T.root (translate D a p.pb.x.toIntegralLocalTest) 0 ≠ T.root p.pb.x.toIntegralLocalTest 0 ∧
      IsUnit (p.pc.x.toV D.w.π) ∧ p.pb.x.toV D.w.π = 0 ∧
      IsResidueAction A (res A) ∧ e.overC γ ≠ 1 ∧
      δ ≠ 1 ∧ p.specialize δ = 1 := by
  obtain ⟨g, c, v, s, M, hc, hv, hφ, _⟩ := rationalLocalExample
  have hπ : c.pi v = 2 := by rw [hc, hv, Nat.cast_ofNat]
  have htwo := rational_action_two v hπ hφ
  obtain ⟨D, hp, hq, hπ, hchar⟩ := rational_place g c v s hπ hv
  obtain ⟨a, ha, hd, hu⟩ := rational_scalar g D hπ
  obtain ⟨A⟩ := closureData_nonempty D
  obtain ⟨p⟩ := points_nonempty M A
  obtain ⟨e, γ, δ, _, hγ, _, _, _, hδ, hδs, _⟩ := specialization_examples p
  have hseries : (series D M D.π).map (IsLocalRing.residue _) = PowerSeries.X ^ D.q := by
    have hext := (completedAction_spec D M).1 (2 : 𝓞 ℚ)
    have he : series D M 2 = localDiscMap D.w.w (M.action.act 2).toPowerSeries := by
      simpa only [map_ofNat, series] using hext
    rw [hπ, he, htwo, hq]
    simp only [localDiscMap, map_sub, map_mul, map_pow, PowerSeries.map_X, map_ofNat]
    have h2 : (2 : PowerSeries (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers ℚ))) = 0 :=
      ((map_ofNat PowerSeries.C 2).symm.trans (congrArg PowerSeries.C hchar)).trans (map_zero _)
    rw [h2, zero_mul, zero_sub]
    have hneg : -(1 : IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers ℚ)) = 1 :=
      neg_eq_iff_add_eq_zero.mpr (one_add_one_eq_two.trans hchar)
    rw [← neg_one_mul, ← map_one PowerSeries.C, ← map_neg, hneg, map_one, one_mul]
  obtain ⟨T, hT⟩ := frobeniusParameter_exists hseries
  have hzero : p.pb.x.toV D.w.π = 0 :=
    (special_iff p.pb.x.toIntegralLocalTest).mp ⟨(barToS D).onTest p.pb.x, rfl⟩
  have hinv : IsUnit (p.pc.x.toV D.w.π) :=
    (generic_iff p.pc.x.toIntegralLocalTest).mp ⟨(cToη A).onTest p.pc.x, rfl⟩
  have hband := ((band_limit T p.pb.x.toIntegralLocalTest).mpr hzero) 2 (by decide)
  have ht := p.pb.x.puncture T
  have : Nontrivial p.pb.x.test.carrier := (algebraMap p.pb.x.test.carrier p.pb.Ω).domain_nontrivial
  have hmove : T.root (translate D a p.pb.x.toIntegralLocalTest) 0 ≠
      T.root p.pb.x.toIntegralLocalTest 0 := by
    intro he
    have hh := (hT a ha p.pb.x.toIntegralLocalTest 0).symm.trans he
    rw [hq] at hh
    exact pseudoUniformizer_sq_ne ht hh
  have h01 : series D M 0 ≠ series D M 1 := by
    let : Algebra (D.v.adicCompletionIntegers ℚ) (D.w.w.adicCompletionIntegers ℚ) :=
      D.loc.intMap.toAlgebra
    simpa only [series, (completedAction D M).act_zero, (completedAction D M).act_one,
      FormalGroupHom.id_toPowerSeries] using
      (Ne.symm (PowerSeries.X_ne_zero (R := D.w.w.adicCompletionIntegers ℚ)))
  exact ⟨g, c, M, D, A, p, e, T, a, γ, δ, hp, hq, ha, hd, hu, completedAction_spec D M,
    h01, hseries, hT, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨A, rfl⟩),
    translate_spec D a _, hband, ht.isUnit.ne_zero, hmove, hinv, hzero, res_spec A, hγ, hδ, hδs⟩


end Masullo.PartIV.Chapter1.LocalCompletion
