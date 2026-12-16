module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
import Masullo.PartIV.Chapter1.LocalCompletionRestriction_Imports

/-! Complete IV.1.6 (2026-12-13), restriction, density and germs (pp. 391–394). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V

/-- Maps of presentations, in the geometric direction. -/
structure Map (P Q : Presentation D) where
  coeff : Change Q.base P.base
  le : P.scalars ≤ Q.scalars

variable {P Q : Presentation D} (i : Map P Q)

/-- Forget the extra coefficients without changing the division coordinates. -/
@[expose] def Map.onTest (U : X M P.base) : X M Q.base where
  toIntegralLocalTest := U.toIntegralLocalTest
  coeff := U.coeff.comp i.coeff.hom
  cont := U.cont.comp i.coeff.cont
  bounded b h := U.bounded _ (i.coeff.bounded b h)
  comm := (congrArg U.coeff.comp i.coeff.comm).trans U.comm

/-- The same scalar and underlying affinoid morphism after restriction. -/
@[expose] def Map.onArrow {U W : X M P.base} (f : Arrow P U W) :
    Arrow Q (i.onTest U) (i.onTest W) where
  a := f.a
  allowed := i.le f.allowed
  φ := f.φ
  coeff := congrArg (fun t ↦ t.comp i.coeff.hom) f.coeff
  point := f.point

/-- Restriction on the actual section algebras and all their transition maps. -/
@[expose] def Map.family (Y : Cover M Q) : Family M P where
  alg U := Y.alg (i.onTest U)
  pull f := Y.pull (i.onArrow f)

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

section

variable [CompactSpace D.units] {B : Base D} (U : X M B)

private theorem orbit_coord_congr {W W' : IntegralLocalTest M D.w.w} (h : W = W') (n : ℕ+) :
    HEq (W.pt.coord n) (W'.pt.coord n) := by
  cases h
  rfl

private def orbitArrow (G : Subgroup Eˣ) (a : D.units) (ha : a.val ∈ G) :
    Arrow ⟨B, G⟩ (orbitTest U) (orbitTest U) where
  a := a.val
  allowed := ha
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

private def orbitStable (J : Subgroup Eˣ) : Stable ⟨B, J⟩ (orbitTest U) where
  group := D.units.comap J.subtype
  isOpen := D.density.2.2.1.preimage continuous_subtypeVal
  act a := orbitArrow U J ⟨a.val.val, a.property⟩ a.val.property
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
    let G := D.units.comap J.subtype
    let i : G → D.units := fun a ↦ ⟨a.val.val, a.property⟩
    have hi : Continuous i := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((f : C(D.units, U.test.carrier)).continuous.comp
        (((continuous_subtypeVal.comp (hi.comp continuous_fst)).mul
          (continuous_subtypeVal.comp continuous_snd)).subtype_mk _))

end

section

variable {U W : X M Q.base} (Y : Cover M Q)

private theorem pull_smul (f : Arrow Q U W) (r : U.test.carrier) (x : (Y.alg U).obj) :
    Y.pull f (r • x) = f.φ.toRingHom r • Y.pull f x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  rw [← he, ← he, ← map_smul]
  calc
    _ = e ((r • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] x) :=
      congrArg e (TensorProduct.tmul_smul _ _ _)
    _ = _ := by rw [Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

private theorem pull_induction (f : Arrow Q U W) {p : (Y.alg W).obj → Prop}
    (ha : ∀ x y, p x → p y → p (x + y))
    (ht : ∀ (r : W.test.carrier) x, p (r • Y.pull f x)) (z : (Y.alg W).obj) : p z := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul r x =>
    have h := ht r x
    rwa [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

private theorem pull_continuous (f : Arrow Q U W) :
    let := moduleTopology U.test.carrier (Y.alg U).obj
    let := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (Y.pull f) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  let l : (Y.alg U).obj →ₛₗ[f.φ.toRingHom] (Y.alg W).obj :=
    ⟨(Y.pull f).toAddMonoidHom, pull_smul Y f⟩
  exact IsModuleTopology.continuous_of_linearMapₛₗ f.φ.continuous_toRingHom l

private theorem pull_vary {L : Type u} [TopologicalSpace L] (f : L → Arrow Q U W)
    (hφ : ∀ b : C(L, U.test.carrier), Continuous (fun a ↦ (f a).φ.toRingHom (b a)))
    (hc : ∀ x, letI := moduleTopology W.test.carrier (Y.alg W).obj
      Continuous (fun a ↦ Y.pull (f a) x)) (z : L → (Y.alg U).obj)
    (hz : letI := moduleTopology U.test.carrier (Y.alg U).obj
          Continuous z) :
    let := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a ↦ Y.pull (f a) (z a)) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  have : Module.FinitePresentation U.test.carrier (Y.alg U).obj :=
    .of_finite_of_finitePresentation _ _
  have : Module.Projective U.test.carrier (Y.alg U).obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, p, j, _, _, hj⟩ := Module.Finite.exists_comp_eq_id_of_projective U.test.carrier (Y.alg U).obj
  let b (i : Fin n) : C(L, U.test.carrier) := ⟨fun a ↦ j (z a) i,
    (continuous_apply i).comp ((IsModuleTopology.continuous_of_linearMap j).comp hz)⟩
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    (hφ (b i)).smul (hc (p (Pi.single i 1)))).congr fun a ↦ ?_
  have he : ∑ i, b i a • Pi.single i (1 : U.test.carrier) = j (z a) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply, b]
  calc
    _ = Y.pull (f a) (p (∑ i, b i a • Pi.single i (1 : U.test.carrier))) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, pull_smul]; rfl
    _ = _ := by rw [he]; exact congrArg (Y.pull (f a)) (LinearMap.congr_fun hj (z a))

end

section

open Filter Huber
open scoped Pointwise

variable {L : Type u} [TopologicalSpace L] {U W : X M Q.base}

/-- Pointwise continuity of a family of bounded maps implies joint continuity.
Near any parameter one small unit works for the entire neighbourhood. -/
private theorem vary_test {R : Type u} [CommRing R] {S T : UniformTateTest R}
    (f : L → (S ⟶ T)) (hf : ∀ b, Continuous (fun a ↦ (f a).toRingHom b))
    (x : L → S.carrier) (hx : Continuous x) :
    Continuous (fun a ↦ (f a).toRingHom (x a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hd : Tendsto (fun b ↦ (f b).toRingHom (x b - x a)) (nhds a) (nhds 0) := by
    intro s hs
    rw [Filter.mem_map]
    obtain ⟨V', hv, hm⟩ := isBounded_iff.mp
      (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) s hs
    obtain ⟨t, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
    have ht := hu.isUnit
    have hn := hu.isTopologicallyNilpotent
    obtain ⟨V'', hsub, ho, h0⟩ := mem_nhds_iff.mp hv
    obtain ⟨n, hn'⟩ := ((hn.map (f a).continuous_toRingHom).eventually_mem
      (ho.mem_nhds h0)).exists
    have hn'' : (f a).toRingHom (t ^ n) ∈ V'' := by rw [map_pow]; exact hn'
    have hz : (0 : S.carrier) ∈ (ht.unit ^ n) • (S.plus : Set S.carrier) :=
      ⟨0, S.plus.zero_mem, smul_zero _⟩
    have hlim := (hx.sub (continuous_const (y := x a))).tendsto a
    simp only [Pi.sub_apply, sub_self] at hlim
    filter_upwards [(hf _).continuousAt.preimage_mem_nhds (ho.mem_nhds hn''),
      hlim.eventually_mem ((S.isOpen_plus.smul _).mem_nhds hz)] with b hb hb'
    obtain ⟨y, hy, he⟩ := hb'
    have he' : t ^ n * y = x b - x a := he
    rw [Set.mem_preimage]
    rw [← he', map_mul]
    exact hm (Set.mul_mem_mul (hsub hb) (T.le_powerBounded ((f b).map_mem_plus _ hy)))
  have h := hd.add ((hf (x a)).tendsto a)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun b ↦ by rw [map_sub, sub_add_cancel])

private theorem point_one (W : X M Q.base) :
    (translate D 1 W.toIntegralLocalTest).pt = W.pt := by
  obtain ⟨f, ha, hφ⟩ := (arrow_laws (Q := Q) W).1
  have he := f.point.symm
  rw [ha, hφ, PuncturedTowerPoint.map_id] at he
  exact he

variable [CompactSpace L] [T2Space L]

private def constantHom (T : UniformTateTest (𝓞 H)) (L : Type u)
    [TopologicalSpace L] [CompactSpace L] [T2Space L] : T ⟶ sectionTest T L where
  toRingHom := ContinuousMap.C
  continuous_toRingHom := ContinuousMap.continuous_const'
  map_mem_plus _ h _ := h
  commutes := rfl

private def constantTest (W : X M Q.base) (L : Type u)
    [TopologicalSpace L] [CompactSpace L] [T2Space L] : X M Q.base where
  test := sectionTest W.test L
  pt := W.pt.map (constantHom W.test L)
  toV := ContinuousMap.C.comp W.toV
  continuous_toV := ContinuousMap.continuous_const'.comp W.continuous_toV
  map_plus b _ := W.map_plus b
  commutes := congrArg (RingHom.comp (ContinuousMap.C : W.test.carrier →+* C(L, W.test.carrier))) W.commutes
  coeff := ContinuousMap.C.comp W.coeff
  cont := ContinuousMap.continuous_const'.comp W.cont
  bounded b hb _ := W.bounded b hb
  comm := congrArg (RingHom.comp (ContinuousMap.C : W.test.carrier →+* C(L, W.test.carrier))) W.comm

private def sectionArrow (W : X M Q.base) (a : L) : Arrow Q (constantTest (Q := Q) W L) W where
  a := 1
  allowed := Q.scalars.one_mem
  φ := ⟨sectionEval W.test a,
    (show Continuous (fun f : C(L, W.test.carrier) ↦ f a) from continuous_eval_const a), fun _ h ↦ h a, rfl⟩
  coeff := rfl
  point := (point_one (Q := Q) W).symm

private def bundleArrow (f : L → Arrow Q U W) (h : ∀ a, (f a).a = 1)
    (hf : ∀ b, Continuous (fun a ↦ (f a).φ.toRingHom b)) :
    Arrow Q U (constantTest (Q := Q) W L) where
  a := 1
  allowed := Q.scalars.one_mem
  φ :=
    { toRingHom :=
        { toFun := fun b ↦ (⟨_, hf b⟩ : C(L, W.test.carrier))
          map_zero' := ContinuousMap.ext fun a ↦ map_zero (f a).φ.toRingHom
          map_one' := ContinuousMap.ext fun a ↦ map_one (f a).φ.toRingHom
          map_add' := fun x y ↦ ContinuousMap.ext fun a ↦ map_add (f a).φ.toRingHom x y
          map_mul' := fun x y ↦ ContinuousMap.ext fun a ↦ map_mul (f a).φ.toRingHom x y }
      continuous_toRingHom := ContinuousMap.continuous_of_continuous_uncurry _
        (vary_test (fun p : U.test.carrier × L ↦ (f p.2).φ)
          (fun b ↦ (hf b).comp continuous_snd) Prod.fst continuous_fst)
      map_mem_plus := fun b hb a ↦ (f a).φ.map_mem_plus b hb
      commutes := RingHom.ext fun b ↦ ContinuousMap.ext fun a ↦ RingHom.congr_fun (f a).φ.commutes b }
  coeff := RingHom.ext fun b ↦ ContinuousMap.ext fun a ↦ RingHom.congr_fun (f a).coeff b
  point := by
    rw [point_one (Q := Q)]
    apply PuncturedTowerPoint.ext
    funext n
    apply ContinuousMap.ext
    intro a
    have hp := (f a).point
    rw [h a, point_one (Q := Q)] at hp
    exact congrArg (fun p ↦ p.coord n) hp

end

section

variable {L : Type u} [TopologicalSpace L] {U W : X M Q.base} (Y : Cover M Q)

private theorem section_continuous [CompactSpace L] [T2Space L]
    (z : (Y.alg (constantTest (Q := Q) W L)).obj) :
    letI := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a : L ↦ Y.pull (sectionArrow W a) z) := by
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  let j : Arrow Q W (constantTest (Q := Q) W L) :=
    ⟨1, Q.scalars.one_mem, constantHom W.test L, rfl, (point_one (Q := Q) _).symm⟩
  refine pull_induction Y j (p := fun x ↦ Continuous (fun a : L ↦
    Y.pull (sectionArrow W a) x)) ?_ ?_ z
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro b x
    obtain ⟨e, he, hφ⟩ := (arrow_laws (Q := Q) W).1
    refine ((b : C(L, W.test.carrier)).continuous.smul (continuous_const (y := x))).congr fun a ↦ ?_
    have h := Y.descent.composition j (sectionArrow W a) e (he.trans (one_mul _).symm) hφ
    rw [Y.descent.identity e he hφ] at h
    rw [pull_smul]
    exact congrArg (fun y ↦ sectionEval W.test a b • y) (RingHom.congr_fun h x)

private theorem unit_label_continuous [T2Space L] [CompactlyCoherentSpace L]
    (f : L → Arrow Q U W) (h : ∀ a, (f a).a = 1)
    (hf : ∀ b, Continuous (fun a ↦ (f a).φ.toRingHom b)) (x : (Y.alg U).obj) :
    letI := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a ↦ Y.pull (f a) x) := by
  let := moduleTopology W.test.carrier (Y.alg W).obj
  apply CompactlyCoherentSpace.isCoherentWith.continuous_iff.mpr
  intro s hs
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  apply continuousOn_iff_continuous_domRestrict.mpr
  let j := bundleArrow (fun a : s ↦ f a.val) (fun a ↦ h _) (fun b ↦ (hf b).comp continuous_subtypeVal)
  refine (section_continuous Y (Y.pull j x)).congr fun a ↦ ?_
  exact (RingHom.congr_fun (Y.descent.composition j (sectionArrow W a)
    (f a.val) ((h _).trans (one_mul _).symm) rfl) x).symm

end

section

variable [CompactSpace D.units]

private def orbitOrigin {Q : Presentation D} (U : X M Q.base) :
    Arrow Q (orbitTest U) U :=
  ⟨1, Q.scalars.one_mem, orbitEval U.test 1, rfl, rfl⟩

/-- Move a unit factor of the scalar to the stable orbit test. -/
private theorem orbit_factor {U W : X M Q.base} (f : Arrow Q U W)
    (a : (orbitStable U Q.scalars).group) :
    ∃ v : Arrow Q (orbitTest U) W, v.a = a.val.val⁻¹ * f.a ∧
      v.φ = ((orbitStable U Q.scalars).act a⁻¹).φ ≫ (orbitOrigin (Q := Q) U).φ ≫ f.φ ∧
      ∀ Y : Cover M Q, (Y.pull f).comp (Y.pull (orbitOrigin U)) =
        (Y.pull v).comp (Y.pull ((orbitStable U Q.scalars).act a)) := by
  let S := orbitStable U Q.scalars
  let e := orbitOrigin (Q := Q) U
  obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Q) _).2 e f
  obtain ⟨v, hv, hv'⟩ := (arrow_laws (Q := Q) _).2 (S.act a⁻¹) j
  have hv1 : v.a = a.val.val⁻¹ * f.a := by
    rw [hv, S.scalar, hj]
    exact congrArg ((a.val.val)⁻¹ * ·) (one_mul f.a)
  refine ⟨v, hv1, hv'.trans (congrArg ((S.act a⁻¹).φ ≫ ·) hj'), fun Y ↦ ?_⟩
  rw [← Y.descent.composition e f j hj hj']
  apply Y.descent.composition
  · rw [hj, S.scalar, hv1, mul_inv_cancel_left]
    exact one_mul _
  · rw [hv', ← Category.assoc, ← S.mul, mul_inv_cancel, S.one, Category.id_comp]

end

section

variable {L : Type u} [TopologicalSpace L] [T2Space L] [CompactlyCoherentSpace L]
    {U W : X M Q.base}

/-- Descent is continuous on every continuous family of unit-labelled arrows. -/
private theorem continuous_unit_arrows (Y : Cover M Q) (f : L → Arrow Q U W)
    (hu : ∀ a, (f a).a ∈ D.units) (ha : Continuous (fun a ↦ (f a).a))
    (hf : ∀ b, Continuous (fun a ↦ (f a).φ.toRingHom b)) (x : (Y.alg U).obj) :
    letI := moduleTopology W.test.carrier (Y.alg W).obj
    Continuous (fun a ↦ Y.pull (f a) x) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let S := orbitStable U Q.scalars
  let t : L → S.group := fun a ↦ ⟨⟨(f a).a, (f a).allowed⟩, hu a⟩
  have ht : Continuous t := (ha.subtype_mk _).subtype_mk _
  have hti : Continuous (fun a ↦ (t a)⁻¹) := (ha.inv.subtype_mk _).subtype_mk _
  let e := orbitOrigin (Q := Q) U
  choose v hv hv' hc using fun a ↦ orbit_factor (f a) (t a)
  have hv1 (a) : (v a).a = 1 := (hv a).trans (inv_mul_cancel _)
  have hvφ (b) : Continuous (fun a ↦ (v a).φ.toRingHom b) := by
    simp only [hv']
    exact vary_test (fun a ↦ (f a).φ) hf _
      (e.φ.continuous_toRingHom.comp ((S.continuous b).comp hti))
  let := moduleTopology W.test.carrier (Y.alg W).obj
  have := IsModuleTopology.toContinuousAdd W.test.carrier (Y.alg W).obj
  refine pull_induction Y e (p := fun y ↦ Continuous (fun a ↦ Y.pull (f a) y)) ?_ ?_ x
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro r z
    let := moduleTopology (orbitTest U).test.carrier (Y.alg (orbitTest U)).obj
    have hz := (Y.descent.continuous _ S z).comp ht
    have h := pull_vary Y v (fun b ↦ vary_test (fun a ↦ (v a).φ) hvφ b b.continuous)
      (unit_label_continuous Y v hv1 hvφ) _ hz
    refine ((hf r).smul h).congr fun a ↦ ?_
    rw [pull_smul]
    exact congrArg ((f a).φ.toRingHom r • ·) (RingHom.congr_fun (hc a Y) z).symm

end

section

private theorem restrict_action (Y : Cover M Q) (U : X M P.base) (S : Stable P U)
    (x : (Y.alg (i.onTest U)).obj) :
    letI := moduleTopology (i.onTest U).test.carrier (Y.alg (i.onTest U)).obj
    Continuous (fun a ↦ Y.pull (i.onArrow (S.act a)) x) := by
  let := moduleTopology (i.onTest U).test.carrier (Y.alg (i.onTest U)).obj
  have ht : Continuous (fun a : S.group ↦ (S.act a).a) := by
    simp only [S.scalar]
    exact continuous_subtypeVal.comp continuous_subtypeVal
  let L := (fun a : S.group ↦ (S.act a).a) ⁻¹' (D.units : Set Eˣ)
  have hopen : IsOpen L := D.density.2.2.1.preimage ht
  have h1 : (1 : S.group) ∈ L := by
    rw [Set.mem_preimage, S.scalar]
    exact D.units.one_mem
  have : FirstCountableTopology E := by
    have : Countable (WithZero (Multiplicative ℤ)) :=
      inferInstanceAs (Countable (Option ℤ))
    have : Countable (Valued.v (R := E)).ValueGroup₀ˣ :=
      Function.Injective.countable
        ((MonoidWithZeroHom.ValueGroup₀.embedding_injective
          (f := (Valued.v (R := E) : E →*₀ WithZero (Multiplicative ℤ)))).comp Units.val_injective)
    have := (Valued.hasBasis_nhds_zero E _).isCountablyGenerated
    constructor
    intro x
    rw [← nhds_translation_add_neg x]
    infer_instance
  have : FirstCountableTopology Eˣ :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.firstCountableTopology
  have near (y : (Y.alg (i.onTest U)).obj) :
      ContinuousAt (fun a ↦ Y.pull (i.onArrow (S.act a)) y) 1 := by
    refine ContinuousOn.continuousAt (s := L) ?_ (hopen.mem_nhds h1)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_unit_arrows Y (fun a : L ↦ i.onArrow (S.act a.val)) (fun a ↦ a.property)
      (ht.comp continuous_subtypeVal) (fun b ↦ (S.continuous b).comp continuous_subtypeVal) y
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : Continuous (fun b : S.group ↦ a⁻¹ * b) :=
    ((continuous_const (y := a.val.val⁻¹)).mul
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _ |>.subtype_mk _
  have h := near (Y.pull (i.onArrow (S.act a)) x)
  rw [← inv_mul_cancel a] at h
  refine (h.comp (hc.continuousAt (x := a))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun b ↦ ?_)
  have he := Y.descent.composition (i.onArrow (S.act a)) (i.onArrow (S.act (a⁻¹ * b)))
    (i.onArrow (S.act b))
    (by
      simp only [Map.onArrow, S.scalar]
      exact congrArg (fun t : S.group ↦ t.val.val) (mul_inv_cancel_left a b).symm)
    (by
      have he := S.mul a (a⁻¹ * b)
      rw [mul_inv_cancel_left] at he
      exact he)
  exact RingHom.congr_fun he x

end

/-- Restricting the finite algebras preserves base change and continuous descent. -/
theorem Map.descent (Y : Cover M Q) : (i.family Y).Descent := by
  exact
    { cartesian := fun f ↦ Y.descent.cartesian (i.onArrow f)
      identity := fun f ↦ Y.descent.identity (i.onArrow f)
      composition := fun f h j ↦ Y.descent.composition (i.onArrow f) (i.onArrow h) (i.onArrow j)
      continuous := restrict_action i Y }

/-- Paper: Complete IV.1.6.2–4, pp. 391–393. Restriction of covers along
a change of coefficients or inclusion of acting groups. -/
@[expose] def Map.restrict (M : IntegralModel c) : Cover M Q ⥤ Cover M P where
  obj Y := ⟨i.family Y, i.descent Y⟩
  map f := ⟨fun U ↦ f.app (i.onTest U), fun a x ↦ f.natural (i.onArrow a) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete IV.1.6.2, p. 391. Inclusion of the dense subgroup. -/
@[expose] def denseMap (B : Base D) : Map (Zv B) ⟨B, ⊤⟩ := ⟨Change.refl B, le_top⟩

/-- Paper: Complete IV.1.6.2, p. 391. The three cases of (IV.1.6.1.1). -/
@[expose] def MainBase (B : Base D) : Prop :=
  B = integral D ∨ B = generic D ∨ ∃ A : ClosureData D, B = geometric A

section

variable {B : Base D} {Y Y' : Cover M ⟨B, ⊤⟩}

private theorem dense_natural (m :
    ((denseMap B).restrict M).obj Y ⟶ ((denseMap B).restrict M).obj Y') {U W : X M B}
    (f : Arrow ⟨B, ⊤⟩ U W) (h : f.a ∈ D.denseScalars) (x : (Y'.alg U).obj) :
    m.app W (Y'.pull f x) = Y.pull f (m.app U x) :=
  m.natural (⟨f.a, h, f.φ, f.coeff, f.point⟩ : Arrow (Zv B) U W) x

private theorem finiteEtale_t2 {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (T : CommAlgCat.FiniteEtale.{u} A) :
    letI := moduleTopology A T.obj
    T2Space T.obj := by
  let := moduleTopology A T.obj
  have : Module.FinitePresentation A T.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective A T.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _, j, _, hj, _⟩ := Module.Finite.exists_comp_eq_id_of_projective A T.obj
  exact .of_injective_continuous hj (IsModuleTopology.continuous_of_linearMap j)

/-- On a stable test the commutation identity is closed in the acting subgroup. -/
private theorem stable_natural (m :
    ((denseMap B).restrict M).obj Y ⟶ ((denseMap B).restrict M).obj Y') {U : X M B}
    (S : Stable ⟨B, ⊤⟩ U) (a : S.group) (x : (Y'.alg U).obj) :
    m.app U (Y'.pull (S.act a) x) = Y.pull (S.act a) (m.app U x) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  let := moduleTopology U.test.carrier (Y'.alg U).obj
  have := finiteEtale_t2 (Y.alg U)
  have := IsModuleTopology.toContinuousAdd U.test.carrier (Y.alg U).obj
  let l : (Y'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj := m.app U
  have hc : Continuous l := IsModuleTopology.continuous_of_linearMap l.toLinearMap
  have hd : Dense {b : S.group | b.val.val ∈ D.denseScalars} :=
    D.density.1.preimage ((isOpen_univ.isOpenMap_subtypeVal).comp S.isOpen.isOpenMap_subtypeVal)
  have he : Set.EqOn (fun b ↦ l (Y'.pull (S.act b) x))
      (fun b ↦ Y.pull (S.act b) (l x)) {b : S.group | b.val.val ∈ D.denseScalars} :=
    fun b hb ↦ dense_natural m (S.act b) (by rw [S.scalar]; exact hb) x
  exact he.closure (hc.comp (Y'.descent.continuous U S x))
    (Y.descent.continuous U S (l x)) (hd a)

private theorem full_natural (m :
    ((denseMap B).restrict M).obj Y ⟶ ((denseMap B).restrict M).obj Y') {U W : X M B}
    (f : Arrow ⟨B, ⊤⟩ U W) (x : (Y'.alg U).obj) :
    m.app W (Y'.pull f x) = Y.pull f (m.app U x) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  obtain ⟨d, hd, _, hsurj⟩ := D.generator
  obtain ⟨⟨n, u⟩, hu⟩ := hsurj.surjective f.a
  let S := orbitStable U ⊤
  let a : S.group := ⟨⟨u.val, Subgroup.mem_top _⟩, u.property⟩
  let e := orbitOrigin (Q := ⟨B, ⊤⟩) U
  obtain ⟨v, hv, _, hc⟩ := orbit_factor (Q := ⟨B, ⊤⟩) f a
  have hvd : v.a ∈ D.denseScalars := by
    have hu' : d ^ n * u.val = f.a := hu
    rw [hv, ← hu', mul_comm (d ^ n)]
    exact (inv_mul_cancel_left u.val (d ^ n)).symm ▸ D.denseScalars.zpow_mem hd n
  let l (T : X M B) : (Y'.alg T).obj →ₐ[T.test.carrier] (Y.alg T).obj := m.app T
  have he (z : (Y'.alg (orbitTest U)).obj) :
      l W (Y'.pull f (Y'.pull e z)) = Y.pull f (l U (Y'.pull e z)) := by
    calc
      _ = l W (Y'.pull v (Y'.pull (S.act a) z)) := congrArg (l W) (RingHom.congr_fun (hc Y') z)
      _ = Y.pull v (l _ (Y'.pull (S.act a) z)) := dense_natural m v hvd _
      _ = Y.pull v (Y.pull (S.act a) (l _ z)) := congrArg (Y.pull v) (stable_natural m S a z)
      _ = Y.pull f (Y.pull e (l _ z)) := (RingHom.congr_fun (hc Y) _).symm
      _ = _ := congrArg (Y.pull f) (dense_natural m e D.denseScalars.one_mem z).symm
  refine pull_induction Y' e (p := fun y ↦ l W (Y'.pull f y) = Y.pull f (l U y)) ?_ ?_ x
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro r z
    rw [pull_smul, map_smul, map_smul, pull_smul, he]

end

section

open Filter Topology

/-- Joint continuity near (1,0) suffices to control differences. Translate
both indices of a Cauchy pair by the same fixed element of the dense group. -/
private theorem action_cauchy {G J A : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup J] [TopologicalSpace J] [IsTopologicalGroup J]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    (j : J →* G) (hj : IsDenseInducing j) (p : J → A →+* A)
    (h1 : p 1 = RingHom.id A) (hm : ∀ a b, p (a * b) = (p b).comp (p a))
    (hc : Continuous (fun u : J × A ↦ p u.1 u.2))
    (hV : ∃ V' ∈ 𝓝 (0 : A), ∀ W ∈ 𝓝 (0 : A), ∃ c : Aˣ,
      (∀ a, p a c = c) ∧ ∀ y ∈ V', (c : A) * y ∈ W) (x : A) (a : G) :
    Cauchy (map (fun t ↦ p t x) (comap j (𝓝 a))) := by
  let l := comap j (𝓝 a)
  have hl : l.NeBot := hj.comap_nhds_neBot a
  have ht : Tendsto j l (𝓝 a) := tendsto_comap
  have hd : Tendsto (fun w : J × J ↦ w.1 / w.2) (l ×ˢ l) (𝓝 1) := by
    rw [hj.nhds_eq_comap, tendsto_comap_iff]
    simpa only [Function.comp_def, map_div, map_one, div_self'] using
      (ht.comp tendsto_fst).div' (ht.comp tendsto_snd)
  have hs : Tendsto (fun w : J × J ↦ p (w.1 / w.2) x - x) (l ×ˢ l) (𝓝 0) := by
    have h := (hc.continuousAt.tendsto.comp
      (hd.prodMk_nhds (tendsto_const_nhds (x := x)))).sub (tendsto_const_nhds (x := x))
    simpa only [Function.comp_def, h1, RingHom.id_apply, sub_self] using h
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨hl, ?_⟩
  suffices h : ∃ b : J, Tendsto (fun w : J × J ↦ p (w.2 / b) (p (w.1 / w.2) x - x))
      (l ×ˢ l) (𝓝 0) by
    obtain ⟨b, hb⟩ := h
    have hpc : Continuous (p b) := hc.comp (continuous_const.prodMk continuous_id)
    have h := (hpc.tendsto 0).comp hb
    rw [map_zero] at h
    exact h.congr' (Eventually.of_forall fun w ↦ by
      simp only [Function.comp_apply, map_sub, ← RingHom.comp_apply, ← hm, mul_assoc, div_mul_cancel])
  obtain ⟨V', hV', hscale⟩ := hV
  have h0 : (fun u : J × A ↦ p u.1 u.2) ⁻¹' V' ∈ 𝓝 ((1 : J), (0 : A)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hV')
  rw [nhds_prod_eq] at h0
  obtain ⟨s, hs', t, ht', hst⟩ := mem_prod_iff.mp h0
  obtain ⟨m, hm', n, hn, hmn⟩ := mem_prod_iff.mp (hd hs')
  obtain ⟨b, hb⟩ := Filter.nonempty_of_mem (f := l) hn
  refine ⟨b, ?_⟩
  intro W hW
  obtain ⟨c, hc', hsub⟩ := hscale W hW
  have hδ := (tendsto_const_nhds (x := (↑c⁻¹ : A))).mul hs
  rw [mul_zero] at hδ
  rw [mem_map]
  filter_upwards [hδ.eventually_mem ht', tendsto_snd.eventually_mem hm'] with w hw hw'
  let y := p (w.2 / b) ((↑c⁻¹ : A) * (p (w.1 / w.2) x - x))
  have hy : y ∈ V' := hst (a := (w.2 / b, _)) ⟨hmn (a := (w.2, b)) ⟨hw', hb⟩, hw⟩
  have he : (c : A) * y = p (w.2 / b) (p (w.1 / w.2) x - x) := by
    dsimp only [y]
    rw [← hc' (w.2 / b), ← map_mul, ← mul_assoc, c.mul_inv, one_mul]
  rw [Set.mem_preimage, ← he]
  exact hsub y hy

private theorem bounded_ball {J : Type u} (T : UniformTateTest (𝓞 H))
    (A : CommAlgCat.FiniteEtale.{u} T.carrier) (p : J → A.obj →+* A.obj)
    (t : T.carrierˣ) (ht : IsTopologicallyNilpotent (t : T.carrier))
    (hp : ∀ a, p a (algebraMap T.carrier A.obj t) = algebraMap T.carrier A.obj t) :
    letI := moduleTopology T.carrier A.obj
    ∃ V' ∈ 𝓝 (0 : A.obj), ∀ W ∈ 𝓝 (0 : A.obj), ∃ c : A.objˣ,
      (∀ a, p a c = c) ∧ ∀ y ∈ V', (c : A.obj) * y ∈ W := by
  let := moduleTopology T.carrier A.obj
  have := IsModuleTopology.toContinuousAdd T.carrier A.obj
  have : Module.FinitePresentation T.carrier A.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective T.carrier A.obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, r, s, _, _, he⟩ := Module.Finite.exists_comp_eq_id_of_projective T.carrier A.obj
  have hr := IsModuleTopology.continuous_of_linearMap r
  have hs := IsModuleTopology.continuous_of_linearMap s
  refine ⟨{y | ∀ i, s y i ∈ T.plus}, ?_, fun W hw ↦ ?_⟩
  · exact eventually_all.mpr fun i ↦ ((continuous_apply i).comp hs).continuousAt.preimage_mem_nhds
      (T.isOpen_plus.mem_nhds (by simp))
  have hW : r ⁻¹' W ∈ 𝓝 0 := hr.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  let L := {y : A.obj // ∀ i, s y i ∈ T.plus}
  have hnil : Tendsto (fun w : ℕ × L ↦ (t : T.carrier) ^ w.1 • s w.2.val)
      (atTop ×ˢ (⊤ : Filter L)) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (Huber.IsUniform.isBounded_powerBoundedSubring (A := T.carrier)).tendsto_mul
      (ht.comp tendsto_fst) (b := fun w : ℕ × L ↦ s w.2.val i)
      (Eventually.of_forall fun w ↦ T.le_powerBounded (w.2.property i))
  obtain ⟨_, hN, _, hL, hsub⟩ := eventually_prod_iff.mp (hnil.eventually_mem hW)
  obtain ⟨N, hN⟩ := hN.exists
  refine ⟨Units.map (algebraMap T.carrier A.obj).toMonoidHom (t ^ N), ?_, fun y hy ↦ ?_⟩
  · intro a
    simp only [Units.coe_map, Units.val_pow_eq_pow_val, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, map_pow, hp]
  · have hmem : r ((t : T.carrier) ^ N • s y) ∈ W :=
      hsub hN (y := (⟨y, hy⟩ : L)) (eventually_top.mp hL _)
    have heq : r (s y) = y := LinearMap.congr_fun he y
    rw [map_smul, heq, Algebra.smul_def] at hmem
    exact hmem

private theorem extend_operators {G J : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup J] [TopologicalSpace J] [IsTopologicalGroup J]
    (j : J →* G) (hj : IsDenseInducing j) (T : UniformTateTest (𝓞 H))
    (A : CommAlgCat.FiniteEtale.{u} T.carrier) (p : J → A.obj →+* A.obj)
    (h1 : p 1 = RingHom.id _) (hm : ∀ a b, p (a * b) = (p b).comp (p a))
    (hc : letI := moduleTopology T.carrier A.obj
          Continuous (fun u : J × A.obj ↦ p u.1 u.2))
    (t : T.carrierˣ) (ht : IsTopologicallyNilpotent (t : T.carrier))
    (hp : ∀ a, p a (algebraMap T.carrier A.obj t) = algebraMap T.carrier A.obj t) :
    ∃ q : G → A.obj →+* A.obj, (∀ a, q (j a) = p a) ∧
      ∀ x, letI := moduleTopology T.carrier A.obj
           Continuous (fun a ↦ q a x) := by
  let := moduleTopology T.carrier A.obj
  have := IsModuleTopology.isTopologicalRing T.carrier A.obj
  let := IsTopologicalAddGroup.rightUniformSpace A.obj
  have : IsUniformAddGroup A.obj := isUniformAddGroup_of_addCommGroup
  have : Module.FinitePresentation T.carrier A.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective T.carrier A.obj := Module.Flat.projective_of_finitePresentation
  have := Module.Finite.completeSpace_of_isModuleTopology T.carrier A.obj
  have := finiteEtale_t2 A
  have hV := bounded_ball T A p t ht hp
  let q (x : A.obj) := hj.extend (fun a ↦ p a x)
  have hq (x) : Continuous (q x) := hj.continuous_extend fun a ↦ by
    have := hj.comap_nhds_neBot a
    exact cauchy_map_iff_exists_tendsto.mp (action_cauchy j hj p h1 hm hc hV x a)
  have eq (x a) : q x (j a) = p a x :=
    hj.extend_eq (hc.comp (continuous_id.prodMk continuous_const)) a
  refine ⟨fun a ↦ { toFun := fun x ↦ q x a
                    map_zero' := ?_
                    map_one' := ?_
                    map_add' := ?_
                    map_mul' := ?_ }, fun a ↦ RingHom.ext fun x ↦ eq x a, hq⟩
  · exact hj.dense.induction_on a (isClosed_eq (hq 1) continuous_const)
      fun b ↦ (eq _ b).trans (map_one _)
  · exact fun x y ↦ hj.dense.induction_on a (isClosed_eq (hq _) ((hq x).mul (hq y)))
      fun b ↦ by simp only [eq, map_mul]
  · exact hj.dense.induction_on a (isClosed_eq (hq 0) continuous_const)
      fun b ↦ (eq _ b).trans (map_zero _)
  · exact fun x y ↦ hj.dense.induction_on a (isClosed_eq (hq _) ((hq x).add (hq y)))
      fun b ↦ by simp only [eq, map_add]

end

section

variable {B : Base D} [CompactSpace D.units] (U : X M B)

private def orbitInclusion : (orbitStable U D.denseScalars).group →* D.units where
  toFun a := ⟨a.val.val, a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem orbitInclusion_dense : IsDenseInducing (orbitInclusion U) := by
  have hi : Topology.IsInducing (fun a : (orbitStable U D.denseScalars).group ↦ a.val.val) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  refine ⟨Topology.IsInducing.subtypeVal.of_comp_iff.mp hi, ?_⟩
  have hd : Dense {a : D.units | a.val ∈ D.denseScalars} :=
    D.density.1.preimage D.density.2.2.1.isOpenMap_subtypeVal
  exact hd.mono fun a ha ↦ ⟨⟨⟨a.val, ha⟩, a.property⟩, rfl⟩

end

section

private theorem stable_joint {Q : Presentation D} (Z : Cover M Q) {W : X M Q.base}
    (S : Stable Q W) :
    letI := moduleTopology W.test.carrier (Z.alg W).obj
    Continuous (fun w : S.group × (Z.alg W).obj ↦ Z.pull (S.act w.1) w.2) := by
  let := moduleTopology W.test.carrier (Z.alg W).obj
  refine pull_vary Z (fun w ↦ S.act w.1) ?_ ?_ Prod.snd continuous_snd
  · intro b
    exact vary_test (fun w : S.group × (Z.alg W).obj ↦ (S.act w.1).φ)
      (fun x ↦ (S.continuous x).comp continuous_fst)
      b b.continuous
  · exact fun x ↦ (Z.descent.continuous _ S x).comp continuous_fst

/-- The restriction determines the entire cover strictly, including the
dependent family of pullback maps. This leaves only existence in dense_extension. -/
private theorem dense_restrict_injective {B : Base D} :
    Function.Injective ((denseMap B).restrict M).obj := by
  rintro ⟨⟨A, p⟩, hp⟩ ⟨⟨A', p'⟩, hp'⟩ he
  have ha : A = A' := congrArg (fun Y ↦ Y.alg) he
  subst A'
  let Y : Cover M ⟨B, ⊤⟩ := ⟨⟨A, p⟩, hp⟩
  let Y' : Cover M ⟨B, ⊤⟩ := ⟨⟨A, p'⟩, hp'⟩
  let d := (denseMap B).restrict M
  have eq : (d.obj Y).toFamily = (d.obj Y').toFamily := congrArg Cover.toFamily he
  have hr : (fun {U W} (f : Arrow (Zv B) U W) ↦ p ((denseMap B).onArrow f)) =
      (fun {U W} (f : Arrow (Zv B) U W) ↦ p' ((denseMap B).onArrow f)) :=
    (Family.mk.inj eq).2.eq
  let m : d.obj Y ⟶ d.obj Y' :=
    ⟨fun U ↦ AlgHom.id _ _, fun {U W} f x ↦
      RingHom.congr_fun (congrFun (congrFun (congrFun hr U) W) f).symm x⟩
  have h : @p = @p' := by
    funext U W f
    exact RingHom.ext fun x ↦ (full_natural (Y := Y) (Y' := Y') m f x).symm
  subst p'
  rfl

/-- The dense action on a stable test extends to a continuous action by
ring maps if the base has a fixed pseudo-uniformizer. The two uses of
density in the product identity require only separate continuity. -/
private theorem stable_extension {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Y : Cover M Q) {U : X M Q.base} (S : Stable Q U)
    (j : S.group →* G) (hj : IsDenseInducing j) (t : U.test.carrierˣ)
    (ht : IsTopologicallyNilpotent (t : U.test.carrier))
    (hf : ∀ a, (S.act a).φ.toRingHom t = t) :
    ∃ q : G → (Y.alg U).obj →+* (Y.alg U).obj,
      (∀ a, q (j a) = Y.pull (S.act a)) ∧
      (∀ x, letI := moduleTopology U.test.carrier (Y.alg U).obj
            Continuous (fun a ↦ q a x)) ∧
      q 1 = RingHom.id _ ∧ ∀ a b, q (a * b) = (q b).comp (q a) := by
  let := moduleTopology U.test.carrier (Y.alg U).obj
  have := finiteEtale_t2 (Y.alg U)
  have h1 := Y.descent.identity (S.act 1) (S.scalar 1) S.one
  have hm (a b) : Y.pull (S.act (a * b)) = (Y.pull (S.act b)).comp (Y.pull (S.act a)) :=
    Y.descent.composition _ _ _ (by rw [S.scalar, S.scalar, S.scalar]; rfl) (S.mul a b)
  have hp (a) : Y.pull (S.act a) (algebraMap U.test.carrier (Y.alg U).obj t) =
      algebraMap U.test.carrier (Y.alg U).obj t := by
    rw [Algebra.algebraMap_eq_smul_one, pull_smul, hf, map_one]
  obtain ⟨q, eq, hc⟩ := extend_operators j hj U.test (Y.alg U) (fun a ↦ Y.pull (S.act a))
    h1 hm (stable_joint Y S) t ht hp
  refine ⟨q, eq, hc, (congrArg q (map_one j).symm).trans ((eq 1).trans h1), ?_⟩
  intro a b
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  refine hj.dense.induction_on b (isClosed_eq
    ((hc x).comp (continuous_const.mul continuous_id)) (hc (q a x))) fun d ↦ ?_
  rw [eq d]
  refine hj.dense.induction_on a (isClosed_eq
    ((hc x).comp (continuous_id.mul continuous_const)) ((pull_continuous Y (S.act d)).comp (hc x)))
    fun e ↦ ?_
  rw [← map_mul, eq, eq]
  exact RingHom.congr_fun (hm e d) x

end

section

/-- The compact unit orbit has an invariant pseudo-uniformizer given by
a constant function, so the stable extension applies to every test. -/
private theorem orbit_action {B : Base D} [CompactSpace D.units]
    (Y : Cover M (Zv B)) (U : X M B) :
    ∃ q : D.units → (Y.alg (orbitTest U)).obj →+* (Y.alg (orbitTest U)).obj,
      (∀ a, q (orbitInclusion U a) = Y.pull ((orbitStable U D.denseScalars).act a)) ∧
      (∀ x, letI := moduleTopology (orbitTest (B := (Zv B).base) U).test.carrier
              (Y.alg (orbitTest U)).obj
            Continuous (fun a ↦ q a x)) ∧
      q 1 = RingHom.id _ ∧ ∀ a b, q (a * b) = (q b).comp (q a) := by
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := U.test.carrier)
  let l : U.test.carrier →+* (orbitTest U).test.carrier := ContinuousMap.C
  have hl : Continuous l := ContinuousMap.continuous_const'
  exact stable_extension Y (orbitStable U D.denseScalars) (orbitInclusion U)
    (orbitInclusion_dense U) (Units.map l.toMonoidHom ht.isUnit.unit)
    (ht.isTopologicallyNilpotent.map hl) (fun _ ↦ rfl)

end

/-- Paper: Complete Proposition IV.1.6.2.1, p. 391. On the same finite
algebras there is a unique continuous extension of the dense descent datum,
including its agreement along all arrows of tests. -/
theorem dense_extension {B : Base D} (hB : MainBase B) (Y : Cover M (Zv B)) :
    ∃! Y' : Cover M ⟨B, ⊤⟩, ((denseMap B).restrict M).obj Y' = Y := by sorry

/-- Paper: Complete Proposition IV.1.6.2.1, p. 391. Every morphism
commuting with the dense descent data commutes with the extended one. -/
theorem dense_morphisms {B : Base D} (hB : MainBase B) (Y Y' : Cover M ⟨B, ⊤⟩) :
    Function.Bijective (fun f : Y ⟶ Y' ↦ ((denseMap B).restrict M).map f) := by
  -- The orbit construction applies over any coefficient pair.
  constructor
  · intro f h he
    exact Cover.Hom.ext (funext fun U ↦ congrArg (fun m ↦ m.app U) he)
  · intro m
    exact ⟨⟨m.app, fun f x ↦ full_natural m f x⟩, Cover.Hom.ext rfl⟩

/-- Paper: Complete Proposition IV.1.6.2.1 (iv:dense), p. 391. Restriction
is an equivalence for each of X_w, X_{w,η} and X_{w,η,C}. -/
theorem dense (M : IntegralModel c) {B : Base D} (hB : MainBase B) :
    ((denseMap B).restrict M).IsEquivalence := by
  let R := (denseMap B).restrict M
  have hmap (Y Y' : Cover M ⟨B, ⊤⟩) : Function.Bijective (R.map (X := Y) (Y := Y')) :=
    dense_morphisms hB Y Y'
  exact
    { faithful := ⟨fun {Y Y'} ↦ (hmap Y Y').injective⟩
      full := ⟨fun {Y Y'} ↦ (hmap Y Y').surjective⟩
      essSurj := R.essSurj_of_surj fun Y ↦ (dense_extension hB Y).exists }

/-- Paper: Complete IV.1.6.3, p. 392. The generic open in Z_w. -/
@[expose] def ηToV (D : Place g) : Map (Zη D) (Z D) := ⟨invert D, le_rfl⟩

/-- Paper: Complete IV.1.6.3, p. 392. The special fibre in Z_w. -/
@[expose] def sToV (D : Place g) : Map (Zs D) (Z D) := ⟨reduce D, le_rfl⟩

/-- Paper: Complete IV.1.6.3, p. 392. Geometric to arithmetic generic fibre. -/
@[expose] def cToη (A : ClosureData D) : Map (ZC A) (Zη D) := ⟨extendGeneric A, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 393. Geometric to arithmetic special fibre. -/
@[expose] def barToS (D : Place g) : Map (Zbar D) (Zs D) := ⟨extendSpecial D, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 394. Integral base change. -/
@[expose] def ocToV (A : ClosureData D) : Map (ZOC A) (Z D) := ⟨extendIntegral A, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 394. Geometric generic open over 𝓞_C. -/
@[expose] def cToOC (A : ClosureData D) : Map (ZC A) (ZOC A) := ⟨invertGeometric A, le_rfl⟩

/-- Paper: Complete IV.1.6.4, p. 394. Geometric special fibre over 𝓞_C. -/
@[expose] def barToOC (A : ClosureData D) : Map (Zbar D) (ZOC A) := ⟨reduceGeometric A, le_rfl⟩

section

/-- On an integral band a finite flat module with zero closed fibre has
rank zero everywhere, by comparison with the generic point. -/
private theorem band_subsingleton {R S L : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [AddCommGroup L] [Module R L] [Module.Finite R L]
    [Module.Flat R L] [Subsingleton (S ⊗[R] L)] : Subsingleton L := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum S))
  have h := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := S) (M := S ⊗[R] L)) q
  rw [Module.rankAtStalk_baseChange, Pi.zero_apply] at h
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := L)).mp
  funext p
  let o : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have ho (r : PrimeSpectrum R) : o ≤ r := (bot_le : (⊥ : Ideal R) ≤ r.asIdeal)
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho p)).symm.trans
    ((Module.rankAtStalk_eq_of_le_of_finite_of_flat L (ho _)).trans h)

/-- The complement of the equalizer of two étale algebra maps is
cut out by an idempotent. Its fibre detects whether it is empty. -/
private theorem band_idempotent {R S A : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [Nontrivial S] [Algebra R S] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [Module.Finite R A] {e : A} (he : IsIdempotentElem e)
    (hz : (1 ⊗ₜ[R] e : S ⊗[R] A) = 0) : e = 0 := by
  let I : Ideal A := Ideal.span {1 - e}
  let L := A ⧸ I
  have : IsLocalization.Away e L :=
    IsLocalization.away_of_isIdempotentElem he Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale A L := Algebra.Etale.of_isLocalizationAway e
  have : Algebra.Etale R L := Algebra.Etale.comp R A L
  let q : A →ₐ[R] L := Ideal.Quotient.mkₐ R I
  have : Module.Finite R L := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective R I)
  have hq : q e = 1 := by
    have h : q (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at h
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R S) q) hz
  rw [Algebra.TensorProduct.map_tmul, map_one, hq, ← Algebra.TensorProduct.one_def, map_zero] at h
  have : Subsingleton (S ⊗[R] L) := subsingleton_of_zero_eq_one h.symm
  have : Subsingleton L := band_subsingleton (R := R) (S := S)
  have hI : 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _ : q 1 = 0)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hI
  have hy := congrArg (e * ·) hx
  rwa [mul_one, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul] at hy

private theorem app_eq_of_fiber {Y Y' : Cover M Q} (m n : Y ⟶ Y')
    {U W : X M Q.base} [IsDomain U.test.carrier] [Nontrivial W.test.carrier]
    (f : Arrow Q U W) (h : m.app W = n.app W) : m.app U = n.app U := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  let j : (Y.alg U).obj →ₐ[U.test.carrier] W.test.carrier ⊗[U.test.carrier] (Y.alg U).obj :=
    Algebra.TensorProduct.includeRight
  have hcomp : j.comp (m.app U) = j.comp (n.app U) := by
    apply AlgHom.ext
    intro x
    apply e.injective
    exact (he _).trans (((m.natural f x).symm.trans
      ((congrArg (fun l ↦ l (Y'.pull f x)) h).trans (n.natural f x))).trans (he _).symm)
  let d := Algebra.FormallyUnramified.equalizerIdempotent (m.app U) (n.app U)
  have hd : IsIdempotentElem (1 - d) :=
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent _ _).one_sub
  have hzero : j (1 - d) = 0 := by
    dsimp only [d]
    rw [map_sub, map_one, Algebra.FormallyUnramified.map_equalizerIdempotent, hcomp,
      Algebra.FormallyUnramified.equalizerIdempotent_self, sub_self]
  exact Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mp
    (sub_eq_zero.mp (band_idempotent (R := U.test.carrier) (S := W.test.carrier) hd hzero)).symm

end

section

private theorem faithful_of_chart (U : X M Q.base) [IsDomain U.test.carrier]
    (hU : ∀ W : X M Q.base, Nonempty (Arrow Q U W))
    (W : X M P.base) [Nontrivial W.test.carrier] (f : Arrow Q U (i.onTest W)) :
    (i.restrict M).Faithful := by
  constructor
  intro Y Y' m n he
  have h : m.app (i.onTest W) = n.app (i.onTest W) := congrArg (fun l ↦ l.app W) he
  have : Nontrivial (i.onTest W).test.carrier := (inferInstance : Nontrivial W.test.carrier)
  have h0 := app_eq_of_fiber m n f h
  apply Cover.Hom.ext
  funext Z
  obtain ⟨a⟩ := hU Z
  apply AlgHom.ext
  intro x
  refine pull_induction Y' a (p := fun y ↦ m.app Z y = n.app Z y) ?_ ?_ x
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro r z
    rw [map_smul, map_smul, m.natural, n.natural, h0]

private theorem test_eq {B : Base D} (U W : X M B)
    (h : U.toIntegralLocalTest = W.toIntegralLocalTest) (hc : HEq U.coeff W.coeff) : U = W := by
  cases U
  cases W
  cases h
  cases hc
  rfl

private def integralTest (U : IntegralLocalTest M D.w.w) : X M (integral D) :=
  ⟨U, U.toV, U.continuous_toV, fun b _ ↦ U.map_plus b, RingHom.comp_id _⟩

private theorem chart_special_arrow {T : TowerParameter D.w M}
    {A : LocalChart.LaurentChart (LocalChart.baseField D.w) (.integral 2 (by decide))}
    (x : LocalChart.ChartPoint T A) :
    ∃ W : X M (special D), Nontrivial W.test.carrier ∧
      Nonempty (Arrow (Z D) (integralTest (D := D) x.testOverV) ((sToV D).onTest W)) := by
  obtain ⟨z, hz, _⟩ := LocalChart.unique_special_point x
  let : NormedField z.CompletedResidueField := RankOneSpectrum.instNormedFieldCompletedResidueField z
  have hp : (1 : ℝ) < D.w.p := by exact_mod_cast D.w.prime.one_lt
  have hρ := inv_pos.mpr (zero_lt_one.trans hp)
  have hρ' := inv_lt_one_of_one_lt₀ hp
  let q := z.residueFieldTestHom hρ hρ'
  let W : IntegralLocalTest M D.w.w :=
    ⟨⟨_, x.pt.map q⟩, q.toRingHom.comp x.toV,
      q.continuous_toRingHom.comp x.continuous, fun b ↦ q.map_mem_plus _ (x.plus b),
      (RingHom.comp_assoc _ _ _).symm.trans ((congrArg q.toRingHom.comp x.commutes).trans q.commutes)⟩
  have hz' : W.toV D.w.π = 0 := by
    have hq := RingHom.congr_fun (z.residueFieldTestHom_toRingHom hρ hρ') (x.toV D.w.π)
    exact hq.trans (norm_eq_zero.mp ((z.norm_residueMap _).trans hz))
  obtain ⟨U, hu⟩ := (special_iff (D := D) W).mpr hz'
  have hh : (sToV D).onTest U = integralTest (D := D) W := by
    have h : (sToV D).onTest U = integralTest (D := D) U.toIntegralLocalTest :=
      test_eq _ _ rfl (heq_of_eq U.comm)
    exact h.trans (congrArg (integralTest (D := D)) hu)
  refine ⟨U, ?_, ?_⟩
  · have h : Nontrivial U.toIntegralLocalTest.test.carrier := by
      rw [hu]
      exact (inferInstance : Nontrivial z.CompletedResidueField)
    exact h
  · rw [hh]
    exact ⟨⟨1, Subgroup.mem_top _, q, rfl, (point_one (Q := Z D) _).symm⟩⟩

end

section

/-- Faithfulness in (IV.1.6.3.5) needs only the exhaustion by translates
of the first band. No descent of objects or of maps is needed here. -/
private theorem germs_faithful_of_exhaust (T : TowerParameter D.w M)
    (h : ∀ U : IntegralLocalTest M D.w.w, ∃ a : Eˣ, Band T 2 (translate D a U)) :
    ((sToV D).restrict M).Faithful := by
  obtain ⟨A⟩ := LocalChart.laurentChart_nonempty (LocalChart.baseField D.w) (.integral 2 (by decide))
  obtain ⟨x⟩ := LocalChart.chartPoint_nonempty T A
  let U := integralTest (D := D) x.testOverV
  have : IsDomain U.test.carrier := A.domain
  obtain ⟨W, hW, ⟨f⟩⟩ := chart_special_arrow (D := D) x
  refine faithful_of_chart (sToV D) U (fun Z' ↦ ?_) W f
  obtain ⟨a, _, ha⟩ := h Z'.toIntegralLocalTest
  obtain ⟨φ⟩ := (x.factor_iff _).mp ha
  have hz : Z'.coeff = Z'.toV := Z'.comm
  exact ⟨⟨a, Subgroup.mem_top _, φ.hom, φ.comm_toV.trans hz.symm, φ.map_pt⟩⟩

end

-- The shift argument of IV.1.4.2 (LocalChartIntegral) works for the
-- original formal module, with no choice of a Frobenius parameter.
section

open Filter
variable {v : ChartPlace H}

private theorem evalNatEndo_eq_quadratic {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} (S : UniformTateTest (𝓞 H)) (p : ℕ)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ b ∈ S.plus, S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy = y * (p + y * b) := by
  let P := (M.action.act (p : 𝓞 F)).toPowerSeries
  have hP₀ : P.constantCoeff = 0 := (M.action.act (p : 𝓞 F)).zero_constantCoeff
  have hP₁ : PowerSeries.coeff 1 P = (p : 𝓞 H) := by
    rw [M.action.coeff_one_act, map_natCast]
  let Q := PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 2) P)
  have hPQ : P = PowerSeries.C (p : 𝓞 H) * PowerSeries.X + Q * PowerSeries.X ^ 2 := by
    have h₁ := PowerSeries.eq_shift_mul_X_add_const P
    rw [hP₀, map_zero, add_zero] at h₁
    have h₂ := PowerSeries.eq_shift_mul_X_add_const (PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) P))
    rw [PowerSeries.constantCoeff_mk, zero_add, hP₁] at h₂
    have hQ : PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1)
        (PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + 1) P))) = Q := by
      ext n
      simp only [Q, PowerSeries.coeff_mk, Nat.add_assoc, one_add_one_eq_two]
    rw [h₁, h₂, hQ]
    ring
  obtain ⟨φ, hX, _, hφ⟩ := chart_eval_series_plus S S.plusRingHom hy
  have hEval := (S.hasSum_evalFormalEndo (M.action.act (p : 𝓞 F)) y hy).unique (hφ P)
  refine ⟨φ Q, (φ Q).property, ?_⟩
  rw [hEval, hPQ, map_add, map_mul, map_mul, map_pow, map_natCast, map_natCast,
    Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, hX]
  ring

private def hcoord (W : IntegralLocalTest M v.w) (m : ℕ+) : W.test.plus :=
  ⟨W.pt.coord m, W.test.mem_plus_of_isTopologicallyNilpotent (W.pt.isTopologicallyNilpotent m)⟩

private theorem hstep (W : IntegralLocalTest M v.w) (m r : ℕ+) :
    ∃ b : W.test.plus, hcoord W m = hcoord W (m * r) * ((r : ℕ) + hcoord W (m * r) * b) := by
  obtain ⟨b,hb,he⟩ := evalNatEndo_eq_quadratic (M := M) W.test r _
    (W.pt.isTopologicallyNilpotent (m * r))
  refine ⟨⟨b,hb⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_natCast]
  exact (W.pt.compat m r).trans he

-- Continuity controls the quotient in the tower even when π is a zero divisor on the test.
private theorem root_sq (T : TowerParameter v M) (W : IntegralLocalTest M v.w) :
    ∃ b ∈ W.test.plus, (T.root W 0 - W.pt.coord 1)^2 = W.toV v.π * b := by
  let φ := (existsUnique_towerEvaluation v W).exists.choose
  have hφ : IsTowerEvaluation v W φ := (existsUnique_towerEvaluation v W).exists.choose_spec
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have he : T.root W 0 - W.pt.coord 1 = W.toV v.π * φ z := by
    have h := congrArg φ hz
    rw [map_sub, map_mul, hφ.constants, hφ.coord] at h
    exact h
  obtain ⟨n,hn⟩ := hφ.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  let a := towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)
  have ha : a ∈ towerIdeal v.π (divisionStep v M) := Ideal.subset_span (Set.mem_insert _ _)
  have hp := hn _ (Ideal.pow_le_pow_right (Nat.le_succ n)
    (Ideal.pow_mem_pow (Ideal.mul_mem_right (z ^ 2) _ ha) (n+1)))
  rw [map_pow, map_mul, map_pow, show φ a = _ from hφ.constants v.π] at hp
  exact ⟨_, W.test.isIntegrallyClosed_plus _ (IsIntegral.of_pow (Nat.succ_pos n)
    (isIntegral_algebraMap (R := W.test.plus) (A := W.test.carrier) (x := ⟨_,hp⟩))),
    by rw [he]; ring⟩

private theorem bound_of_power {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a t : S.plus) (ha : IsTopologicallyNilpotent a) (ht : IsUnit (t : S.carrier))
    (d : ℕ) (hk : 0 < d) (h : a ^ d ∈ (Ideal.span {a} ⊔ Ideal.span {t}) ^ (d+1+2*d)) :
    ∃ b ∈ S.plus, (a : S.carrier) = (t : S.carrier)^2 * b := by
  have hh := Ideal.sup_pow_add_le_pow_sup_pow h
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at hh
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have := IsLinearTopology.nonarchimedeanAddGroup S.plus (M := S.plus)
  have hn : IsTopologicallyNilpotent (b*a) := by
    simp only [IsTopologicallyNilpotent, mul_pow]
    exact IsLinearTopology.tendsto_mul_zero_of_right _ _ ha
  have hdiv : t^(2*d) ∣ a^d := by
    have hd : t^(2*d) ∣ a^d * (1 - b*a) := by
      rw [show a^d * (1 - b*a) = y by linear_combination -he]
      exact Ideal.mem_span_singleton.mp hy
    exact (hn.isUnit_one_sub.dvd_mul_right).mp hd
  obtain ⟨z,hd⟩ := hdiv
  obtain ⟨u,hu⟩ := (ht.pow 2).exists_right_inv
  have heq : ((a : S.carrier) * u)^d = z := by
    rw [mul_pow, ← Subring.coe_pow, hd, pow_mul, Subring.coe_mul, Subring.coe_pow,
      Subring.coe_pow, mul_right_comm, ← mul_pow, hu, one_pow, one_mul]
  refine ⟨(a : S.carrier) * u, S.isIntegrallyClosed_plus _ (IsIntegral.of_pow hk ?_), ?_⟩
  · rw [heq]
    exact isIntegral_algebraMap (R := S.plus) (A := S.carrier) (x := z)
  · rw [mul_left_comm, hu, mul_one]

private def pp (v : ChartPlace H) (n : ℕ) : ℕ+ := ⟨v.p^n,pow_pos v.prime.pos n⟩

-- Each multiplication by p gains a power of the ideal once the squared input belongs to it.
private theorem gain (W : IntegralLocalTest M v.w) (I : Ideal W.test.plus)
    (hp : (v.p : W.test.plus) ∈ I) (n : ℕ) (m : ℕ+)
    (hy : hcoord W (m * pp v (n+1)) ^ 2 ∈ I) :
    hcoord W m ∈ I ^ (n+1) := by
  let p : ℕ+ := ⟨v.p,v.prime.pos⟩
  induction n generalizing m with
  | zero =>
    rw [show pp v (0+1) = p from Subtype.ext (pow_one _)] at hy
    rw [pow_one]
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, mul_add, ← mul_assoc, ← sq]
    exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_right _ hy)
  | succ n ih =>
    rw [show pp v (n+1+1) = p * pp v (n+1) from Subtype.ext (pow_succ' _ _), ← mul_assoc] at hy
    have hi := ih (m*p) hy
    obtain ⟨b,hb⟩ := hstep W m p
    rw [hb, pow_succ _ (n+1)]
    exact Ideal.mul_mem_mul hi (I.add_mem hp (I.mul_mem_right _ (Ideal.pow_le_self (by omega) hi)))

private theorem unit_dvd_power {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a y : S.plus) (ha : IsTopologicallyNilpotent a) (hy : IsUnit (y : S.carrier)) :
    ∃ d : ℕ, 0 < d ∧ y ∣ a^d := by
  obtain ⟨u,hu⟩ := hy.exists_right_inv
  have ht : Tendsto (fun n : ℕ ↦ u * (a : S.carrier)^n) atTop (nhds 0) := by
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := u)).mul (ha.map (φ := S.plus.subtype) continuous_subtypeVal)
  obtain ⟨d,hk,hpos⟩ := ((ht.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨d,hpos,⟨_,hk⟩, Subtype.ext (by
    simp only [Subring.coe_pow, Subring.coe_mul, ← mul_assoc, hu, one_mul])⟩

private theorem enter_first_band (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    ∃ a : Eˣ, Band T 2 (translate D a W) := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  let π := j D.w.π
  have hπ : IsTopologicallyNilpotent π := by
    have hv : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
      (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
    exact W.test.isTopologicallyNilpotent_plus (hv.map W.continuous_toV)
  obtain ⟨m, hm⟩ := W.pt.exists_isUnit
  obtain ⟨d, hk, b, hb⟩ := unit_dvd_power W.test π (hcoord W m) hπ hm
  let n := d+1+2*d
  let l := m * pp D.w (n+1)
  let a := (Units.mk0 (l : F) (by exact_mod_cast l.ne_zero))⁻¹
  have ha : (a : F) = (l : F)⁻¹ := Units.val_inv_eq_inv_val _
  refine ⟨Units.map (algebraMap F E).toMonoidHom a, by decide, ?_⟩
  rw [translate_global]
  let U := W.scalarAct a
  let t : W.test.plus := ⟨T.root U 0, U.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured U).isTopologicallyNilpotent⟩
  let I : Ideal W.test.plus := Ideal.span {π} ⊔ Ideal.span {t}
  have hI : π ∈ I := (show Ideal.span {π} ≤ I from le_sup_left) (Ideal.mem_span_singleton_self _)
  have ht : t ∈ I := (show Ideal.span {t} ≤ I from le_sup_right) (Ideal.mem_span_singleton_self _)
  have hp : (D.w.p : W.test.plus) ∈ I := by
    have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
      (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    have h : (D.w.p : V) ∈ Ideal.span {D.w.π} := by
      rw [← hh]
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
        (D.w.w.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp h D.w.above
    rw [← map_natCast j]
    obtain ⟨q,hq⟩ := map_dvd j (Ideal.mem_span_singleton.mp h)
    rw [hq]
    exact I.mul_mem_right _ hI
  have hsq : hcoord W l ^ 2 ∈ I := by
    obtain ⟨z,hz,he⟩ := root_sq T U
    have he' : (t - hcoord W l)^2 = π * (⟨z,hz⟩ : W.test.plus) := by
      apply Subtype.ext
      have hf : U.pt.coord 1 = W.pt.coord l := by
        simpa only [mul_one] using! scalarAct_inv_nat M W.test W.pt l a ha 1
      rw [hf] at he
      exact he
    rw [show hcoord W l ^ 2 = π * (⟨z,hz⟩ : W.test.plus) +
      t * (2*hcoord W l - t) by rw [← he']; ring]
    exact I.add_mem (I.mul_mem_right _ hI) (I.mul_mem_right _ ht)
  apply bound_of_power W.test π t hπ (T.punctured U).isUnit d hk
  rw [hb]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_le_pow_right (Nat.le_succ n) (gain W I hp n m hsq))

end

section

private theorem germs_faithful (D : Place g) (M : IntegralModel c) :
    ((sToV D).restrict M).Faithful := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  exact germs_faithful_of_exhaust T (enter_first_band T)

end

/-- Paper: Complete (IV.1.6.3.5) (iv:germs), pp. 392–393. Restriction
to the characteristic p puncture is an equivalence with continuous descent.
For the descent of finite diagrams use [Dia, Proposition 11.23(i) and Lemma 15.6]
on the bands and their products with Γ and Γ². -/
theorem germs (D : Place g) (M : IntegralModel c) :
    ((sToV D).restrict M).IsEquivalence := by sorry

section

variable (A : ClosureData D)

/-- In the valuation ring of C each element of the kernel of reduction
has a power divisible by the original uniformizer. -/
private theorem geometric_power (x : normedFieldPlus A.C) (hx : A.red x = 0) :
    ∃ n : ℕ, A.integers D.w.π ∣ x ^ n := by
  let b := A.integers D.w.π
  have hb : (b : A.C) ≠ 0 := by
    have hπ : (D.w.π : K) ≠ 0 :=
      Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
    exact (RingHom.congr_fun A.over D.w.π).trans_ne ((map_ne_zero A.inc).mpr hπ)
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    ((A.kernel x).mp hx)).eventually (gt_mem_nhds (norm_pos_iff.mpr hb))).exists
  have h : ‖(x : A.C) ^ n / b‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (norm_pos_iff.mpr hb)]
    exact hn.le
  refine ⟨n, ⟨(x : A.C) ^ n / b, h⟩, Subtype.ext ?_⟩
  exact (mul_div_cancel₀ _ hb).symm

/-- The geometric closed puncture is precisely the limit of the
base-changed bands, already on uniform Tate tests. -/
private theorem geometric_closed_iff (T : TowerParameter D.w M) (U : X M (geometricIntegral A)) :
    (∃ W : X M (geometricSpecial D), (barToOC A).onTest W = U) ↔
      ∀ N : ℕ, 1 < N → Band T N U.toIntegralLocalTest := by
  rw [band_limit]
  constructor
  · rintro ⟨W, rfl⟩
    have hπ : IsLocalRing.residue V D.w.π = 0 := by
      have hh : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
        (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
      rw [IsLocalRing.residue_eq_zero_iff, hh]
      exact Ideal.mem_span_singleton_self _
    have hzero : (geometricSpecial D).ι D.w.π = 0 :=
      (congrArg (algebraMap k (AlgebraicClosure k)) hπ).trans (map_zero _)
    exact (RingHom.congr_fun W.comm _).symm.trans
      ((congrArg W.coeff hzero).trans (map_zero _))
  · intro hπ
    let f : normedFieldPlus A.C →+* U.test.carrier := U.coeff
    have hf : f (A.integers D.w.π) = 0 := (RingHom.congr_fun U.comm _).trans hπ
    have hk : RingHom.ker A.red ≤ RingHom.ker f := by
      intro x hx
      obtain ⟨n, y, hy⟩ := geometric_power A x hx
      have : IsReduced U.test.carrier := Huber.IsUniform.isReduced
      exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n, by
        rw [← map_pow, hy, map_mul, hf, zero_mul]⟩)
    let r := A.red.liftOfSurjective A.surj ⟨f, hk⟩
    have hr : r.comp A.red = f := RingHom.liftOfSurjective_comp ..
    have hc : r.comp (geometricSpecial D).ι = U.toV := by
      rw [show (geometricSpecial D).ι = A.red.comp A.integers from A.residue.symm,
        ← RingHom.comp_assoc, hr]
      exact U.comm
    have hb (b) : r b ∈ U.test.plus := by
      obtain ⟨x, rfl⟩ := A.surj b
      exact (RingHom.congr_fun hr x).symm ▸ U.bounded x trivial
    exact ⟨⟨U.toIntegralLocalTest, r, continuous_bot, fun b _ ↦ hb b, hc⟩,
      test_eq _ _ rfl (heq_of_eq hr)⟩

end

/-- Paper: Complete IV.1.6.4, pp. 393–394. The same contraction over 𝓞_C. -/
theorem geometric_germs (A : ClosureData D) (M : IntegralModel c) :
    ((barToOC A).restrict M).IsEquivalence := by sorry

end Masullo.PartIV.Chapter1.LocalCompletion
