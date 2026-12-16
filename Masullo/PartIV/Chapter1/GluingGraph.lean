module

public import Masullo.PartIV.Chapter1.GluingCompatibility
public import Masullo.PartIV.Chapter1.GluingHorizontal
import Masullo.PartIV.Chapter1.GluingGraph_Imports

/-! Complete IV.1.5.1 (2026-12-13), free ultrafilters and closedness on both sides (p. 389). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

section Topology

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

/-- Paper: Complete IV.1.5.1, p. 389. Choose a single closed
neighbourhood missing the compact horizontal part of the other side.
Only the constant functions are enumerated, not the neighbourhoods. -/
theorem closed_neighbourhood_sequence (A : Set Z) (b : ℕ → Z → ℝ)
    (hb : ∀ n, Continuous (b n))
    (hc : IsCompact (A ∩ {x | ∀ n, b n x = 1}))
    (x : Z) (hx : x ∈ closure A) (ha : x ∉ A) (hh : ∀ n, b n x = 1) :
    ∃ (K : Set Z) (z : ℕ → Z), IsClosed K ∧ K ∈ 𝓝 x ∧
      Disjoint K (A ∩ {y | ∀ n, b n y = 1}) ∧
      (∀ i, z i ∈ K ∩ A ∧ ∃ n, b n (z i) ≠ 1) ∧
      (∀ i n, n ≤ i → |b n (z i) - 1| < 1 / ((i : ℝ) + 1)) ∧
      ∀ n, Tendsto (fun i ↦ b n (z i)) cofinite (𝓝 1) := by
  classical
  have hx' : x ∉ A ∩ {y | ∀ n, b n y = 1} := fun h ↦ ha h.1
  obtain ⟨K, hK, hKclosed, hsub⟩ :=
    exists_mem_nhds_isClosed_subset (hc.isClosed.isOpen_compl.mem_nhds hx')
  have hdis : Disjoint K (A ∩ {y | ∀ n, b n y = 1}) :=
    Set.disjoint_left.mpr fun _ hy hz ↦ hsub hy hz
  have choosePoint (i : ℕ) : ∃ y, (y ∈ K ∩ A ∧ ∃ n, b n y ≠ 1) ∧
      ∀ n, n ≤ i → |b n y - 1| < 1 / ((i : ℝ) + 1) := by
    let r : ℝ := 1 / ((i : ℝ) + 1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hbN (n : ℕ) : {y | |b n y - 1| < r} ∈ 𝓝 x := by
      have hball : b n ⁻¹' Metric.ball 1 r ∈ 𝓝 x :=
        (hb n).continuousAt.preimage_mem_nhds (hh n ▸ Metric.ball_mem_nhds _ hr)
      refine mem_of_superset hball fun y hy ↦ ?_
      have hd : dist (b n y) 1 < r := hy
      rw [Real.dist_eq] at hd
      exact hd
    have hN : (⋂ n ∈ Finset.range (i + 1), {y | |b n y - 1| < r}) ∈ 𝓝 x :=
      (biInter_finset_mem _).mpr fun n _ ↦ hbN n
    obtain ⟨y, ⟨hyK, hyN⟩, hyA⟩ := mem_closure_iff_nhds.mp hx _ (inter_mem hK hN)
    refine ⟨y, ⟨⟨hyK, hyA⟩, ?_⟩, fun n hn ↦ ?_⟩
    · by_contra! hy
      exact Set.disjoint_left.mp hdis hyK ⟨hyA, hy⟩
    · exact Set.mem_iInter₂.mp hyN n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  choose z hz hclose using choosePoint
  refine ⟨K, z, hKclosed, hK, hdis, hz, hclose, fun n ↦ ?_⟩
  rw [Nat.cofinite_eq_atTop]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact (eventually_ge_atTop n).mono fun i hi ↦ by
    rw [Real.dist_eq]
    exact (hclose i n hi).le

/-- Paper: Complete IV.1.5.1, p. 389. The free ultralimit would be in
the forbidden compact set. Apply this with A either side of the graph. -/
theorem closed_of_free_limits (A : Set Z) (b : ℕ → Z → ℝ)
    (hb : ∀ n, Continuous (b n))
    (hc : IsCompact (A ∩ {x | ∀ n, b n x = 1}))
    (hv : ∀ x ∈ closure A, (∃ n, b n x ≠ 1) → x ∈ A)
    (hl : ∀ z : ℕ → Z, (∀ i, z i ∈ A) → (∀ i, ∃ n, b n (z i) ≠ 1) →
      (∀ n, Tendsto (fun i ↦ b n (z i)) cofinite (𝓝 1)) →
      ∀ l : Ultrafilter ℕ, l.toFilter ≤ cofinite → ∃ y ∈ A, Tendsto z l.toFilter (𝓝 y)) :
    IsClosed A := by
  classical
  apply closure_subset_iff_isClosed.mp
  intro x hx
  by_contra ha
  have hh : ∀ n, b n x = 1 := by
    intro n
    by_contra hn
    exact ha (hv x hx ⟨n, hn⟩)
  obtain ⟨K, z, hK, _, hdis, hz, _, hconv⟩ :=
    closed_neighbourhood_sequence A b hb hc x hx ha hh
  obtain ⟨l, hfree⟩ := Filter.exists_ultrafilter_le (f := cofinite (α := ℕ))
  obtain ⟨y, hyA, hy⟩ := hl z (fun i ↦ (hz i).1.2) (fun i ↦ (hz i).2) hconv l hfree
  have hyK := hK.mem_of_tendsto hy (Eventually.of_forall fun i ↦ (hz i).1.1)
  have hyh (n : ℕ) : b n y = 1 :=
    tendsto_nhds_unique ((hb n).continuousAt.tendsto.comp hy) ((hconv n).mono_left hfree)
  exact Set.disjoint_left.mp hdis hyK ⟨hyA, hyh⟩

/-- The selection hypotheses hold on a compact interval approaching
its excluded endpoint. The constant tests genuinely vary with x. -/
theorem neighbourhood_sequence_example :
    ∃ (A : Set (Set.Icc (0 : ℝ) 1)) (x : Set.Icc (0 : ℝ) 1),
      x ∈ closure A ∧ x ∉ A ∧ x.val = 1 ∧ A.Nonempty ∧
      IsCompact (A ∩ {y | y.val = 1}) := by
  let A : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ico 0 1
  let x : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hA : Subtype.val '' A = Set.Ico (0 : ℝ) 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hy
    · intro y hy
      exact ⟨⟨y, hy.1, hy.2.le⟩, hy, rfl⟩
  refine ⟨A, x, ?_, fun h ↦ (lt_irrefl (1 : ℝ)) h.2, rfl, ?_, ?_⟩
  · rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hA,
      closure_Ico zero_ne_one]
    exact x.property
  · exact ⟨⟨0, le_rfl, zero_le_one⟩, le_rfl, zero_lt_one⟩
  · have hempty : A ∩ {y | y.val = 1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy, hy1⟩
      have hlt : y.val < 1 := hy.2
      exact hlt.ne hy1
    rw [hempty]
    exact isCompact_empty

end Topology

namespace HorizontalComparison.Normalization

variable (P : C.Normalization) (U : TestOverX M)

/-- Paper: Complete IV.1.5.1, p. 389. The horizontal locus is tested
by a countable list of continuous evaluations of nonzero elements of B. -/
theorem enumerate_constants (ρ : ℝ) :
    ∃ b : ℕ → {b : 𝓞 H // b ≠ 0}, Function.Surjective b ∧
      ∀ n, Continuous (fun z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj ↦
        z.basePoint.seminorm (U.test.algebraMapB (b n))) := by
  have : Countable H := Countable.of_moduleFinite (R := ℚ)
  have : Countable (𝓞 H) := (RingOfIntegers.coe_injective (K := H)).countable
  have : Nonempty {b : 𝓞 H // b ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨b, hb⟩ := exists_surjective_nat {b : 𝓞 H // b ≠ 0}
  refine ⟨b, hb, fun n ↦ ?_⟩
  exact (continuous_apply (algebraMap U.test.carrier (P.J U).alg.obj
    (U.test.algebraMapB (b n)))).comp continuous_induced_dom

namespace GraphAffinoid

variable {P U} (L : P.GraphAffinoid U ρ) (X : Approach U ρ)
variable (z : ℕ → RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
variable (t : P.Tail X.family)
variable (Q : PointProduct L.obj (fun i ↦ L.space.symm (z (i + t.start))))

/-- Paper: Complete IV.1.5.1, p. 389. Use Q on the surviving indices.
It receives the tail ring through the extensions of completed residue
fields from the base to J. The original ring maps through the cut. -/
structure ComparisonMap where
  cut : familyTestObj X.family ⟶ familyTestObj (X.family.tail t.start)
  cut_spec : cut.hom.toRingHom = tailRingHom X.family t.start
  incl : familyTestObj (X.family.tail t.start) ⟶ Q.obj
  field : ∀ i, X.family.member (i + t.start) ⟶
    L.obj.atRankOne (L.space.symm (z (i + t.start))) Q.pos Q.lt
  on_base : ∀ i, U.toRankOne (X.x (i + t.start)) X.pos X.lt ≫ field i =
    L.base ≫ L.obj.toRankOne (L.space.symm (z (i + t.start))) Q.pos Q.lt
  on_tail : ∀ i, familyTestProjHom (X.family.tail t.start) i ≫ field i = incl ≫ Q.proj i

namespace ComparisonMap

variable {L X z t Q} (D : L.ComparisonMap X z t Q)

section BoundaryFactorization

private theorem norm_comp_le_memberNorm (A : AdmissibleFamily M ρ) (i : ℕ)
    {S : TestOverX M} (x : RankOneSpectrum S.test (S.pt.coord 1) ρ)
    (f : A.member i ⟶ S.atRankOne x A.hρ₀ A.hρ₁) (a : (A.member i).test.carrier) :
    ‖(show x.CompletedResidueField from f.hom.toRingHom a)‖ ≤ A.memberNorm i a := by
  let r : (A.member i).test.carrier →+* x.CompletedResidueField := f.hom.toRingHom
  let p : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ :=
    { seminorm :=
        { toFun := fun a ↦ ‖r a‖
          map_zero' := by rw [map_zero, norm_zero]
          map_one' := by rw [map_one, norm_one]
          map_mul' := fun a b ↦ by rw [map_mul, norm_mul]
          add_le' := fun a b ↦ by rw [map_add]; exact norm_add_le _ _
          neg' := fun a ↦ by rw [map_neg, norm_neg] }
      continuous_seminorm := by
        have hc : Continuous (r : (A.member i).test.carrier → x.CompletedResidueField) :=
          f.hom.continuous_toRingHom
        exact continuous_norm.comp hc
      le_one_on_plus := fun a ha ↦ f.hom.map_mem_plus a ha
      normalized := by
        have h := congrArg (fun p ↦ p.coord 1) f.map_pt
        have hr : r ((A.member i).pt.coord 1) = x.residueMap (S.pt.coord 1) := by
          exact h.trans (congrFun
            (congrArg DFunLike.coe (x.residueFieldTestHom_toRingHom A.hρ₀ A.hρ₁))
            (S.pt.coord 1))
        exact (congrArg norm hr).trans ((x.norm_residueMap _).trans x.normalized) }
  have hb := (normalizedSpectralNorm_spec (A.member i).test _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 a
  exact le_csSup hb ⟨p, rfl⟩

private theorem horizontalNorm_le_one (A : AdmissibleFamily M ρ)
    (f : HorizontalField H) (hf : f ∈ (horizontalTest H).plus) :
    horizontalNorm H ρ f ≤ 1 := by
  classical
  by_cases hz : f = 0
  · simp only [horizontalNorm, hz, ite_true, zero_le_one]
  have hp := (HorizontalField.mem_powerSeriesSubring_iff H f).mp hf
  obtain ⟨p, hp⟩ := hp
  have hval : Valued.v (HorizontalField.toLaurentSeries H f) ≤ 1 :=
    (LaurentSeries.val_le_one_iff_eq_coe H _).mpr
      ⟨p, (HorizontalField.toLaurentSeries_ofPowerSeries H p).symm.trans
        (congrArg (HorizontalField.toLaurentSeries H) hp)⟩
  have hn : 0 ≤ (HorizontalField.toLaurentSeries H f).order := by
    by_contra! h
    have hc := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero H (D := 0)).mp
      (by simpa only [neg_zero, WithZero.exp_zero] using hval) _ h
    exact hz ((HorizontalField.toLaurentSeries H).injective (by
      rw [map_zero]
      exact HahnSeries.coeff_order_eq_zero.mp hc))
  rw [horizontalNorm, ite_eq_right hz]
  exact zpow_le_one₀ A.hρ₀ A.hρ₁.le hn

open scoped Pointwise in
private theorem continuous_of_norm_unitBall {B K : Type*} [CommRing B] [NormedField K]
    {S : UniformTateTest B} (f : S.carrier →+* K)
    (hplus : ∀ a ∈ S.plus, ‖f a‖ ≤ 1) (u : S.carrierˣ) (hu : ‖f u‖ < 1) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  show Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hu
  have hN : (u ^ n) • (S.plus : Set S.carrier) ∈ 𝓝 (0 : S.carrier) :=
    (S.isOpen_plus.smul (u ^ n)).mem_nhds ⟨0, S.plus.zero_mem, smul_zero _⟩
  refine mem_of_superset hN ?_
  rintro _ ⟨a, ha, rfl⟩
  show dist (f ((u ^ n) • a)) 0 < ε
  have he : (u ^ n) • a = (u : S.carrier) ^ n * a := by
    exact congrArg (fun v : S.carrier ↦ v * a) (map_pow (Units.coeHom S.carrier) u n)
  rw [he, dist_zero_right, map_mul, map_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hplus a ha)).trans_lt hn

private theorem lift_bounded_family_map {K : Type u} [NormedField K]
    (A : AdmissibleFamily M ρ) (r : FamilyTestRing A →+* K)
    (hker : RingHom.ker (familyTestToHorizontal A).toRingHom ≤ RingHom.ker r)
    (hbound : ∀ a, ‖r a‖ ≤ BoundedProduct.norm A a.val) :
    ∃ f : HorizontalField H →+* K,
      (∀ a, f ((familyTestToHorizontal A).toRingHom a) = r a) ∧
      ∀ y, ‖f y‖ ≤ horizontalNorm H ρ y := by
  let π := (familyTestToHorizontal A).toRingHom
  let f : HorizontalField H →+* K :=
    π.liftOfSurjective (familyTestToHorizontal_spec A).2.1 ⟨r, hker⟩
  have hf (a : FamilyTestRing A) : f (π a) = r a := RingHom.liftOfSurjective_comp_apply ..
  refine ⟨f, hf, fun y ↦ ?_⟩
  rw [← (familyBoundaryMap_spec A).2.2.1 y, quotientNorm]
  apply le_csInf
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (familyBoundaryMap A y)
    exact ⟨_, b, hb, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    let a : FamilyTestRing A := ⟨b, y, hb.symm⟩
    have ha : π a = y := (familyBoundaryMap_spec A).2.2.2
      (((familyTestToHorizontal_spec A).1 a).trans hb)
    exact (congrArg (fun y ↦ ‖f y‖) ha.symm).trans_le
      ((congrArg norm (hf a)).trans_le (hbound a))

end BoundaryFactorization

/-- Paper: Complete IV.1.5.1, p. 389. At a free ultrafilter the map
from R kills the null ideal, inducing the horizontal tower. -/
theorem free_boundary (l : Ultrafilter ℕ) (hl : l.toFilter ≤ cofinite) :
    ∃ φ : horizontalTestObj M ⟶ Q.obj.atRankOne (Q.point l) Q.pos Q.lt,
      D.incl ≫ Q.obj.toRankOne (Q.point l) Q.pos Q.lt =
        familyTestToHorizontalHom (X.family.tail t.start) ≫ φ := by
  let A := X.family.tail t.start
  let q := Q.point l
  let π := (familyTestToHorizontal A).toRingHom
  let r : FamilyTestRing A →+* q.CompletedResidueField := q.residueMap.comp D.incl.hom.toRingHom
  have hcoord (i : ℕ) (a : FamilyTestRing A) :
      ‖Q.coord i (D.incl.hom.toRingHom a)‖ ≤ A.memberNorm i (a.val.val i) := by
    have h := RingHom.congr_fun
      (congrArg (fun φ ↦ φ.hom.toRingHom) (D.on_tail i)) a
    exact (congrArg (fun x : (L.space.symm (z (i + t.start))).CompletedResidueField ↦ ‖x‖)
      h.symm).trans_le (norm_comp_le_memberNorm A i _ (D.field i) (a.val.val i))
  have hker : RingHom.ker π ≤ RingHom.ker r := by
    intro a ha
    have hn : Tendsto (fun i ↦ A.memberNorm i (a.val.val i)) cofinite (𝓝 0) :=
      ((familyTestToHorizontal_spec A).2.2 a).mp ha
    have hz := le_of_tendsto_of_tendsto' (Q.point_spec l (D.incl.hom.toRingHom a))
      (hn.mono_left hl) (fun i ↦ hcoord i a)
    exact norm_eq_zero.mp (le_antisymm ((q.norm_residueMap _).trans_le hz) (norm_nonneg _))
  have hbound (a : FamilyTestRing A) : ‖r a‖ ≤ BoundedProduct.norm A a.val := by
    show ‖q.residueMap (D.incl.hom.toRingHom a)‖ ≤ _
    rw [q.norm_residueMap]
    apply le_of_tendsto (Q.point_spec l (D.incl.hom.toRingHom a))
    obtain ⟨b, hb⟩ := a.val.property
    exact Eventually.of_forall fun i ↦ (hcoord i a).trans
      (le_csSup ⟨b, Set.forall_mem_range.mpr hb⟩ ⟨i, rfl⟩)
  obtain ⟨f₀, hf₀, hn⟩ := lift_bounded_family_map A r hker hbound
  let f : (horizontalTest H).carrier →+* q.CompletedResidueField := f₀
  have hf (a : FamilyTestRing A) : f (π a) = r a := hf₀ a
  have hφplus (a : HorizontalField H) (ha : a ∈ (horizontalTest H).plus) : ‖f a‖ ≤ 1 :=
    (hn a).trans (horizontalNorm_le_one A a ha)
  have hπ (n : ℕ+) : π ((familyTestObj A).pt.coord n) = (horizontalPoint M).coord n :=
    congrArg (fun p ↦ p.coord n) (familyTestObj_spec A).2
  have hr (n : ℕ+) : r ((familyTestObj A).pt.coord n) = q.residueMap (Q.obj.pt.coord n) :=
    congrArg q.residueMap (congrArg (fun p ↦ p.coord n) D.incl.map_pt)
  have hh (n : ℕ+) : f ((horizontalPoint M).coord n) = q.residueMap (Q.obj.pt.coord n) :=
    (congrArg f (hπ n).symm).trans ((hf _).trans (hr n))
  have hunit : IsUnit ((horizontalPoint M).coord 1) := by
    have hne : (horizontalPoint M).coord 1 ≠ 0 := by
      intro h
      have h' := congrArg (fun a : q.CompletedResidueField ↦ ‖a‖) (hh 1)
      rw [h, map_zero, norm_zero, q.norm_residueMap, q.normalized] at h'
      exact Q.pos.ne' h'.symm
    exact (@isUnit_iff_ne_zero (HorizontalField H) _ _).mpr hne
  let ψ : (horizontalTestObj M).test ⟶ (Q.obj.atRankOne q Q.pos Q.lt).test :=
    { toRingHom := f
      continuous_toRingHom :=
        continuous_of_norm_unitBall f hφplus hunit.unit (by
          rw [hunit.unit_spec, hh, q.norm_residueMap, q.normalized]
          exact Q.lt)
      map_mem_plus := hφplus
      commutes := RingHom.ext fun b ↦
        (congrArg f (RingHom.congr_fun (familyTestToHorizontal A).commutes b).symm).trans
          ((hf _).trans (congrArg q.residueMap (RingHom.congr_fun D.incl.hom.commutes b))) }
  refine ⟨⟨ψ, PuncturedTowerPoint.ext (funext fun n ↦ ?_)⟩, ?_⟩
  · exact (hh n).trans (congrArg (fun k ↦ k (Q.obj.pt.coord n))
      (q.residueFieldTestHom_toRingHom Q.pos Q.lt)).symm
  · apply TestOverX.Hom.ext
    apply UniformTateTest.Hom.ext
    apply RingHom.ext
    intro a
    exact (congrArg (fun k ↦ k (D.incl.hom.toRingHom a))
      (q.residueFieldTestHom_toRingHom Q.pos Q.lt)).trans (hf a).symm

/-- Paper: Complete IV.1.5.1, p. 389. The given J-point over Q viewed
as a point of the isomorphism scheme over the original family ring. -/
theorem tautological_exists :
    letI := (L.base ≫ Q.eval).hom.toRingHom.toAlgebra
    letI := (D.cut ≫ D.incl).hom.toRingHom.toAlgebra
    ∃! τ : (P.J (familyTestObj X.family)).alg.obj →ₐ[(familyTestObj X.family).test.carrier]
        Q.obj.test.carrier,
      ∃ a : (P.J U).alg.obj →ₐ[U.test.carrier] Q.obj.test.carrier,
        (∀ e, a e = L.evaluate (fun i ↦ z (i + t.start)) Q e) ∧
        (P.J (familyTestObj X.family)).points (D.cut ≫ D.incl) τ =
          (P.J U).points (L.base ≫ Q.eval) a := by
  let : Algebra U.test.carrier Q.obj.test.carrier := (L.base ≫ Q.eval).hom.toRingHom.toAlgebra
  let : Algebra (familyTestObj X.family).test.carrier Q.obj.test.carrier :=
    (D.cut ≫ D.incl).hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier L.obj.test.carrier := L.base.hom.toRingHom.toAlgebra
  let a : (P.J U).alg.obj →ₐ[U.test.carrier] Q.obj.test.carrier :=
    { L.evaluate (fun i ↦ z (i + t.start)) Q with
      commutes' := fun r ↦ (L.evaluate_apply _ Q _).trans
        (congrArg Q.eval.hom.toRingHom (L.equiv.commutes r)) }
  let b := (P.J U).points (L.base ≫ Q.eval) a
  let e := (P.J (familyTestObj X.family)).points (D.cut ≫ D.incl)
  refine ⟨e.symm b, ⟨a, fun _ ↦ rfl, e.apply_symm_apply b⟩, ?_⟩
  rintro τ ⟨a', ha', hτ⟩
  have ha : a' = a := AlgHom.ext ha'
  exact e.injective ((hτ.trans (congrArg _ ha)).trans (e.apply_symm_apply b).symm)

/-- Paper: Complete IV.1.5.1, p. 389. Equality on Q between the given
point of J and the extension from R, evaluated on every element of J_R. -/
@[expose] def locus : Set (RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ) :=
  {q | ∀ e, q.seminorm (D.tautological_exists.exists.choose.toFun e -
    D.incl.hom.toRingHom (t.lift.toFun e)) = 0}

section Equalizer

private theorem isClopen_algHom_locus {B R E : Type*} [CommRing B] [CommRing R] [CommRing E]
    [Algebra R E] [Algebra.Etale R E] [Module.Finite R E]
    (S : UniformTateTest B) (ϖ : S.carrier) (r : ℝ) [Algebra R S.carrier]
    (s t : E →ₐ[R] S.carrier) :
    IsClopen {q : RankOneSpectrum S ϖ r | ∀ e, q.seminorm (s e - t e) = 0} := by
  let d := Algebra.FormallyUnramified.equalizerIdempotent s t
  have hd := Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent s t
  have heq : {q : RankOneSpectrum S ϖ r | ∀ e, q.seminorm (s e - t e) = 0} =
      {q | q.seminorm d = 1} := by
    ext q
    let : Algebra R q.CompletedResidueField :=
      (q.residueMap.comp (algebraMap R S.carrier)).toAlgebra
    let ev : S.carrier →ₐ[R] q.CompletedResidueField := { q.residueMap with commutes' := fun _ ↦ rfl }
    have hzero (e : E) : q.seminorm (s e - t e) = 0 ↔ ev (s e) = ev (t e) := by
      rw [← q.norm_residueMap, norm_eq_zero, map_sub, sub_eq_zero]
      rfl
    have hs : (∀ e, q.seminorm (s e - t e) = 0) ↔ ev.comp s = ev.comp t :=
      ⟨fun h ↦ AlgHom.ext fun e ↦ (hzero e).mp (h e),
        fun h e ↦ (hzero e).mpr (DFunLike.congr_fun h e)⟩
    have hmap : Algebra.FormallyUnramified.equalizerIdempotent (ev.comp s) (ev.comp t) = ev d :=
      (Algebra.FormallyUnramified.map_equalizerIdempotent s t ev).symm
    have h01 : ev d = 0 ∨ ev d = 1 := by
      have h := (hd.map ev).eq
      exact (mul_eq_zero.mp (by rw [mul_sub, mul_one, h, sub_self] :
        ev d * (ev d - 1) = 0)).imp_right sub_eq_zero.mp
    change (∀ e, q.seminorm (s e - t e) = 0) ↔ q.seminorm d = 1
    rw [hs, ← Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff, hmap, ← q.norm_residueMap]
    change ev d = 1 ↔ ‖ev d‖ = 1
    rcases h01 with h | h <;> simp only [h, norm_zero, norm_one, zero_ne_one]
  have hcont : Continuous (fun q : RankOneSpectrum S ϖ r ↦ q.seminorm d) :=
    (continuous_apply d).comp continuous_induced_dom
  have hcompl : {q : RankOneSpectrum S ϖ r | q.seminorm d = 1} =
      {q | q.seminorm d = 0}ᶜ := by
    ext q
    have h := (hd.map q.seminorm).eq
    change q.seminorm d = 1 ↔ q.seminorm d ≠ 0
    have h' : q.seminorm d * (q.seminorm d - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    exact ⟨fun h1 ↦ h1 ▸ one_ne_zero, fun hn ↦ sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hn)⟩
  rw [heq]
  exact ⟨isClosed_eq hcont continuous_const, hcompl ▸ (isClosed_eq hcont continuous_const).isOpen_compl⟩

end Equalizer

/-- Paper: Complete IV.1.5.1, p. 389. The finite étale diagonal makes the equality locus clopen. -/
theorem clopen : IsClopen D.locus := by
  let : Algebra (familyTestObj X.family).test.carrier Q.obj.test.carrier :=
    (D.cut ≫ D.incl).hom.toRingHom.toAlgebra
  let : Algebra (familyTestObj X.family).test.carrier (FamilyTestRing (X.family.tail t.start)) :=
    (tailRingHom X.family t.start).toAlgebra
  let s := D.tautological_exists.exists.choose
  let t' : (P.J (familyTestObj X.family)).alg.obj →ₐ[(familyTestObj X.family).test.carrier]
      Q.obj.test.carrier :=
    { D.incl.hom.toRingHom.comp t.lift.toRingHom with
      commutes' := fun a ↦
        (congrArg D.incl.hom.toRingHom (t.lift.commutes a)).trans
          (congrArg (fun r ↦ D.incl.hom.toRingHom (r a)) D.cut_spec.symm) }
  have hs (e : (P.J (familyTestObj X.family)).alg.obj) :
      D.tautological_exists.exists.choose.toFun e = s e := rfl
  have ht (e : (P.J (familyTestObj X.family)).alg.obj) :
      D.incl.hom.toRingHom (t.lift.toFun e) = t' e := rfl
  have he : D.locus = {q | ∀ e, q.seminorm (s e - t' e) = 0} := by
    ext q
    exact forall_congr' fun e ↦ by
      rw [← hs, ← ht]
  exact he.symm ▸ isClopen_algHom_locus Q.obj.test (Q.obj.pt.coord 1) ρ s t'

section PointComparison

private theorem changeCover_tmul {S T : TestOverX M} (f : S ⟶ T)
    (b : T.test.carrier) (s : (C.Y.cover.alg S).obj) :
    letI := f.hom.toRingHom.toAlgebra
    baseChangeHom M f (C.Y.cover.pullbackMap f) (C.Y.cover.pullbackMap_algebraMap f)
        (b ⊗ₜ[S.test.carrier] s) =
      algebraMap T.test.carrier (C.Y.cover.alg T).obj b * C.Y.cover.pullbackMap f s := by
  let : Algebra S.test.carrier T.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra S.test.carrier (C.Y.cover.alg T).obj :=
    ((algebraMap T.test.carrier (C.Y.cover.alg T).obj).comp f.hom.toRingHom).toAlgebra
  have : IsScalarTower S.test.carrier T.test.carrier (C.Y.cover.alg T).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

private theorem points_postcomp {S T V : TestOverX M} (f : S ⟶ T) (g : T ⟶ V)
    (a : letI := f.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] T.test.carrier)
    (s : P.P.V.unop.obj) :
    letI := T.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    letI := f.hom.toRingHom.toAlgebra
    letI := (f ≫ g).hom.toRingHom.toAlgebra
    let g' : T.test.carrier →ₐ[S.test.carrier] V.test.carrier :=
      { g.hom.toRingHom with commutes' := fun _ ↦ rfl }
    C.Y.cover.pullbackMap g ((P.J S).points f a (1 ⊗ₜ[𝓞 H] s)) =
      (P.J S).points (f ≫ g) (g'.comp a) (1 ⊗ₜ[𝓞 H] s) := by
  let : Algebra (𝓞 H) S.test.carrier := S.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) T.test.carrier := T.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) V.test.carrier := V.test.algebraMapB.toAlgebra
  let : Algebra S.test.carrier T.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra S.test.carrier V.test.carrier := (f ≫ g).hom.toRingHom.toAlgebra
  let g' : T.test.carrier →ₐ[S.test.carrier] V.test.carrier :=
    { g.hom.toRingHom with commutes' := fun _ ↦ rfl }
  dsimp only
  rw [(P.J S).points_spec f a s, (P.J S).points_spec (f ≫ g) (g'.comp a) s,
    ← (P.J S).natural g' a s]
  generalize (P.J S).classify T.test.carrier a
    (1 ⊗ₜ[S.test.carrier] (1 ⊗ₜ[𝓞 H] s)) = e
  induction e using TensorProduct.inductionOn with
  | tmul b e =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, changeCover_tmul, changeCover_tmul,
        map_mul]
      exact congrArg₂ (· * ·)
        (RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap g) b)
        (RingHom.congr_fun (C.Y.cover.pullbackMap_comp f g) e).symm
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem coverPoints_ext {V : TestOverX M}
    (e₁ e₂ : letI := V.test.algebraMapB.toAlgebra
      (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier] (C.Y.cover.alg V).obj)
    (h : letI := V.test.algebraMapB.toAlgebra
      ∀ s : P.P.V.unop.obj, e₁ (1 ⊗ₜ[𝓞 H] s) = e₂ (1 ⊗ₜ[𝓞 H] s)) : e₁ = e₂ := by
  let : Algebra (𝓞 H) V.test.carrier := V.test.algebraMapB.toAlgebra
  ext a : 1
  induction a using TensorProduct.inductionOn with
  | tmul b s =>
      have hs (e : (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier]
          (C.Y.cover.alg V).obj) :
          e (b ⊗ₜ[𝓞 H] s) = algebraMap V.test.carrier (C.Y.cover.alg V).obj b *
            e (1 ⊗ₜ[𝓞 H] s) := by
        rw [← e.commutes, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.algebraMap_self_apply, mul_one, one_mul]
      rw [hs, hs, h]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem points_maps_eq_iff {S V : TestOverX M} (f g : S ⟶ V) (h : f = g)
    (a : letI := f.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier)
    (b : letI := g.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier) :
    letI := V.test.algebraMapB.toAlgebra
    (∀ e, a e = b e) ↔
      ∀ s : P.P.V.unop.obj, (P.J S).points f a (1 ⊗ₜ[𝓞 H] s) =
        (P.J S).points g b (1 ⊗ₜ[𝓞 H] s) := by
  subst g
  let : Algebra (𝓞 H) V.test.carrier := V.test.algebraMapB.toAlgebra
  let : Algebra S.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
  exact ⟨fun h s ↦ congrArg (fun a ↦ (P.J S).points f a (1 ⊗ₜ[𝓞 H] s)) (AlgHom.ext h),
    fun h ↦ DFunLike.congr_fun ((P.J S).points f |>.injective (coverPoints_ext _ _ h))⟩

private theorem points_agree_iff {S T T' V : TestOverX M} {f : S ⟶ T} {g : T ⟶ V}
    {f' : S ⟶ T'} {g' : T' ⟶ V} (h : f ≫ g = f' ≫ g')
    (a : letI := f.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] T.test.carrier)
    (b : letI := f'.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] T'.test.carrier) :
    letI := T.test.algebraMapB.toAlgebra
    letI := T'.test.algebraMapB.toAlgebra
    (∀ e, g.hom.toRingHom (a e) = g'.hom.toRingHom (b e)) ↔
      ∀ s : P.P.V.unop.obj,
        C.Y.cover.pullbackMap g ((P.J S).points f a (1 ⊗ₜ[𝓞 H] s)) =
          C.Y.cover.pullbackMap g' ((P.J S).points f' b (1 ⊗ₜ[𝓞 H] s)) := by
  let : Algebra S.test.carrier T.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra S.test.carrier T'.test.carrier := f'.hom.toRingHom.toAlgebra
  let a' : letI := (f ≫ g).hom.toRingHom.toAlgebra
      (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier := by
    let : Algebra S.test.carrier V.test.carrier := (f ≫ g).hom.toRingHom.toAlgebra
    exact { toRingHom := g.hom.toRingHom.comp a.toRingHom
            commutes' := fun b ↦ congrArg g.hom.toRingHom (a.commutes b) }
  let b' : letI := (f' ≫ g').hom.toRingHom.toAlgebra
      (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier := by
    let : Algebra S.test.carrier V.test.carrier := (f' ≫ g').hom.toRingHom.toAlgebra
    exact { toRingHom := g'.hom.toRingHom.comp b.toRingHom
            commutes' := fun r ↦ congrArg g'.hom.toRingHom (b.commutes r) }
  refine (points_maps_eq_iff _ _ h a' b').trans ?_
  exact forall_congr' fun s ↦
    ⟨fun hs ↦ (points_postcomp f g a s).trans (hs.trans (points_postcomp f' g' b s).symm),
      fun hs ↦ (points_postcomp f g a s).symm.trans (hs.trans (points_postcomp f' g' b s))⟩

end PointComparison

section NormComparison

private theorem extendResidue {B K : Type*} [CommRing B] [NormedField K] [CompleteSpace K]
    {S : UniformTateTest B} {ϖ : S.carrier} {ρ : ℝ}
    (x : RankOneSpectrum S ϖ ρ) (f : S.carrier →+* K)
    (hf : ∀ a, ‖f a‖ = x.seminorm a) :
    ∃ g : x.CompletedResidueField →+* K,
      Isometry g ∧ ∀ a, g (x.residueMap a) = f a := by
  have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
  let R := S.carrier ⧸ x.kerIdeal
  let p : S.carrier →+* R := Ideal.Quotient.mk _
  let q : R →+* K := Ideal.Quotient.lift x.kerIdeal f
    (fun a ha ↦ norm_eq_zero.mp ((hf a).trans ((x.mem_kerIdeal_iff a).mp ha)))
  have hq (a : S.carrier) : q (p a) = f a := Ideal.Quotient.lift_mk _ _ _
  have hqi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    intro ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (x.mem_kerIdeal_iff a).mpr
    rw [← hf, ← hq, ha, norm_zero]
  let F := FractionRing R
  let qF : F →+* K := IsFractionRing.lift hqi
  have hqF (a : S.carrier) : qF (algebraMap R F (p a)) = f a :=
    (IsFractionRing.lift_algebraMap hqi _).trans (hq a)
  have hn (v : F) : ‖qF v‖ = x.residueAbs v := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R v
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [map_div₀, norm_div, map_div₀, hqF, hqF, hf, hf,
      x.residueAbs_apply, x.residueAbs_apply]
  let g₀ : WithAbs x.residueAbs →+* K := qF.comp (WithAbs.equiv _).toRingHom
  have hg₀ : Isometry g₀ := (AddMonoidHomClass.isometry_iff_norm g₀).mpr fun a ↦
    (hn a.ofAbs).trans (WithAbs.norm_eq_apply_ofAbs _ _).symm
  let j : WithAbs x.residueAbs →+* x.CompletedResidueField :=
    x.residueFracMap.comp (WithAbs.equiv _).toRingHom
  have hj : Isometry j := (AddMonoidHomClass.isometry_iff_norm j).mpr fun a ↦
    (x.norm_residueFracMap a.ofAbs).trans (WithAbs.norm_eq_apply_ofAbs _ _).symm
  have hd : DenseRange j := by
    show Dense (Set.range (x.residueFracMap ∘ WithAbs.equiv x.residueAbs))
    rw [(WithAbs.equiv x.residueAbs).surjective.range_comp]
    exact x.denseRange_residueFracMap
  let g := IsDenseInducing.extendRingHom hj.isUniformInducing hd hg₀.uniformContinuous
  have hgc := IsDenseInducing.continuous_extendRingHom hj.isUniformInducing hd hg₀.uniformContinuous
  have hspec := IsDenseInducing.extendRingHom_eq hj.isUniformInducing hd hg₀.uniformContinuous
  refine ⟨g, (AddMonoidHomClass.isometry_iff_norm g).mpr ?_, fun a ↦ ?_⟩
  · have h : (fun a ↦ ‖g a‖) = (fun a ↦ ‖a‖) :=
      hd.equalizer (continuous_norm.comp hgc) continuous_norm (funext fun a ↦
        (congrArg norm (hspec a)).trans ((hg₀.norm_map_of_map_zero (map_zero g₀) a).trans
          (hj.norm_map_of_map_zero (map_zero j) a).symm))
    exact congrFun h
  · rw [← x.residueFracMap_mk a]
    exact (hspec (WithAbs.toAbs _ (algebraMap R F (p a)))).trans (hqF a)

private theorem ringMaps_eq_of_norms {B E K : Type*} [CommRing B] [CommRing E] [NormedField K]
    {S : UniformTateTest B} {ϖ : S.carrier} {r : ℝ} [Algebra S.carrier E]
    (x : RankOneSpectrum S ϖ r) (f : E →+* K) (a : E →+* x.CompletedResidueField)
    (k : x.CompletedResidueField →+* K) (hk : ∀ y, ‖k y‖ = ‖y‖)
    (hf : ∀ b, f (algebraMap S.carrier E b) = k (x.residueMap b))
    (ha : ∀ b, a (algebraMap S.carrier E b) = x.residueMap b)
    (hn : ∀ e, ‖f e‖ = ‖a e‖) (e : E) : f e = k (a e) := by
  have hc : Continuous k := ((AddMonoidHomClass.isometry_iff_norm k).mpr hk).continuous
  have he : (fun b ↦ ‖f e - k b‖) = (fun b ↦ ‖a e - b‖) := by
    refine x.denseRange_residueFracMap.equalizer (continuous_const.sub hc).norm
      (continuous_const.sub continuous_id).norm (funext fun t ↦ ?_)
    have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
    let A := S.carrier ⧸ x.kerIdeal
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective A t
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hc' : x.residueMap c ≠ 0 := by
      rw [← x.residueFracMap_mk]
      exact (map_ne_zero x.residueFracMap).mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc)
    have h := hn (e * algebraMap S.carrier E c - algebraMap S.carrier E b)
    simp only [map_sub, map_mul, hf, ha] at h
    have hb := x.residueFracMap_mk b
    have hc := x.residueFracMap_mk c
    simp only [Function.comp_apply, map_div₀]
    rw [show x.residueFracMap (algebraMap A (FractionRing A) (Ideal.Quotient.mk _ b)) =
      x.residueMap b from hb,
      show x.residueFracMap (algebraMap A (FractionRing A) (Ideal.Quotient.mk _ c)) =
        x.residueMap c from hc]
    have he₁ := div_mul_eq_mul_div (f e) (k (x.residueMap c)) (k (x.residueMap c))
    have h₁ := mul_div_cancel_right₀ (f e) ((map_ne_zero k).mpr hc')
    have h₂ := mul_div_cancel_right₀ (a e) hc'
    calc
      _ = ‖(f e * k (x.residueMap c) - k (x.residueMap b)) / k (x.residueMap c)‖ := by
        rw [sub_div, h₁]
      _ = ‖(a e * x.residueMap c - x.residueMap b) / x.residueMap c‖ := by
        rw [norm_div, norm_div, h, hk]
      _ = _ := by rw [sub_div, h₂]
  have h := congrFun he (a e)
  rw [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h
  exact h

private theorem graph_iff_ringMaps {K : Type u} [NormedField K]
    (y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
    (hx : y.basePoint = x)
    (f : (P.J U).alg.obj →+* K) (k : x.CompletedResidueField →+* K) (hk : ∀ b, ‖k b‖ = ‖b‖)
    (hf : ∀ b, f (algebraMap U.test.carrier (P.J U).alg.obj b) = k (x.residueMap b))
    (hy : ∀ e, ‖f e‖ = y.seminorm e) :
    y ∈ P.graph U hρ hρ' ↔ ∀ e, f e = k (P.prescribedPoint U x hρ hρ' e) := by
  let : Algebra U.test.carrier x.CompletedResidueField := x.residueMap.toAlgebra
  let a := P.prescribedPoint U x hρ hρ'
  constructor
  · rintro ⟨w, hw⟩
    have hwx : w = x := by
      let : Algebra U.test.carrier w.CompletedResidueField := w.residueMap.toAlgebra
      refine RankOneSpectrum.ext (MulRingSeminorm.ext fun b ↦ ?_)
      have hb := (P.prescribedPoint U w hρ hρ').commutes b
      calc
        _ = ‖w.residueMap b‖ := (w.norm_residueMap b).symm
        _ = ‖P.prescribedPoint U w hρ hρ' (algebraMap U.test.carrier (P.J U).alg.obj b)‖ :=
          congrArg norm hb.symm
        _ = y.basePoint.seminorm b :=
          (w.liftPoint_seminorm _ _).symm.trans (congrArg (fun q ↦ q.basePoint.seminorm b) hw)
        _ = _ := congrArg (fun q ↦ q.seminorm b) hx
    subst w
    exact ringMaps_eq_of_norms x f a.toRingHom k hk hf a.commutes fun e ↦
      (hy e).trans ((congrArg (fun q ↦ q.seminorm e) hw).symm.trans
        (x.liftPoint_seminorm a e))
  · intro h
    exact ⟨x, RankOneSpectrumOver.ext (MulRingSeminorm.ext fun e ↦
      (x.liftPoint_seminorm a e).trans ((hk (a e)).symm.trans
        ((congrArg norm (h e)).symm.trans (hy e))))⟩

end NormComparison

section CoordinateComparison

-- Identify the old index of a surviving projection before comparing the two field points.
private theorem tail_value {A : AdmissibleFamily M ρ} (t : P.Tail A)
    (i : ℕ) (hi : t.start ≤ i + t.start) (e : (P.J (familyTestObj A)).alg.obj) :
    (((P.J (familyTestObj A)).points (familyTestProjHom A (i + t.start))).symm
      (t.atIndex (i + t.start) hi)).toFun e =
    (familyTestProj (A.tail t.start) i).toRingHom (t.lift.toFun e) := by
  exact eq_of_heq ((heq_of_eq (t.atIndex_spec (i + t.start) hi e)).trans
    ((cast_heq _ _).trans (congr_arg_heq
      (fun j ↦ (familyTestProj (A.tail t.start) j).toRingHom (t.lift.toFun e))
      (Nat.add_sub_cancel i t.start))))

private theorem cut_proj (i : ℕ) :
    (D.cut ≫ D.incl) ≫ Q.proj i = familyTestProjHom X.family (i + t.start) ≫ D.field i := by
  have hc : D.cut ≫ familyTestProjHom (X.family.tail t.start) i =
      familyTestProjHom X.family (i + t.start) := by
    refine TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun r ↦ ?_))
    exact (congrArg (fun f ↦ (familyTestProj (X.family.tail t.start) i).toRingHom (f r))
      D.cut_spec).trans ((subfamilyRingHom_spec X.family (fun j ↦ j + t.start) _).1 r i)
  exact (Category.assoc _ _ _).trans ((congrArg (D.cut ≫ ·) (D.on_tail i).symm).trans
    ((Category.assoc D.cut (familyTestProjHom (X.family.tail t.start) i) (D.field i)).symm.trans
      (congrArg (· ≫ D.field i) hc)))

private theorem locus_at_coordinate (i : ℕ) (hi : t.start ≤ i + t.start) :
    letI := Q.obj.test.algebraMapB.toAlgebra
    letI := (X.family.member (i + t.start)).test.algebraMapB.toAlgebra
    Q.point (pure i) ∈ D.locus ↔ ∀ s : P.P.V.unop.obj,
      C.Y.cover.pullbackMap (Q.proj i) ((P.J (familyTestObj X.family)).points (D.cut ≫ D.incl)
        D.tautological_exists.exists.choose (1 ⊗ₜ[𝓞 H] s)) =
      C.Y.cover.pullbackMap (D.field i) (t.atIndex (i + t.start) hi (1 ⊗ₜ[𝓞 H] s)) := by
  let A := X.family
  let R := familyTestObj A
  let p := familyTestProjHom A (i + t.start)
  let : Algebra R.test.carrier Q.obj.test.carrier := (D.cut ≫ D.incl).hom.toRingHom.toAlgebra
  let : Algebra R.test.carrier (FamilyTestRing (A.tail t.start)) := (tailRingHom A t.start).toAlgebra
  let : Algebra R.test.carrier (A.member (i + t.start)).test.carrier := p.hom.toRingHom.toAlgebra
  let τ := D.tautological_exists.exists.choose
  let b := ((P.J R).points p).symm (t.atIndex (i + t.start) hi)
  have hn (r : Q.obj.test.carrier) : (Q.point (pure i)).seminorm r = ‖Q.coord i r‖ :=
    tendsto_nhds_unique (Q.point_spec (pure i) r)
      (Ultrafilter.coe_pure i ▸ tendsto_pure_nhds (fun j ↦ ‖Q.coord j r‖) i)
  have hp (e : (P.J R).alg.obj) : Q.coord i (D.incl.hom.toRingHom (t.lift e)) =
      (D.field i).hom.toRingHom (b e) :=
    (RingHom.congr_fun (congrArg (fun φ ↦ φ.hom.toRingHom) (D.on_tail i)) (t.lift e)).symm.trans
      (congrArg (D.field i).hom.toRingHom (tail_value t i hi e).symm)
  have hloc : Q.point (pure i) ∈ D.locus ↔ ∀ e, Q.coord i (τ e) = (D.field i).hom.toRingHom (b e) := by
    refine forall_congr' fun e ↦ ?_
    rw [hn, norm_eq_zero, map_sub, sub_eq_zero]
    exact ⟨fun h ↦ h.trans (hp e), fun h ↦ h.trans (hp e).symm⟩
  refine hloc.trans ((points_agree_iff (P := P) (D.cut_proj i) τ b).trans ?_)
  exact forall_congr' fun s ↦ by rw [(P.J R).points p |>.apply_symm_apply]

-- The base seminorm determines the norm on the dense residue fraction field.
private theorem norm_on_completion {B K : Type*} [CommRing B] [NormedField K]
    {S : UniformTateTest B} {ϖ : S.carrier} {r : ℝ} (x : RankOneSpectrum S ϖ r)
    (k : x.CompletedResidueField →+* K) (hc : Continuous k)
    (hn : ∀ b, ‖k (x.residueMap b)‖ = x.seminorm b) (a : x.CompletedResidueField) :
    ‖k a‖ = ‖a‖ := by
  have he : (fun b ↦ ‖k b‖) = (fun b ↦ ‖b‖) := by
    refine x.denseRange_residueFracMap.equalizer hc.norm continuous_norm (funext fun t ↦ ?_)
    have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
    obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective (S.carrier ⧸ x.kerIdeal) t
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    simp only [Function.comp_apply, map_div₀, norm_div, x.residueFracMap_mk, hn, x.norm_residueMap]
  exact congrFun he a

private theorem graph_at_coordinate (i : ℕ) (hz : (z (i + t.start)).basePoint = X.x (i + t.start))
    (a : letI := (L.base ≫ Q.eval).hom.toRingHom.toAlgebra
      (P.J U).alg.obj →ₐ[U.test.carrier] Q.obj.test.carrier)
    (ha : ∀ e, a e = L.evaluate (fun j ↦ z (j + t.start)) Q e) :
    letI := Q.obj.test.algebraMapB.toAlgebra
    letI := (U.atRankOne (X.x (i + t.start)) X.pos X.lt).test.algebraMapB.toAlgebra
    z (i + t.start) ∈ P.graph U X.pos X.lt ↔ ∀ s : P.P.V.unop.obj,
      C.Y.cover.pullbackMap (Q.proj i) ((P.J U).points (L.base ≫ Q.eval) a (1 ⊗ₜ[𝓞 H] s)) =
      C.Y.cover.pullbackMap (D.field i) (P.prescribedAt U (X.x (i + t.start)) X.pos X.lt
        (1 ⊗ₜ[𝓞 H] s)) := by
  let x := X.x (i + t.start)
  let y := z (i + t.start)
  let u := U.toRankOne x X.pos X.lt
  let : Algebra U.test.carrier Q.obj.test.carrier := (L.base ≫ Q.eval).hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (U.atRankOne x X.pos X.lt).test.carrier := u.hom.toRingHom.toAlgebra
  let f := (Q.coord i).comp a.toRingHom
  let k : x.CompletedResidueField →+* (L.space.symm y).CompletedResidueField :=
    (D.field i).hom.toRingHom
  have hbase : (L.base ≫ Q.eval) ≫ Q.proj i = u ≫ D.field i :=
    (Category.assoc _ _ _).trans ((congrArg (L.base ≫ ·) (Q.eval_proj i)).trans (D.on_base i).symm)
  have hf (b : U.test.carrier) : f (algebraMap U.test.carrier (P.J U).alg.obj b) =
      k (x.residueMap b) :=
    (congrArg (Q.coord i) (a.commutes b)).trans
      ((RingHom.congr_fun (congrArg (fun φ ↦ φ.hom.toRingHom) hbase) b).trans
        (congrArg k (RingHom.congr_fun (x.residueFieldTestHom_toRingHom X.pos X.lt) b)))
  have hy (e : (P.J U).alg.obj) : ‖f e‖ = y.seminorm e :=
    (congrArg (fun r ↦ ‖Q.coord i r‖) (ha e)).trans (L.evaluate_spec _ Q i e)
  have hk := norm_on_completion x k (D.field i).hom.continuous_toRingHom fun b ↦
    (congrArg norm (hf b).symm).trans ((hy _).trans (congrArg (fun w ↦ w.seminorm b) hz))
  let σ := ((P.J U).points u).symm (P.prescribedAt U x X.pos X.lt)
  refine (graph_iff_ringMaps y X.pos X.lt x hz f k hk hf hy).trans ?_
  have hσ (e : (P.J U).alg.obj) : P.prescribedPoint U x X.pos X.lt e = σ e :=
    P.prescribedPoint_spec U x X.pos X.lt e
  have heq (e : (P.J U).alg.obj) :
      f e = k (P.prescribedPoint U x X.pos X.lt e) ↔
        (Q.proj i).hom.toRingHom (a e) = (D.field i).hom.toRingHom (σ e) :=
    ⟨fun h ↦ h.trans (congrArg k (hσ e)), fun h ↦ h.trans (congrArg k (hσ e).symm)⟩
  refine (forall_congr' heq).trans ((points_agree_iff (P := P) hbase a σ).trans ?_)
  exact forall_congr' fun s ↦ by
    rw [(P.J U).points u |>.apply_symm_apply]
    exact Iff.rfl

end CoordinateComparison

/-- Paper: Complete IV.1.5.1, p. 389. Lemma IV.1.5.1.1 identifies
membership on a cofinite set, with the cut accounted for. -/
theorem coordinates (hz : ∀ i, (z i).basePoint = X.x i) :
    ∀ᶠ i in cofinite, Q.point (pure i) ∈ D.locus ↔ z (i + t.start) ∈ P.graph U X.pos X.lt := by
  have hshift : Tendsto (fun i : ℕ ↦ i + t.start) cofinite cofinite :=
    Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat t.start
  obtain ⟨a, ha, hτ⟩ := D.tautological_exists.exists.choose_spec
  filter_upwards [hshift.eventually (compatible_with_family_test P X t)] with i hi
  obtain ⟨hi, hagree⟩ := hi
  refine (D.locus_at_coordinate i hi).trans (Iff.trans ?_ (D.graph_at_coordinate i (hz _) a ha).symm)
  exact forall_congr' fun s ↦ by
    rw [hτ, hagree]
    exact Iff.rfl

section LimitComparison

private theorem limit_base_horizontal (q : RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
    (φ : horizontalTestObj M ⟶ Q.obj.atRankOne q Q.pos Q.lt)
    (hφ : D.incl ≫ Q.obj.toRankOne q Q.pos Q.lt =
      familyTestToHorizontalHom (X.family.tail t.start) ≫ φ)
    (hnorm : ∀ a, ‖q.residueMap ((L.base ≫ Q.eval).hom.toRingHom a)‖ = x.seminorm a) :
    IsHorizontal x := by
  let AT := X.family.tail t.start
  let p := L.base ≫ Q.eval
  let r : U.test.carrier →+* q.CompletedResidueField := q.residueMap.comp p.hom.toRingHom
  have hconst (b : 𝓞 H) :
      r (U.test.algebraMapB b) = φ.hom.toRingHom ((horizontalTest H).algebraMapB b) := by
    have hp := RingHom.congr_fun p.hom.commutes b
    have hD := RingHom.congr_fun D.incl.hom.commutes b
    have hh := RingHom.congr_fun (familyTestToHorizontalHom AT).hom.commutes b
    have hh' := RingHom.congr_fun (congrArg (fun ψ ↦ ψ.hom.toRingHom) hφ)
      ((familyTestObj AT).test.algebraMapB b)
    have hres := q.residueFieldTestHom_toRingHom Q.pos Q.lt
    show q.residueMap (p.hom.toRingHom (U.test.algebraMapB b)) = _
    exact (congrArg q.residueMap (hp.trans hD.symm)).trans
      ((congrArg (fun f ↦ f (D.incl.hom.toRingHom ((familyTestObj AT).test.algebraMapB b))) hres).symm.trans
        (hh'.trans (congrArg φ.hom.toRingHom hh)))

  intro b hb
  let j : H →+* HorizontalField H := algebraMap _ _
  let bH := algebraMap (𝓞 H) H b
  have hn : bH ≠ 0 := (IsFractionRing.injective (𝓞 H) H).ne hb
  let φr : HorizontalField H →+* q.CompletedResidueField := φ.hom.toRingHom
  have hc : r (U.test.algebraMapB b) = φr (j bH) := hconst b
  have hplus : j bH⁻¹ ∈ (horizontalTest H).plus := ⟨PowerSeries.C bH⁻¹, trivial, rfl⟩
  have hle : ‖φr (j bH⁻¹)‖ ≤ 1 := φ.hom.map_mem_plus _ hplus
  have hprod : φr (j bH) * φr (j bH⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hn, map_one, map_one]
  have hu : ‖φr (j bH)‖ ≤ 1 :=
    (congrArg norm hc).symm.trans_le ((hnorm _).trans_le (x.le_one_on_plus _ (U.test.map_mem_plus b)))
  have he : ‖φr (j bH)‖ = 1 := by
    apply le_antisymm hu
    calc
      1 = ‖φr (j bH) * φr (j bH⁻¹)‖ := by rw [hprod, norm_one]
      _ = ‖φr (j bH)‖ * ‖φr (j bH⁻¹)‖ := norm_mul _ _
      _ ≤ ‖φr (j bH)‖ := mul_le_of_le_one_right (norm_nonneg _) hle
  exact (hnorm _).symm.trans ((congrArg norm hc).trans he)


private theorem extendResidueTest {S T : TestOverX M} (p : S ⟶ T)
    (x : RankOneSpectrum S.test (S.pt.coord 1) ρ)
    (q : RankOneSpectrum T.test (T.pt.coord 1) ρ) (hpos : 0 < ρ) (hlt : ρ < 1)
    (k : x.CompletedResidueField →+* q.CompletedResidueField) (hk : Isometry k)
    (hkbase : ∀ a, k (x.residueMap a) = q.residueMap (p.hom.toRingHom a)) :
    ∃ k' : S.atRankOne x hpos hlt ⟶ T.atRankOne q hpos hlt,
      k'.hom.toRingHom = k ∧ p ≫ T.toRankOne q hpos hlt = S.toRankOne x hpos hlt ≫ k' := by
  let V := T.atRankOne q hpos hlt
  let v := T.toRankOne q hpos hlt
  let K := S.atRankOne x hpos hlt
  let u := S.toRankOne x hpos hlt
  let k₀ : K.test ⟶ V.test :=
    { toRingHom := k
      continuous_toRingHom := hk.continuous
      map_mem_plus := fun a ha ↦ (hk.norm_map_of_map_zero (map_zero k) a).trans_le ha
      commutes := RingHom.ext fun b ↦
        (hkbase (S.test.algebraMapB b)).trans (congrArg q.residueMap (RingHom.congr_fun p.hom.commutes b)) }
  let k' : K ⟶ V := ⟨k₀, PuncturedTowerPoint.ext (funext fun n ↦ by
    have h₁ := congrArg (fun f ↦ f (S.pt.coord n)) (x.residueFieldTestHom_toRingHom hpos hlt)
    have h₂ := congrArg (fun f ↦ f (T.pt.coord n)) (q.residueFieldTestHom_toRingHom hpos hlt)
    exact (congrArg k h₁).trans ((hkbase _).trans
      ((congrArg q.residueMap (congrArg (fun z ↦ z.coord n) p.map_pt)).trans h₂.symm)))⟩
  have hkv : p ≫ v = u ≫ k' :=
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦
      (congrArg (fun f ↦ f (p.hom.toRingHom a)) (q.residueFieldTestHom_toRingHom hpos hlt)).trans
        ((hkbase a).symm.trans (congrArg k
          (congrArg (fun f ↦ f a) (x.residueFieldTestHom_toRingHom hpos hlt)).symm))))
  exact ⟨k', rfl, hkv⟩

private theorem locus_iff_horizontal_points
    (q : RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ)
    (φ : horizontalTestObj M ⟶ Q.obj.atRankOne q Q.pos Q.lt)
    (hφ : D.incl ≫ Q.obj.toRankOne q Q.pos Q.lt =
      familyTestToHorizontalHom (X.family.tail t.start) ≫ φ)
    (a : letI := (L.base ≫ Q.eval).hom.toRingHom.toAlgebra
      (P.J U).alg.obj →ₐ[U.test.carrier] Q.obj.test.carrier)
    (hτ : (P.J (familyTestObj X.family)).points (D.cut ≫ D.incl)
        D.tautological_exists.exists.choose = (P.J U).points (L.base ≫ Q.eval) a) :
    letI := Q.obj.test.algebraMapB.toAlgebra
    q ∈ D.locus ↔ ∀ s : P.P.V.unop.obj,
      C.Y.cover.pullbackMap (Q.obj.toRankOne q Q.pos Q.lt)
        ((P.J U).points (L.base ≫ Q.eval) a (1 ⊗ₜ[𝓞 H] s)) =
      C.Y.cover.pullbackMap φ (C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)) := by
  let A := X.family
  let AT := A.tail t.start
  let R := familyTestObj A
  let π := familyTestToHorizontalHom A
  let v := Q.obj.toRankOne q Q.pos Q.lt
  have hcπ : D.cut ≫ familyTestToHorizontalHom AT = π := by
    apply TestOverX.Hom.ext
    apply UniformTateTest.Hom.ext
    show (familyTestToHorizontal AT).toRingHom.comp D.cut.hom.toRingHom =
      (familyTestToHorizontal A).toRingHom
    rw [D.cut_spec]
    exact (subfamilyRingHom_spec A (fun i ↦ i + t.start) _).2
  have hboundary : (D.cut ≫ D.incl) ≫ v = π ≫ φ :=
    (Category.assoc _ _ _).trans ((congrArg (D.cut ≫ ·) hφ).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) hcπ)))
  let : Algebra R.test.carrier Q.obj.test.carrier := (D.cut ≫ D.incl).hom.toRingHom.toAlgebra
  let : Algebra R.test.carrier (FamilyTestRing AT) := (tailRingHom A t.start).toAlgebra
  let : Algebra R.test.carrier (HorizontalField H) := (familyTestToHorizontal A).toRingHom.toAlgebra
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTest H).algebraMapB.toAlgebra
  let τ := D.tautological_exists.exists.choose
  obtain ⟨b, hb, hbpts⟩ := t.boundary
  have hloc : q ∈ D.locus ↔ ∀ e, v.hom.toRingHom (τ e) = φ.hom.toRingHom (b e) := by
    apply forall_congr'
    intro e
    have ht : v.hom.toRingHom (D.incl.hom.toRingHom (t.lift e)) = φ.hom.toRingHom (b e) :=
      (RingHom.congr_fun (congrArg (fun ψ ↦ ψ.hom.toRingHom) hφ) (t.lift e)).trans
        (congrArg φ.hom.toRingHom (hb e).symm)
    change q.seminorm (τ.toFun e - D.incl.hom.toRingHom (t.lift.toFun e)) = 0 ↔ _
    rw [← q.norm_residueMap, norm_eq_zero, map_sub, sub_eq_zero]
    have hres := q.residueFieldTestHom_toRingHom Q.pos Q.lt
    exact ⟨fun h ↦ (congrArg (fun g ↦ g (τ e)) hres).trans
      (h.trans ((congrArg (fun g ↦ g (D.incl.hom.toRingHom (t.lift e))) hres).symm.trans ht)),
      fun h ↦ (congrArg (fun g ↦ g (τ e)) hres).symm.trans
        (h.trans (ht.symm.trans (congrArg (fun g ↦ g (D.incl.hom.toRingHom (t.lift e))) hres)))⟩
  refine hloc.trans ((points_agree_iff (P := P) hboundary τ b).trans ?_)
  exact forall_congr' fun s ↦ by rw [hτ, hbpts s]

end LimitComparison

/-- Paper: Complete IV.1.5.1, p. 389. At any free ultrafilter the
extension is horizontal, so membership is exactly graph membership. -/
theorem limit (l : Ultrafilter ℕ) (hl : l.toFilter ≤ cofinite)
    (y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (hy : Tendsto (fun i ↦ z (i + t.start)) l.toFilter (𝓝 y)) :
    IsHorizontal y.basePoint ∧ (Q.point l ∈ D.locus ↔ y ∈ P.graph U X.pos X.lt) := by
  let q := Q.point l
  let V := Q.obj.atRankOne q Q.pos Q.lt
  let v : Q.obj ⟶ V := Q.obj.toRankOne q Q.pos Q.lt
  let p := L.base ≫ Q.eval
  let x := y.basePoint
  obtain ⟨φ, hφ⟩ := D.free_boundary l hl
  have hlim (a : (P.J U).alg.obj) : y.seminorm a =
      q.seminorm (L.evaluate (fun i ↦ z (i + t.start)) Q a) := by
    let : T2Space (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) :=
      P.graph_spectrum_hausdorff U
    obtain ⟨y', hy', hs⟩ := L.ultralimit _ Q l
    exact (congrArg (fun z ↦ z.seminorm a) (tendsto_nhds_unique hy hy')).trans (hs a)
  let : Algebra U.test.carrier L.obj.test.carrier := L.base.hom.toRingHom.toAlgebra
  have hev (a : U.test.carrier) :
      L.evaluate (fun i ↦ z (i + t.start)) Q (algebraMap U.test.carrier (P.J U).alg.obj a) =
        p.hom.toRingHom a :=
    (L.evaluate_apply _ Q _).trans (congrArg Q.eval.hom.toRingHom (L.equiv.commutes a))
  have hnorm (a : U.test.carrier) : ‖q.residueMap (p.hom.toRingHom a)‖ = x.seminorm a := by
    rw [q.norm_residueMap, ← hev a]
    exact (hlim _).symm
  let r : U.test.carrier →+* q.CompletedResidueField := q.residueMap.comp p.hom.toRingHom
  refine ⟨limit_base_horizontal D q x φ hφ hnorm, ?_⟩
  obtain ⟨k, hk, hkbase⟩ := extendResidue x r hnorm
  let K := U.atRankOne x X.pos X.lt
  let u := U.toRankOne x X.pos X.lt
  obtain ⟨k', hk', hkv⟩ := extendResidueTest p x q X.pos X.lt k hk hkbase
  let : Algebra U.test.carrier Q.obj.test.carrier := p.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier K.test.carrier := u.hom.toRingHom.toAlgebra
  let : Algebra (𝓞 H) K.test.carrier := K.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) V.test.carrier := V.test.algebraMapB.toAlgebra
  obtain ⟨a, ha, hτ⟩ := D.tautological_exists.exists.choose_spec
  let σ := ((P.J U).points u).symm (P.prescribedAt U x X.pos X.lt)
  let f : (P.J U).alg.obj →+* q.CompletedResidueField := q.residueMap.comp a.toRingHom
  have hf (b : U.test.carrier) :
      f (algebraMap U.test.carrier (P.J U).alg.obj b) = k (x.residueMap b) :=
    (congrArg q.residueMap (a.commutes b)).trans (hkbase b).symm
  have hfn (e : (P.J U).alg.obj) : ‖f e‖ = y.seminorm e :=
    (q.norm_residueMap _).trans ((congrArg q.seminorm (ha e)).trans (hlim e).symm)
  rw [graph_iff_ringMaps y X.pos X.lt x rfl f k (hk.norm_map_of_map_zero (map_zero k)) hf hfn]
  refine (locus_iff_horizontal_points D q φ hφ a hτ).trans ?_
  have hσ (e : (P.J U).alg.obj) : P.prescribedPoint U x X.pos X.lt e = σ e :=
    P.prescribedPoint_spec U x X.pos X.lt e
  have heq (e : (P.J U).alg.obj) :
      f e = k (P.prescribedPoint U x X.pos X.lt e) ↔
        v.hom.toRingHom (a e) = k'.hom.toRingHom (σ e) := by
    rw [hk']
    have hval := congrArg (fun g ↦ g (a e)) (q.residueFieldTestHom_toRingHom Q.pos Q.lt)
    exact ⟨fun h ↦ hval.trans (h.trans (congrArg k (hσ e))),
      fun h ↦ hval.symm.trans (h.trans (congrArg k (hσ e).symm))⟩
  refine Iff.trans ?_ ((forall_congr' heq).trans (points_agree_iff (P := P) hkv a σ)).symm
  exact forall_congr' fun s ↦ by
    rw [(P.J U).points u |>.apply_symm_apply]
    have hpres := P.prescribed_natural (U.atRankOne_isFieldTest x X.pos X.lt)
      (Q.obj.atRankOne_isFieldTest q Q.pos Q.lt) k' 1 s
    simp only [map_one] at hpres
    have hright := hpres.trans (P.prescribed_spec.horizontal
      (Q.obj.atRankOne_isFieldTest q Q.pos Q.lt) φ s)
    exact ⟨fun h ↦ h.trans hright.symm, fun h ↦ h.trans hright⟩

end ComparisonMap

section Construction

private theorem familyBound_iff (A : AdmissibleFamily M ρ) (a : BoundedProduct A) (r : ℝ) :
    BoundedProduct.norm A a ≤ r ↔ ∀ i, A.memberNorm i (a.val i) ≤ r := by
  obtain ⟨b, hb⟩ := a.property
  exact (csSup_le_iff ⟨b, Set.forall_mem_range.mpr hb⟩ (Set.range_nonempty _)).trans
    Set.forall_mem_range

private theorem cut_exists (A : AdmissibleFamily M ρ) (n : ℕ) :
    ∃ c : familyTestObj A ⟶ familyTestObj (A.tail n), c.hom.toRingHom = tailRingHom A n := by
  let T := A.tail n
  let f := tailRingHom A n
  have hp (a : FamilyTestRing A) (i : ℕ) :
      (familyTestProj T i).toRingHom (f a) = (familyTestProj A (i + n)).toRingHom a :=
    (subfamilyRingHom_spec A (fun i ↦ i + n) _).1 a i
  have hn (a : FamilyTestRing A) : BoundedProduct.norm T (f a).val ≤ BoundedProduct.norm A a.val :=
    (familyBound_iff T _ _).mpr fun i ↦ (congrArg (A.memberNorm (i + n)) (hp a i)).trans_le
      ((familyBound_iff A _ _).mp le_rfl (i + n))
  have hc : Continuous f := by
    let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
    let : MetricSpace (FamilyTestRing T) := inferInstanceAs (MetricSpace (familyTestSubring T))
    have h : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul]
      exact (congrArg (fun v : FamilyTestRing T ↦ BoundedProduct.norm T v.val)
        (f.map_sub a b)).symm.le.trans (hn (a - b))
    exact h.continuous
  have hext {a b : FamilyTestRing T}
      (h : ∀ i, (familyTestProj T i).toRingHom a = (familyTestProj T i).toRingHom b) : a = b :=
    Subtype.ext (Subtype.ext (funext h))
  let c : familyTest A ⟶ familyTest T :=
    { toRingHom := f
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ by
        obtain ⟨h, h'⟩ := (mem_compatiblePlus_iff A a).mp ha
        refine (mem_compatiblePlus_iff T _).mpr ⟨(hn a).trans h, fun i ↦ ?_⟩
        exact (hp a i).symm ▸ h' (i + n)
      commutes := RingHom.ext fun b ↦ hext fun i ↦ hp ((familyTest A).algebraMapB b) i }
  refine ⟨⟨c, PuncturedTowerPoint.ext (funext fun m ↦ hext fun i ↦ ?_)⟩, rfl⟩
  exact (hp ((familyTestObj A).pt.coord m) i).trans
    ((congrArg (fun p ↦ p.coord m) ((familyTestObj_spec A).1 (i + n))).trans
      (congrArg (fun p ↦ p.coord m) ((familyTestObj_spec T).1 i)).symm)

variable {S : TestOverX M} {w : ℕ → RankOneSpectrum S.test (S.pt.coord 1) ρ}

private theorem prod_ext (B : PointProduct S w) {a b : B.obj.test.carrier}
    (h : ∀ i, B.coord i a = B.coord i b) : a = b :=
  ((B.bijection (fun i ↦ B.coord i b)).mp (B.bounded b)).unique h (fun _ ↦ rfl)

private theorem prod_ringHom (B : PointProduct S w) {R : Type u} [CommRing R]
    (π : ∀ i, R →+* (w i).CompletedResidueField)
    (hb : ∀ a, ∃ r : ℝ, ∀ i, ‖π i a‖ ≤ r) :
    ∃ f : R →+* B.obj.test.carrier, ∀ a i, B.coord i (f a) = π i a := by
  choose f hf using fun a ↦ ((B.bijection (fun i ↦ π i a)).mp (hb a)).exists
  have h (a : R) (i : ℕ) : B.coord i (f a) = π i a := hf a i
  exact ⟨{ toFun := f
           map_zero' := prod_ext B fun i ↦ by rw [h, map_zero, map_zero]
           map_one' := prod_ext B fun i ↦ by rw [h, map_one, map_one]
           map_add' := fun a b ↦ prod_ext B fun i ↦ by rw [h, map_add, map_add, h, h]
           map_mul' := fun a b ↦ prod_ext B fun i ↦ by rw [h, map_mul, map_mul, h, h] }, h⟩

private theorem prod_lift (A : AdmissibleFamily M ρ) (B : PointProduct S w)
    (φ : ∀ i, A.member i ⟶ S.atRankOne (w i) B.pos B.lt) :
    ∃ f : familyTestObj A ⟶ B.obj, ∀ i, familyTestProjHom A i ≫ φ i = f ≫ B.proj i := by
  let p (i : ℕ) := familyTestProjHom A i ≫ φ i
  let π (i : ℕ) : FamilyTestRing A →+* (w i).CompletedResidueField := (p i).hom.toRingHom
  have hn (a : FamilyTestRing A) (i : ℕ) : ‖π i a‖ ≤ BoundedProduct.norm A a.val :=
    (ComparisonMap.norm_comp_le_memberNorm A i (w i) (φ i) (a.val.val i)).trans
      ((familyBound_iff A _ _).mp le_rfl i)
  obtain ⟨f, hf⟩ := prod_ringHom B π fun a ↦ ⟨_, hn a⟩
  have hc : Continuous f := by
    let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
    apply continuous_of_continuousAt_zero f
    intro N hN
    rw [map_zero] at hN
    obtain ⟨ε, hε, hsub⟩ := (B.topology N).mp hN
    refine Filter.mem_map.mpr (mem_of_superset (Metric.ball_mem_nhds _ hε) fun a ha ↦
      hsub (fun i ↦ ?_))
    have he : dist a 0 = BoundedProduct.norm A a.val :=
      congrArg (BoundedProduct.norm A) (sub_zero a.val)
    exact ((congrArg norm (hf a i)).trans_le (hn a i)).trans_lt (he ▸ Metric.mem_ball.mp ha)
  let ψ : familyTest A ⟶ B.obj.test :=
    { toRingHom := f
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ (B.plus _).mpr fun i ↦
        (congrArg norm (hf a i)).trans_le ((hn a i).trans ((mem_compatiblePlus_iff A a).mp ha).1)
      commutes := RingHom.ext fun b ↦ prod_ext B fun i ↦
        (hf ((familyTest A).algebraMapB b) i).trans
          ((RingHom.congr_fun (p i).hom.commutes b).trans
            (RingHom.congr_fun (B.proj i).hom.commutes b).symm) }
  refine ⟨⟨ψ, PuncturedTowerPoint.ext (funext fun n ↦ prod_ext B fun i ↦ ?_)⟩, fun i ↦
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦ (hf a i).symm))⟩
  exact (hf ((familyTestObj A).pt.coord n) i).trans
    ((congrArg (fun q ↦ q.coord n) (p i).map_pt).trans
      (congrArg (fun q ↦ q.coord n) (B.proj i).map_pt).symm)

private theorem field_exists (y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (hx : y.basePoint = x)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ k : U.atRankOne x hρ hρ' ⟶ L.obj.atRankOne (L.space.symm y) hρ hρ',
      U.toRankOne x hρ hρ' ≫ k = L.base ≫ L.obj.toRankOne (L.space.symm y) hρ hρ' := by
  let q := L.space.symm y
  let r := q.residueMap.comp L.base.hom.toRingHom
  let : Algebra U.test.carrier L.obj.test.carrier := L.base.hom.toRingHom.toAlgebra
  have hr (b : U.test.carrier) : ‖r b‖ = x.seminorm b := by
    let a := algebraMap U.test.carrier (P.J U).alg.obj b
    exact (q.norm_residueMap _).trans ((congrArg q.seminorm (L.equiv.commutes b).symm).trans
      ((L.space_spec q a).symm.trans ((congrArg (fun z ↦ z.seminorm a)
        (L.space.apply_symm_apply y)).trans (congrArg (fun z ↦ z.seminorm b) hx))))
  obtain ⟨k, hk, hkbase⟩ := ComparisonMap.extendResidue x r hr
  obtain ⟨φ, _, hφ⟩ := ComparisonMap.extendResidueTest L.base x q hρ hρ' k hk hkbase
  exact ⟨φ, hφ.symm⟩

end Construction

/-- Paper: Complete IV.1.5.1, p. 389. The maps into Q exist with both compatibilities. -/
theorem comparisonMap_nonempty (hz : ∀ i, (z i).basePoint = X.x i) :
    Nonempty (L.ComparisonMap X z t Q) := by
  obtain ⟨cut, hc⟩ := cut_exists X.family t.start
  choose φ hφ using fun i ↦ field_exists L (z (i + t.start)) (X.x (i + t.start))
    (hz _) X.pos X.lt
  obtain ⟨incl, hi⟩ := prod_lift (X.family.tail t.start) Q φ
  exact ⟨⟨cut, hc, incl, φ, hφ, hi⟩⟩

end GraphAffinoid

/-- Paper: Complete IV.1.5.1, p. 389. Reindex the free filter past
the cut. The clopen equality locus preserves agreement and disagreement. -/
theorem free_limit (X : Approach U ρ)
    (z : ℕ → RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (hz : ∀ i, (z i).basePoint = X.x i) (l : Ultrafilter ℕ) (hl : l.toFilter ≤ cofinite) :
    ∃ y, Tendsto z l.toFilter (𝓝 y) ∧ IsHorizontal y.basePoint ∧
      (y ∈ P.graph U X.pos X.lt ↔ ∀ᶠ i in l.toFilter, z i ∈ P.graph U X.pos X.lt) := by
  obtain ⟨L⟩ := P.graphAffinoid_nonempty U X.unit X.pos X.lt
  let t := P.chosenTail X.family
  let n := t.start
  let l' := l.map (fun i ↦ i - n)
  have hl' : l'.toFilter ≤ cofinite := by
    rw [Ultrafilter.coe_map]
    exact (Nat.cofinite_eq_atTop ▸ tendsto_sub_atTop_nat n).mono_left hl
  have hlate : ∀ᶠ i in l.toFilter, n ≤ i :=
    hl (Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop n)
  have hmap : Filter.map (fun i ↦ i + n) l'.toFilter = l.toFilter := by
    rw [Ultrafilter.coe_map, Filter.map_map,
      Filter.map_congr (show (fun i ↦ i + n) ∘ (fun i ↦ i - n) =ᶠ[l.toFilter] id from
        hlate.mono fun i hi ↦ Nat.sub_add_cancel hi), Filter.map_id]
  have hunit : IsUnit (L.obj.pt.coord 1) :=
    (congrArg (fun p ↦ p.coord 1) L.base.map_pt) ▸ X.unit.map L.base.hom.toRingHom
  obtain ⟨Q⟩ := PointProduct.exists_product hunit X.pos X.lt (fun i ↦ L.space.symm (z (i + n)))
  obtain ⟨D⟩ := L.comparisonMap_nonempty X z t Q hz
  obtain ⟨y, hy, _⟩ := L.ultralimit (fun i ↦ z (i + n)) Q l'
  obtain ⟨hh, hmem⟩ := D.limit l' hl' y hy
  have hy' : Tendsto z (Filter.map (fun i ↦ i + n) l'.toFilter) (𝓝 y) := tendsto_map' hy
  refine ⟨y, hmap ▸ hy', hh, hmem.symm.trans ?_⟩
  have hf : Q.point l' ∈ D.locus ↔ ∀ᶠ i in l'.toFilter, Q.point (pure i) ∈ D.locus :=
    ⟨fun h ↦ (Q.point_tendsto l').eventually (D.clopen.2.mem_nhds h),
      fun h ↦ D.clopen.1.mem_of_tendsto (Q.point_tendsto l') h⟩
  have hg : (∀ᶠ i in l'.toFilter, Q.point (pure i) ∈ D.locus) ↔
      ∀ᶠ i in l'.toFilter, z (i + n) ∈ P.graph U X.pos X.lt :=
    ⟨fun h ↦ (h.and (hl' (D.coordinates hz))).mono fun _ hi ↦ hi.2.mp hi.1,
      fun h ↦ (h.and (hl' (D.coordinates hz))).mono fun _ hi ↦ hi.2.mpr hi.1⟩
  refine hf.trans (hg.trans ?_)
  have he := (Filter.eventually_map (P := fun i ↦ z i ∈ P.graph U X.pos X.lt)
    (m := fun i ↦ i + n) (f := l'.toFilter)).symm
  rw [hmap] at he
  exact he

section GraphClosedness

private theorem closeGraphSide (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (A : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj))
    (hc : IsCompact {z | z ∈ A ∧ IsHorizontal z.basePoint})
    (hlocal : ∀ z ∉ A, ¬ IsHorizontal z.basePoint →
      ∃ O : Set _, IsOpen O ∧ z ∈ O ∧ O ⊆ Aᶜ)
    (hfree : ∀ (X : Approach U ρ) (z : ℕ → RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj),
      (∀ i, (z i).basePoint = X.x i) → (∀ i, z i ∈ A) →
      ∀ l : Ultrafilter ℕ, l.toFilter ≤ cofinite → ∃ y ∈ A, Tendsto z l.toFilter (𝓝 y)) :
    IsClosed A := by
  classical
  have : CompactSpace (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) :=
    P.graph_spectrum_compact U hu hρ hρ'
  have : T2Space (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) :=
    P.graph_spectrum_hausdorff U
  obtain ⟨b, hb, hbcont⟩ := P.enumerate_constants U ρ
  let test (n : ℕ) (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) :=
    z.basePoint.seminorm (U.test.algebraMapB (b n))
  have hh (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) :
      (∀ n, test n z = 1) ↔ IsHorizontal z.basePoint := by
    refine ⟨fun h a ha ↦ ?_, fun h n ↦ h (b n) (b n).property⟩
    obtain ⟨n, hn⟩ := hb ⟨a, ha⟩
    exact (congrArg (fun b : {a : 𝓞 H // a ≠ 0} ↦
      z.basePoint.seminorm (U.test.algebraMapB b)) hn) ▸ h n
  apply closed_of_free_limits A test hbcont
  · have he : A ∩ {z | ∀ n, test n z = 1} = {z | z ∈ A ∧ IsHorizontal z.basePoint} :=
      Set.ext fun z ↦ and_congr_right fun _ ↦ hh z
    rw [he]
    exact hc
  · intro z hz htest
    by_contra hza
    have hnot : ¬ IsHorizontal z.basePoint := by
      obtain ⟨n, hn⟩ := htest
      exact fun h ↦ hn ((hh z).mpr h n)
    obtain ⟨O, ho, hzo, hsub⟩ := hlocal z hza hnot
    obtain ⟨a, haO, haA⟩ := mem_closure_iff_nhds.mp hz O (ho.mem_nhds hzo)
    exact hsub haO haA
  · intro z hz hnon hlim l hl
    let X : Approach U ρ :=
      { pos := hρ
        lt := hρ'
        unit := hu
        x := fun i ↦ (z i).basePoint
        vertical := fun i h ↦ let ⟨n, hn⟩ := hnon i; hn ((hh (z i)).mpr h n)
        constants := fun a ha ↦ by
          obtain ⟨n, hn⟩ := hb ⟨a, ha⟩
          exact (congrArg (fun b : {a : 𝓞 H // a ≠ 0} ↦
            Tendsto (fun i ↦ (z i).basePoint.seminorm (U.test.algebraMapB b)) cofinite (𝓝 1)) hn) ▸
              hlim n }
    exact hfree X z (fun _ ↦ rfl) hz l hl

end GraphClosedness

/-- Paper: Complete IV.1.5.1, p. 389. The graph is closed. -/
theorem graph_closed (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsClosed (P.graph U hρ hρ') := by
  refine closeGraphSide P U hu hρ hρ' _ (P.selected_compact U hu hρ hρ') ?_ ?_
  · intro z hz hv
    obtain ⟨_, _, O, _, _, hzO, _, _, ho⟩ := P.graph_local U hu hρ hρ' z hv
    exact ⟨O \ P.graph U hρ hρ', ho, ⟨hzO, hz⟩, fun _ h ↦ h.2⟩
  · intro X z hz hzA l hl
    obtain ⟨y, hy, _, hmem⟩ := P.free_limit U X z hz l hl
    exact ⟨y, hmem.mpr (Eventually.of_forall hzA), hy⟩

/-- Paper: Complete IV.1.5.1, p. 389. The same argument for nonmembership. -/
theorem complement_closed (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsClosed (P.graph U hρ hρ')ᶜ := by
  classical
  refine closeGraphSide P U hu hρ hρ' _ (P.unselected_compact U hu hρ hρ') ?_ ?_
  · intro z hz hv
    obtain ⟨_, _, O, _, _, hzO, _, ho, _⟩ := P.graph_local U hu hρ hρ' z hv
    exact ⟨O ∩ P.graph U hρ hρ', ho, ⟨hzO, of_not_not hz⟩, fun _ h hn ↦ hn h.2⟩
  · intro X z hz hzA l hl
    obtain ⟨y, hy, _, hmem⟩ := P.free_limit U X z hz l hl
    exact ⟨y, fun h ↦ (Ultrafilter.eventually_not.mp (Eventually.of_forall hzA)) (hmem.mp h), hy⟩

/-- Paper: Complete IV.1.5.1, p. 389. The actual prescribed graph is clopen. -/
theorem graph_clopen (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsClopen (P.graph U hρ hρ') :=
  ⟨P.graph_closed U hu hρ hρ', isClosed_compl_iff.mp (P.complement_closed U hu hρ hρ')⟩

end HorizontalComparison.Normalization

end Masullo.PartIV.Chapter1
