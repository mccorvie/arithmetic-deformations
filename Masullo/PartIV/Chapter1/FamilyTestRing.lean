module

public import Masullo.PartIV.Chapter1.FamilyTestProduct
import Masullo.PartIV.Chapter1.FamilyTestRing_Imports

/-! Complete IV.1.3.1, pp. 383–384. The family test ring, projections and morphisms. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

section FamilyRingConstruction

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section BoundedProductAndFamilyRing

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

/-- The subring `R = P ×_{P/I} H((h)) ⊆ P` of norm-bounded sequences reducing modulo `I` to a
formal Laurent series in `h`. -/
@[expose] def familyTestSubring (Fam : AdmissibleFamily M ρ) : Subring (BoundedProduct Fam) :=
  (familyBoundaryMap Fam).range.comap (Ideal.Quotient.mk (vanishingIdeal Fam))

/-- Paper: Complete IV.1.3.1, eq. (IV.1.3.1.2) (`iv:family`), p. 383. The analytic family test
ring `R = P ×_{P/I} H((h))`, a closed uniform Tate subring of `P` with topologically nilpotent
unit `u`. -/
@[expose] def FamilyTestRing (Fam : AdmissibleFamily M ρ) : Type u :=
  familyTestSubring Fam

instance instCommRingFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    CommRing (FamilyTestRing Fam) :=
  inferInstanceAs (CommRing (familyTestSubring Fam))

instance instUniformSpaceFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    UniformSpace (FamilyTestRing Fam) :=
  inferInstanceAs (UniformSpace (familyTestSubring Fam))

instance instT2SpaceFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    T2Space (FamilyTestRing Fam) :=
  inferInstanceAs (T2Space (familyTestSubring Fam))

section

open Filter Topology

private theorem familyMember_norm_basis (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    (𝓝 (0 : (Fam.member i).test.carrier)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {b | Fam.memberNorm i b < ε}) :=
  Filter.hasBasis_iff.mpr
    (normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
      ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁).2.2.2.2.2.2.2

private theorem familyMember_norm_add (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (a b : (Fam.member i).test.carrier) :
    Fam.memberNorm i (a + b) ≤ max (Fam.memberNorm i a) (Fam.memberNorm i b) :=
  (normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁).2.2.1 a b

private theorem familyMember_norm_nonneg (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (a : (Fam.member i).test.carrier) : 0 ≤ Fam.memberNorm i a :=
  (normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁).2.1 a

private theorem familyMember_norm_neg (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (a : (Fam.member i).test.carrier) : Fam.memberNorm i (-a) = Fam.memberNorm i a :=
  (normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁).2.2.2.2.1 a

private theorem familyProduct_norm_le_iff (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) (C : ℝ) :
    BoundedProduct.norm Fam f ≤ C ↔ ∀ i, Fam.memberNorm i (f.val i) ≤ C := by
  obtain ⟨r, hr⟩ := f.property
  exact (csSup_le_iff ⟨r, Set.forall_mem_range.mpr hr⟩ (Set.range_nonempty _)).trans
    Set.forall_mem_range

private theorem familyProduct_norm_nonneg (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam) :
    0 ≤ BoundedProduct.norm Fam f :=
  (familyMember_norm_nonneg Fam 0 (f.val 0)).trans
    ((familyProduct_norm_le_iff Fam f _).mp le_rfl 0)

private theorem familyProduct_norm_add (Fam : AdmissibleFamily M ρ) (f g : BoundedProduct Fam) :
    BoundedProduct.norm Fam (f + g) ≤ max (BoundedProduct.norm Fam f) (BoundedProduct.norm Fam g) :=
  (familyProduct_norm_le_iff Fam _ _).mpr fun i ↦
    (familyMember_norm_add Fam i (f.val i) (g.val i)).trans (max_le_max
      ((familyProduct_norm_le_iff Fam f _).mp le_rfl i)
      ((familyProduct_norm_le_iff Fam g _).mp le_rfl i))

private theorem familyHorizontal_norm_le_iff (Fam : AdmissibleFamily M ρ)
    (x : HorizontalField H) (k : ℤ) :
    horizontalNorm H ρ x ≤ ρ ^ k ↔
      Valued.v (R := LaurentSeries H) (HorizontalField.toLaurentSeries H x) ≤ WithZero.exp (-k) := by
  classical
  by_cases hx : x = 0
  · subst x
    simp only [horizontalNorm, ite_true, map_zero, zero_le, iff_true]
    exact (zpow_pos Fam.hρ₀ _).le
  rw [horizontalNorm, ite_eq_right hx, zpow_le_zpow_iff_right_of_lt_one₀ Fam.hρ₀ Fam.hρ₁,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  refine ⟨fun h n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le h), fun h ↦ ?_⟩
  by_contra! hlt
  exact hx ((HorizontalField.toLaurentSeries H).injective
    ((HahnSeries.coeff_order_eq_zero.mp (h _ hlt)).trans (map_zero _).symm))

private def familyBoundaryEquiv (Fam : AdmissibleFamily M ρ) :
    HorizontalField H ≃+* (familyBoundaryMap Fam).range :=
  let ι := familyBoundaryMap Fam
  RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h ↦ (familyBoundaryMap_spec Fam).2.2.2 (congrArg Subtype.val h),
      ι.rangeRestrict_surjective⟩

private def familyBoundaryLift (Fam : AdmissibleFamily M ρ) :
    FamilyTestRing Fam →+* HorizontalField H :=
  (familyBoundaryEquiv Fam).symm.toRingHom.comp
    (((Ideal.Quotient.mk (vanishingIdeal Fam)).comp (familyTestSubring Fam).subtype).codRestrict
      (familyBoundaryMap Fam).range fun f ↦ f.property)

private theorem familyBoundaryLift_spec (Fam : AdmissibleFamily M ρ) (f : FamilyTestRing Fam) :
    familyBoundaryMap Fam (familyBoundaryLift Fam f) =
      Ideal.Quotient.mk (vanishingIdeal Fam) f.val :=
  congrArg Subtype.val ((familyBoundaryEquiv Fam).apply_symm_apply ⟨_, f.property⟩)

private theorem familyQuotient_norm_le (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) :
    quotientNorm Fam (Ideal.Quotient.mk (vanishingIdeal Fam) f) ≤ BoundedProduct.norm Fam f :=
  csInf_le ⟨0, fun _ ⟨g, _, hr⟩ ↦ hr.symm ▸ familyProduct_norm_nonneg Fam g⟩ ⟨f, rfl, rfl⟩


private theorem familyQuotient_exists_rep_lt (Fam : AdmissibleFamily M ρ)
    (x : BoundedProduct Fam ⧸ vanishingIdeal Fam) (ε : ℝ) (hx : quotientNorm Fam x < ε) :
    ∃ f : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) f = x ∧
      BoundedProduct.norm Fam f < ε := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, ⟨f, hf, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (show {r : ℝ | ∃ f : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) f = x ∧
      r = BoundedProduct.norm Fam f}.Nonempty from ⟨_, g, hg, rfl⟩) hx
  exact ⟨f, hf, hr⟩

end

section

open Filter Topology

private theorem familyProduct_cauchy_limit (Fam : AdmissibleFamily M ρ)
    (s : ℕ → BoundedProduct Fam) (hs : CauchySeq s) :
    ∃ x : BoundedProduct Fam, Tendsto s atTop (𝓝 x) := by
  have hC (i : ℕ) : CauchySeq fun n ↦ (s n).val i := by
    have hb := (familyMember_norm_basis Fam i).comap (fun q : (Fam.member i).test.carrier ×
      (Fam.member i).test.carrier ↦ q.2 - q.1)
    rw [← uniformity_eq_comap_nhds_zero] at hb
    apply hb.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs ε hε
    exact ⟨N, fun m hm n hn ↦
      (((familyProduct_norm_le_iff Fam (s n - s m) _).mp le_rfl i).trans_lt (hN n hn m hm))⟩
  choose x hx using fun i ↦ cauchySeq_tendsto_of_complete (hC i)
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ i, Fam.memberNorm i ((s n).val i - x i) ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs ε hε
    refine ⟨N, fun n hn i ↦ ?_⟩
    have he := (familyMember_norm_basis Fam i).tendsto_right_iff.mp
      (tendsto_sub_nhds_zero_iff.mpr (hx i)) ε hε
    obtain ⟨m, hm, hmx⟩ := (eventually_ge_atTop N |>.and he).exists
    have hnm := ((familyProduct_norm_le_iff Fam (s n - s m) _).mp le_rfl i).trans_lt (hN n hn m hm)
    rw [← sub_add_sub_cancel ((s n).val i) ((s m).val i) (x i)]
    exact (familyMember_norm_add Fam i _ _).trans (max_le hnm.le hmx.le)
  obtain ⟨N, hN⟩ := htail 1 zero_lt_one
  have hxb : ∃ C : ℝ, ∀ i, Fam.memberNorm i (x i) ≤ C := by
    refine ⟨max (BoundedProduct.norm Fam (s N)) 1, fun i ↦ ?_⟩
    rw [← sub_sub_cancel ((s N).val i) (x i), sub_eq_add_neg]
    refine (familyMember_norm_add Fam i _ _).trans (max_le_max
      ((familyProduct_norm_le_iff Fam (s N) _).mp le_rfl i) ?_)
    exact (familyMember_norm_neg Fam i _).trans_le (hN N le_rfl i)
  refine ⟨⟨x, hxb⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := htail (ε / 2) (half_pos hε)
  exact (eventually_ge_atTop K).mono fun n hn ↦
    ((familyProduct_norm_le_iff Fam (s n - ⟨x, hxb⟩) _).mpr (hK n hn)).trans_lt (half_lt_self hε)

private theorem familyHorizontal_norm_basis (Fam : AdmissibleFamily M ρ) :
    (𝓝 (0 : HorizontalField H)).HasBasis (fun _ : ℤ ↦ True)
      (fun k ↦ {x | horizontalNorm H ρ x ≤ ρ ^ k}) := by
  apply Filter.hasBasis_iff.mpr
  intro U
  let v := Valued.v (R := LaurentSeries H)
  have hU : U ∈ 𝓝 (0 : HorizontalField H) ↔ ∃ γ : v.ValueGroup₀ˣ,
      {x : LaurentSeries H | v.restrict x < γ.val} ⊆ (U : Set (LaurentSeries H)) :=
    Valued.mem_nhds_zero (R := LaurentSeries H)
  rw [hU]
  constructor
  · rintro ⟨γ, hγ⟩
    let t := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
    have ht : t ≠ 0 := fun h ↦ Units.ne_zero γ
      (MonoidWithZeroHom.ValueGroup₀.embedding_injective (h.trans (map_zero _).symm))
    refine ⟨1 - WithZero.log t, trivial, fun x hx ↦ hγ ((v.restrict_lt_iff_lt_embedding).mpr ?_)⟩
    apply ((familyHorizontal_norm_le_iff Fam x _).mp hx).trans_lt
    change WithZero.exp (-(1 - WithZero.log t)) < t
    conv_rhs => rw [← WithZero.exp_log ht]
    rw [WithZero.exp_lt_exp]
    omega
  · rintro ⟨k, _, hk⟩
    obtain ⟨z, hz⟩ := LaurentSeries.valuation_surjective H (WithZero.exp (-k))
    have hz0 : v.restrict z ≠ 0 := by
      intro hz0
      have he : v z = 0 := by rw [← v.embedding_restrict, hz0, map_zero]
      exact WithZero.exp_ne_zero (hz.symm.trans he)
    refine ⟨Units.mk0 _ hz0, fun x hx ↦ hk ((familyHorizontal_norm_le_iff Fam x k).mpr ?_)⟩
    change v.restrict x < v.restrict z at hx
    exact ((v.restrict_lt_iff.mp hx).trans_eq hz).le

private theorem familyVanishing_of_small_reps (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam)
    (hf : ∀ ε > (0 : ℝ), ∃ g : BoundedProduct Fam,
      Ideal.Quotient.mk (vanishingIdeal Fam) g = Ideal.Quotient.mk (vanishingIdeal Fam) f ∧
      BoundedProduct.norm Fam g < ε) : f ∈ vanishingIdeal Fam := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hsmall⟩ := hf ε hε
  have hfg : f - g ∈ vanishingIdeal Fam := Ideal.Quotient.eq.mp hg.symm
  filter_upwards [Metric.tendsto_nhds.mp hfg ε hε] with i hi
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (familyMember_norm_nonneg Fam i _)] at hi ⊢
  have hgi := ((familyProduct_norm_le_iff Fam g _).mp le_rfl i).trans_lt hsmall
  have hadd := (familyMember_norm_add Fam i ((f - g).val i) (g.val i)).trans_lt
    (max_lt (show Fam.memberNorm i ((f - g).val i) < ε from hi) hgi)
  have he : (f - g).val i + g.val i = f.val i := sub_add_cancel _ _
  exact he ▸ hadd

private theorem familyTestRing_complete (Fam : AdmissibleFamily M ρ) :
    CompleteSpace (FamilyTestRing Fam) := by
  let : MetricSpace (FamilyTestRing Fam) := inferInstanceAs (MetricSpace (familyTestSubring Fam))
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  let ι := familyBoundaryMap Fam
  let π := familyBoundaryLift Fam
  have hp (f : FamilyTestRing Fam) : ι (π f) = Ideal.Quotient.mk (vanishingIdeal Fam) f.val :=
    familyBoundaryLift_spec Fam f
  have hP : CauchySeq (fun n ↦ (s n).val) :=
    isUniformEmbedding_subtypeVal.isUniformInducing.uniformContinuous.comp_cauchySeq hs
  obtain ⟨x, hx⟩ := familyProduct_cauchy_limit Fam _ hP
  have hL : CauchySeq fun n ↦ π (s n) := by
    have hb := (familyHorizontal_norm_basis Fam).comap (fun q : HorizontalField H ×
      HorizontalField H ↦ q.2 - q.1)
    rw [← uniformity_eq_comap_nhds_zero] at hb
    apply hb.cauchySeq_iff.mpr
    intro k _
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs (ρ ^ k) (zpow_pos Fam.hρ₀ k)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    change horizontalNorm H ρ (π (s n) - π (s m)) ≤ ρ ^ k
    rw [← map_sub, ← (familyBoundaryMap_spec Fam).2.2.1, hp]
    exact (familyQuotient_norm_le Fam _).trans (hN n hn m hm).le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hL
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal Fam) (ι y)
  have hmem : x - f ∈ vanishingIdeal Fam := by
    apply familyVanishing_of_small_reps Fam
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε Fam.hρ₁
    have hy' := (familyHorizontal_norm_basis Fam).tendsto_right_iff.mp
      (tendsto_sub_nhds_zero_iff.mpr hy) (k : ℤ) trivial
    obtain ⟨n, hnx, hny⟩ := ((Metric.tendsto_nhds.mp hx ε hε).and hy').exists
    have hquot : quotientNorm Fam (ι (π (s n) - y)) < ε := by
      rw [(familyBoundaryMap_spec Fam).2.2.1]
      exact hny.trans_lt (by rwa [zpow_natCast])
    obtain ⟨g, hg, hgε⟩ := familyQuotient_exists_rep_lt Fam _ ε hquot
    refine ⟨(x - (s n).val) + g, ?_, ?_⟩
    · simp only [map_add, hg, map_sub, hp, ← hf, sub_add_sub_cancel]
    · have hxn : dist x (s n).val < ε := by simpa only [dist_comm] using hnx
      exact (familyProduct_norm_add Fam _ _).trans_lt (max_lt hxn hgε)
  have hxmem : x ∈ familyTestSubring Fam :=
    ⟨y, hf.symm.trans (Ideal.Quotient.eq.mpr hmem).symm⟩
  exact ⟨⟨x, hxmem⟩, isUniformEmbedding_subtypeVal.isInducing.tendsto_nhds_iff.mpr hx⟩

end

theorem familyTestRing_top_axioms (Fam : AdmissibleFamily M ρ) :
    IsUniformAddGroup (FamilyTestRing Fam) ∧
    IsTopologicalRing (FamilyTestRing Fam) ∧
    CompleteSpace (FamilyTestRing Fam) :=
  ⟨(familyTestSubring Fam).toAddSubgroup.isUniformAddGroup,
    inferInstanceAs (IsTopologicalRing (familyTestSubring Fam)), familyTestRing_complete Fam⟩

instance instIsUniformAddGroupFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    IsUniformAddGroup (FamilyTestRing Fam) :=
  (familyTestRing_top_axioms Fam).1

instance instIsTopologicalRingFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    IsTopologicalRing (FamilyTestRing Fam) :=
  (familyTestRing_top_axioms Fam).2.1

instance instCompleteSpaceFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    CompleteSpace (FamilyTestRing Fam) :=
  (familyTestRing_top_axioms Fam).2.2

section

open Filter Topology Pointwise

private theorem familyMember_norm_le (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (b : (Fam.member i).test.carrier) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x : RankOneSpectrum (Fam.member i).test ((Fam.member i).pt.coord 1) ρ,
      x.seminorm b ≤ C) : Fam.memberNorm i b ≤ C :=
  Real.sSup_le (Set.forall_mem_range.mpr hb) hC

private theorem familyMember_norm_one_le (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    Fam.memberNorm i 1 ≤ 1 :=
  familyMember_norm_le Fam i 1 1 zero_le_one fun x ↦ (map_one x.seminorm).le

private theorem familyProduct_norm_mul (Fam : AdmissibleFamily M ρ) (f g : BoundedProduct Fam) :
    BoundedProduct.norm Fam (f * g) ≤ BoundedProduct.norm Fam f * BoundedProduct.norm Fam g := by
  refine (familyProduct_norm_le_iff Fam _ _).mpr fun i ↦ ?_
  have h := normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁
  exact (h.2.2.2.1 _ _).trans (mul_le_mul
    ((familyProduct_norm_le_iff Fam f _).mp le_rfl i)
    ((familyProduct_norm_le_iff Fam g _).mp le_rfl i) (familyMember_norm_nonneg Fam i _)
    (familyProduct_norm_nonneg Fam f))

private def familyProduct_unitBall (Fam : AdmissibleFamily M ρ) : Subring (BoundedProduct Fam) where
  carrier := { f | BoundedProduct.norm Fam f ≤ 1 }
  one_mem' := (familyProduct_norm_le_iff Fam 1 1).mpr (familyMember_norm_one_le Fam)
  zero_mem' := (familyProduct_norm_le_iff Fam 0 1).mpr fun i ↦
    familyMember_norm_le Fam i 0 1 zero_le_one fun x ↦ (map_zero x.seminorm).trans_le zero_le_one
  mul_mem' {a b} ha hb := (familyProduct_norm_mul Fam a b).trans
    (calc
      BoundedProduct.norm Fam a * BoundedProduct.norm Fam b ≤ 1 * BoundedProduct.norm Fam b :=
        mul_le_mul_of_nonneg_right ha (familyProduct_norm_nonneg Fam b)
      _ ≤ 1 := (one_mul _).trans_le hb)
  add_mem' {a b} ha hb := (familyProduct_norm_add Fam a b).trans (max_le ha hb)
  neg_mem' {a} ha := (familyProduct_norm_le_iff Fam _ _).mpr fun i ↦
    (familyMember_norm_neg Fam i _).trans_le ((familyProduct_norm_le_iff Fam a 1).mp ha i)

private theorem familyRing_nhds_basis (Fam : AdmissibleFamily M ρ) :
    (𝓝 (0 : FamilyTestRing Fam)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {f | BoundedProduct.norm Fam f.val < ε}) := by
  let : MetricSpace (FamilyTestRing Fam) := inferInstanceAs (MetricSpace (familyTestSubring Fam))
  have h (ε : ℝ) : Metric.ball (0 : FamilyTestRing Fam) ε =
      {f | BoundedProduct.norm Fam f.val < ε} := by
    ext f
    change BoundedProduct.norm Fam (f.val - 0) < ε ↔ BoundedProduct.norm Fam f.val < ε
    rw [sub_zero]
  have hb := Metric.nhds_basis_ball (x := (0 : FamilyTestRing Fam))
  rw [funext h] at hb
  exact hb

private theorem familyRing_isBounded_of_norm_le (Fam : AdmissibleFamily M ρ)
    (S : Set (FamilyTestRing Fam)) (C : ℝ) (hC : 0 ≤ C)
    (hS : ∀ f ∈ S, BoundedProduct.norm Fam f.val ≤ C) : Huber.IsBounded S := by
  rw [Huber.isBounded_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := (familyRing_nhds_basis Fam).mem_iff.mp hU
  have hC' : 0 < C + 1 := by linarith
  refine ⟨_, (familyRing_nhds_basis Fam).mem_of_mem (div_pos hε hC'), ?_⟩
  rintro _ ⟨f, hf, g, hg, rfl⟩
  apply hball
  have hlt : BoundedProduct.norm Fam f.val * (C + 1) < ε := (lt_div_iff₀ hC').mp hf
  exact (familyProduct_norm_mul Fam f.val g.val).trans_lt <|
    (mul_le_mul_of_nonneg_left ((hS g hg).trans (by linarith))
      (familyProduct_norm_nonneg Fam f.val)).trans_lt hlt

private theorem familyProduct_isUnit_u (Fam : AdmissibleFamily M ρ) :
    IsUnit (BoundedProduct.u Fam) := by
  have h (i : ℕ) : Fam.memberNorm i (Ring.inverse ((Fam.member i).pt.coord 1)) ≤ 1 / ρ := by
    have hscale := (normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
      ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁).2.2.2.2.2.1
        (Ring.inverse ((Fam.member i).pt.coord 1))
    rw [Ring.mul_inverse_cancel _ (Fam.isUnit_h i)] at hscale
    exact (le_div_iff₀ Fam.hρ₀).mpr
      ((mul_comm _ _).trans_le (hscale.symm.trans_le (familyMember_norm_one_le Fam i)))
  let v : BoundedProduct Fam := ⟨fun i ↦ Ring.inverse ((Fam.member i).pt.coord 1), ⟨_, h⟩⟩
  refine ⟨Units.mkOfMulEqOne (BoundedProduct.u Fam) v ?_, rfl⟩
  exact Subtype.ext (funext fun i ↦ Ring.mul_inverse_cancel _ (Fam.isUnit_h i))

private def familyRing_u (Fam : AdmissibleFamily M ρ) : FamilyTestRing Fam :=
  ⟨BoundedProduct.u Fam, ⟨_, (familyBoundaryMap_spec Fam).1⟩⟩

private theorem familyRing_isUnit_u (Fam : AdmissibleFamily M ρ) : IsUnit (familyRing_u Fam) := by
  obtain ⟨u, hu⟩ := familyProduct_isUnit_u Fam
  let z := HorizontalField.ofPowerSeries H PowerSeries.X
  let mk := Ideal.Quotient.mk (vanishingIdeal Fam)
  have h : familyBoundaryMap Fam z = mk (u : BoundedProduct Fam) :=
    (familyBoundaryMap_spec Fam).1.trans (congrArg mk hu.symm)
  have hmul : mk (↑(u⁻¹) : BoundedProduct Fam) * familyBoundaryMap Fam z = 1 := by
    rw [h, ← map_mul, Units.inv_mul, map_one]
  have hz : familyBoundaryMap Fam z ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    have hinj := (familyBoundaryMap_spec Fam).2.2.2
    exact zero_ne_one (hinj ((map_zero _).trans (hmul.trans (map_one _).symm)))
  have hz' : z ≠ 0 := fun he ↦ hz (he.symm ▸ map_zero (familyBoundaryMap Fam))
  have hinv : familyBoundaryMap Fam z⁻¹ = mk (↑(u⁻¹) : BoundedProduct Fam) := by
    apply (IsUnit.map (familyBoundaryMap Fam) (isUnit_iff_ne_zero.mpr hz')).mul_right_cancel
    rw [← map_mul, inv_mul_cancel₀ hz', map_one, hmul]
  refine ⟨Units.mkOfMulEqOne (familyRing_u Fam)
    ⟨↑(u⁻¹), ⟨z⁻¹, hinv⟩⟩ ?_, rfl⟩
  apply Subtype.ext
  change BoundedProduct.u Fam * ↑u⁻¹ = 1
  rw [← hu, Units.mul_inv]

private theorem familyRing_isTopologicallyNilpotent_u (Fam : AdmissibleFamily M ρ) :
    IsTopologicallyNilpotent (familyRing_u Fam) := by
  apply (familyRing_nhds_basis Fam).tendsto_right_iff.mpr
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one Fam.hρ₀.le Fam.hρ₁
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  refine ((familyProduct_norm_le_iff Fam _ _).mpr fun i ↦ ?_).trans_lt hn
  refine familyMember_norm_le Fam i _ _ (pow_nonneg Fam.hρ₀.le _) fun x ↦ ?_
  change x.seminorm (((Fam.member i).pt.coord 1) ^ n) ≤ ρ ^ n
  rw [map_pow, x.normalized]

private theorem familyRing_isPseudoUniformizer_u (Fam : AdmissibleFamily M ρ) :
    Huber.IsPseudoUniformizer (familyRing_u Fam) :=
  Huber.isPseudoUniformizer_iff.mpr
    ⟨familyRing_isUnit_u Fam, familyRing_isTopologicallyNilpotent_u Fam⟩

end

theorem familyTestRing_isTateRing (Fam : AdmissibleFamily M ρ) :
    Huber.IsTateRing (FamilyTestRing Fam) := by
  let A : Subring (FamilyTestRing Fam) :=
    (familyProduct_unitBall Fam).comap (familyTestSubring Fam).subtype
  have ho : IsOpen (A : Set (FamilyTestRing Fam)) := A.toAddSubgroup.isOpen_of_mem_nhds
    ((familyRing_nhds_basis Fam).mem_of_superset (i := 1) zero_lt_one fun f h ↦
      (show BoundedProduct.norm Fam f.val < 1 from h).le)
  exact Huber.IsTateRing.of_isOpen_isBounded A ho
    (familyRing_isBounded_of_norm_le Fam A 1 zero_le_one fun _ h ↦ h)
    (familyRing_isPseudoUniformizer_u Fam)

instance instIsTateRingFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    Huber.IsTateRing (FamilyTestRing Fam) :=
  familyTestRing_isTateRing Fam

section

open Filter Topology Pointwise

private theorem familyRing_continuous_eval (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    Continuous ((BoundedProduct.eval Fam i).comp (familyTestSubring Fam).subtype :
      FamilyTestRing Fam →+* (Fam.member i).test.carrier) := by
  let φ : FamilyTestRing Fam →+* (Fam.member i).test.carrier :=
    (BoundedProduct.eval Fam i).comp (familyTestSubring Fam).subtype
  exact continuous_of_continuousAt_zero φ.toAddMonoidHom (by
    change Tendsto φ (𝓝 0) (𝓝 (φ 0))
    rw [map_zero, (familyMember_norm_basis Fam i).tendsto_right_iff]
    intro ε hε
    filter_upwards [(familyRing_nhds_basis Fam).mem_of_mem hε] with f hf
    exact ((familyProduct_norm_le_iff Fam f.val _).mp le_rfl i).trans_lt hf)

private theorem familyMember_norm_le_one_of_powerBounded (Fam : AdmissibleFamily M ρ) (i : ℕ)
    {a : (Fam.member i).test.carrier} (ha : Huber.IsPowerBounded a) :
    Fam.memberNorm i a ≤ 1 := by
  refine familyMember_norm_le Fam i a 1 zero_le_one fun x ↦ ?_
  have hball : {b | x.seminorm b < 1} ∈ 𝓝 (0 : (Fam.member i).test.carrier) :=
    x.continuous_seminorm.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact gt_mem_nhds zero_lt_one)
  obtain ⟨m, hm⟩ := (Huber.isPowerBounded_iff.mp ha).exists_pow_mul_subset
    ((Fam.member i).pt.isTopologicallyNilpotent 1) hball
  by_contra! hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ρ ^ m) hx
  have hsmall : x.seminorm (((Fam.member i).pt.coord 1) ^ m * a ^ n) < 1 :=
    hm (Set.mul_mem_mul (Set.mem_singleton _) ⟨n, rfl⟩)
  rw [map_mul, map_pow, map_pow, x.normalized] at hsmall
  exact (not_lt_of_ge ((div_lt_iff₀ (pow_pos Fam.hρ₀ m)).mp hn).le)
    (by rwa [mul_comm] at hsmall)

private theorem familyRing_norm_le_one_of_powerBounded (Fam : AdmissibleFamily M ρ)
    {f : FamilyTestRing Fam} (hf : Huber.IsPowerBounded f) : BoundedProduct.norm Fam f.val ≤ 1 :=
  (familyProduct_norm_le_iff Fam f.val 1).mpr fun i ↦
    familyMember_norm_le_one_of_powerBounded Fam i
      (Huber.IsPowerBounded.map_of_isPseudoUniformizer
        (familyRing_isPseudoUniformizer_u Fam)
        (familyRing_continuous_eval Fam i).continuousAt hf)

end

theorem familyTestRing_isUniform (Fam : AdmissibleFamily M ρ) :
    Huber.IsUniform (FamilyTestRing Fam) :=
  Huber.isUniform_iff.mpr
    (familyRing_isBounded_of_norm_le Fam _ 1 zero_le_one
      fun _ ↦ familyRing_norm_le_one_of_powerBounded Fam)

instance instIsUniformFamilyTestRing (Fam : AdmissibleFamily M ρ) :
    Huber.IsUniform (FamilyTestRing Fam) :=
  familyTestRing_isUniform Fam

theorem familyTestPlus_axioms (Fam : AdmissibleFamily M ρ) :
    (BoundedProduct.norm Fam (1 : BoundedProduct Fam) ≤ 1) ∧
    (BoundedProduct.norm Fam (0 : BoundedProduct Fam) ≤ 1) ∧
    (∀ f g : FamilyTestRing Fam,
      BoundedProduct.norm Fam f.val ≤ 1 → BoundedProduct.norm Fam g.val ≤ 1 →
      BoundedProduct.norm Fam (f.val * g.val) ≤ 1 ∧
      BoundedProduct.norm Fam (f.val + g.val) ≤ 1) ∧
    (∀ f : FamilyTestRing Fam,
      BoundedProduct.norm Fam f.val ≤ 1 → BoundedProduct.norm Fam (-f.val) ≤ 1) :=
  let A := familyProduct_unitBall Fam
  ⟨A.one_mem, A.zero_mem, fun _ _ hf hg ↦ ⟨A.mul_mem hf hg, A.add_mem hf hg⟩,
    fun _ hf ↦ A.neg_mem hf⟩

/-- The unit ball `R⁺ = { f ∈ R : ‖f‖ ≤ 1 }` of `FamilyTestRing Fam`. -/
@[expose] def familyTestPlus (Fam : AdmissibleFamily M ρ) : Subring (FamilyTestRing Fam) where
  carrier := { f | BoundedProduct.norm Fam f.val ≤ 1 }
  mul_mem' hf hg := ((familyTestPlus_axioms Fam).2.2.1 _ _ hf hg).1
  one_mem' := (familyTestPlus_axioms Fam).1
  add_mem' hf hg := ((familyTestPlus_axioms Fam).2.2.1 _ _ hf hg).2
  zero_mem' := (familyTestPlus_axioms Fam).2.1
  neg_mem' hf := (familyTestPlus_axioms Fam).2.2.2 _ hf

/-- Paper: Complete IV.1.3.1, p. 384. The unit ball restricted to sequences whose projections
lie in each member's chosen ring of integral elements. -/
@[expose] def compatiblePlus (Fam : AdmissibleFamily M ρ) : Subring (FamilyTestRing Fam) :=
  familyTestPlus Fam ⊓ ⨅ i : ℕ, (Fam.member i).test.plus.comap
    ((BoundedProduct.eval Fam i).comp (familyTestSubring Fam).subtype)

theorem mem_compatiblePlus_iff (Fam : AdmissibleFamily M ρ) (f : FamilyTestRing Fam) :
    f ∈ compatiblePlus Fam ↔ BoundedProduct.norm Fam f.val ≤ 1 ∧
      ∀ i, BoundedProduct.eval Fam i f.val ∈ (Fam.member i).test.plus := by
  simp only [compatiblePlus, Subring.mem_inf, Subring.mem_iInf, Subring.mem_comap]
  rfl

section

open Filter Topology

private theorem familyProduct_norm_pow_le (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam)
    (n : ℕ) : BoundedProduct.norm Fam (f ^ n) ≤ BoundedProduct.norm Fam f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (familyProduct_unitBall Fam).one_mem
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (familyProduct_norm_mul Fam _ _).trans
      (mul_le_mul_of_nonneg_right ih (familyProduct_norm_nonneg Fam f))

private theorem familyRing_isTopologicallyNilpotent_of_norm_lt_one
    (Fam : AdmissibleFamily M ρ) (f : FamilyTestRing Fam)
    (hf : BoundedProduct.norm Fam f.val < 1) : IsTopologicallyNilpotent f := by
  apply (familyRing_nhds_basis Fam).tendsto_right_iff.mpr
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (familyProduct_norm_nonneg Fam f.val) hf
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  exact (familyProduct_norm_pow_le Fam f.val n).trans_lt hn

end

/-- A bounded sequence of norm strictly below one is integral in each member test. -/
theorem mem_compatiblePlus_of_norm_lt_one (Fam : AdmissibleFamily M ρ) (f : FamilyTestRing Fam)
    (hf : BoundedProduct.norm Fam f.val < 1) :
    f ∈ compatiblePlus Fam :=
  (mem_compatiblePlus_iff Fam f).mpr ⟨hf.le, fun i ↦
    (Fam.member i).test.mem_plus_of_isTopologicallyNilpotent
      ((familyRing_isTopologicallyNilpotent_of_norm_lt_one Fam f hf).map
        (familyRing_continuous_eval Fam i))⟩

section

open Filter Topology

private theorem familyRing_powerBounded_of_norm_le_one (Fam : AdmissibleFamily M ρ)
    {f : FamilyTestRing Fam} (hf : BoundedProduct.norm Fam f.val ≤ 1) : Huber.IsPowerBounded f :=
  Huber.isPowerBounded_iff.mpr (familyRing_isBounded_of_norm_le Fam _ 1 zero_le_one (by
    rintro _ ⟨n, rfl⟩
    exact (familyProduct_norm_pow_le Fam f.val n).trans
      (pow_le_one₀ (familyProduct_norm_nonneg Fam f.val) hf)))

end

theorem compatiblePlus_eq_of_powerBounded (Fam : AdmissibleFamily M ρ)
    (hm : ∀ i, (Fam.member i).test.plus =
      Huber.powerBoundedSubring (Fam.member i).test.carrier) :
    compatiblePlus Fam = familyTestPlus Fam := by
  apply le_antisymm inf_le_left
  intro f hf
  refine (mem_compatiblePlus_iff Fam f).mpr ⟨hf, fun i ↦ ?_⟩
  rw [hm i]
  exact Huber.mem_powerBoundedSubring.mpr
    (Huber.IsPowerBounded.map_of_isPseudoUniformizer
      (familyRing_isPseudoUniformizer_u Fam)
      (familyRing_continuous_eval Fam i).continuousAt (familyRing_powerBounded_of_norm_le_one Fam hf))

theorem familyTest_huber_axioms (Fam : AdmissibleFamily M ρ) :
    IsOpen (compatiblePlus Fam : Set (FamilyTestRing Fam)) ∧
    compatiblePlus Fam ≤ Huber.powerBoundedSubring (FamilyTestRing Fam) ∧
    (∀ x : FamilyTestRing Fam, IsIntegral (compatiblePlus Fam) x → x ∈ compatiblePlus Fam) ∧
    (∀ b : 𝓞 H,
      (BoundedProduct.algebraMapB Fam b ∈ familyTestSubring Fam) ∧
      ∀ h : BoundedProduct.algebraMapB Fam b ∈ familyTestSubring Fam,
        (⟨BoundedProduct.algebraMapB Fam b, h⟩ : FamilyTestRing Fam) ∈ compatiblePlus Fam) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (compatiblePlus Fam).toAddSubgroup.isOpen_of_mem_nhds
    exact (familyRing_nhds_basis Fam).mem_of_superset (i := 1) zero_lt_one fun f hf ↦
      mem_compatiblePlus_of_norm_lt_one Fam f hf
  · intro f hf
    exact Huber.mem_powerBoundedSubring.mpr
      (familyRing_powerBounded_of_norm_le_one Fam ((mem_compatiblePlus_iff Fam f).mp hf).1)
  · intro f hf
    have hi (i : ℕ) : BoundedProduct.eval Fam i f.val ∈ (Fam.member i).test.plus := by
      let φ : FamilyTestRing Fam →+* (Fam.member i).test.carrier :=
        (BoundedProduct.eval Fam i).comp (familyTestSubring Fam).subtype
      let φplus := (φ.comp (compatiblePlus Fam).subtype).codRestrict (Fam.member i).test.plus
        (fun x ↦ ((mem_compatiblePlus_iff Fam x.val).mp x.property).2 i)
      exact (Fam.member i).test.isIntegrallyClosed_plus (φ f)
        (IsIntegral.map_of_comp_eq φplus φ rfl hf)
    refine (mem_compatiblePlus_iff Fam f).mpr ⟨(familyProduct_norm_le_iff Fam f.val 1).mpr
      (fun i ↦ familyMember_norm_le Fam i _ 1 zero_le_one
        fun x ↦ x.le_one_on_plus _ (hi i)), hi⟩
  · intro b
    refine ⟨⟨_, (familyBoundaryMap_spec Fam).2.1 b⟩, fun hb ↦ ?_⟩
    refine (mem_compatiblePlus_iff Fam ⟨_, hb⟩).mpr ⟨?_, fun i ↦ (Fam.member i).test.map_mem_plus b⟩
    exact (familyProduct_norm_le_iff Fam _ 1).mpr fun i ↦
      familyMember_norm_le Fam i _ 1 zero_le_one fun x ↦
        x.le_one_on_plus _ ((Fam.member i).test.map_mem_plus b)

/-- Paper: Complete IV.1.3.1, eq. (IV.1.3.1.2) (`iv:family`), pp. 383–384. The complete uniform Tate
affinoid test over `(B, B)` attached to an admissible family.
Generalization: For members with arbitrary plus rings, the ring of integral elements is
`compatiblePlus`. It equals the manuscript's unit ball for members with their unit balls. -/
@[expose] def familyTest (Fam : AdmissibleFamily M ρ) : UniformTateTest (𝓞 H) where
  carrier := FamilyTestRing Fam
  plus := compatiblePlus Fam
  isOpen_plus := (familyTest_huber_axioms Fam).1
  le_powerBounded := (familyTest_huber_axioms Fam).2.1
  isIntegrallyClosed_plus := (familyTest_huber_axioms Fam).2.2.1
  algebraMapB :=
    { toFun := fun b ↦ ⟨BoundedProduct.algebraMapB Fam b, ((familyTest_huber_axioms Fam).2.2.2 b).1⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  map_mem_plus b := ((familyTest_huber_axioms Fam).2.2.2 b).2 _

theorem familyTestProj_axioms (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    let toR : FamilyTestRing Fam →+* (Fam.member i).test.carrier :=
      (BoundedProduct.eval Fam i).comp (familyTestSubring Fam).subtype
    Continuous toR ∧
    (∀ f ∈ compatiblePlus Fam, toR f ∈ (Fam.member i).test.plus) :=
  ⟨familyRing_continuous_eval Fam i, fun f hf ↦ ((mem_compatiblePlus_iff Fam f).mp hf).2 i⟩

/-- Paper: Complete IV.1.3.1, p. 384. Projection morphism `R → A_i` onto the `i`-th member. -/
@[expose] def familyTestProj (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    familyTest Fam ⟶ (Fam.member i).test where
  toRingHom := (BoundedProduct.eval Fam i).comp (familyTestSubring Fam).subtype
  continuous_toRingHom := (familyTestProj_axioms Fam i).1
  map_mem_plus := (familyTestProj_axioms Fam i).2
  commutes := RingHom.ext fun _ ↦ rfl

section

open Filter Topology

private theorem familyBoundaryLift_norm_le (Fam : AdmissibleFamily M ρ) (f : FamilyTestRing Fam) :
    horizontalNorm H ρ (familyBoundaryLift Fam f) ≤ BoundedProduct.norm Fam f.val := by
  rw [← (familyBoundaryMap_spec Fam).2.2.1, familyBoundaryLift_spec]
  exact familyQuotient_norm_le Fam f.val

private theorem familyBoundaryLift_continuous (Fam : AdmissibleFamily M ρ) :
    Continuous (familyBoundaryLift Fam) := by
  apply continuous_of_continuousAt_zero (familyBoundaryLift Fam).toAddMonoidHom
  change Tendsto (familyBoundaryLift Fam) (𝓝 0) (𝓝 (familyBoundaryLift Fam 0))
  rw [map_zero]
  intro U hU
  let v := Valued.v (R := LaurentSeries H)
  obtain ⟨γ, hγ⟩ := (Valued.mem_nhds_zero (R := LaurentSeries H)).mp
    (show (U : Set (LaurentSeries H)) ∈ 𝓝 (0 : LaurentSeries H) from hU)
  let t := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have ht : t ≠ 0 := fun h ↦ Units.ne_zero γ
    (MonoidWithZeroHom.ValueGroup₀.embedding_injective (h.trans (map_zero _).symm))
  let k : ℤ := 1 - WithZero.log t
  have hk : WithZero.exp (-k) < t := by
    conv_rhs => rw [← WithZero.exp_log ht]
    rw [WithZero.exp_lt_exp]
    dsimp only [k]
    omega
  change (familyBoundaryLift Fam) ⁻¹' U ∈ 𝓝 (0 : FamilyTestRing Fam)
  apply Filter.mem_of_superset ((familyRing_nhds_basis Fam).mem_of_mem (zpow_pos Fam.hρ₀ k))
  intro f hf
  refine hγ ((v.restrict_lt_iff_lt_embedding).mpr ?_)
  exact ((familyHorizontal_norm_le_iff Fam _ k).mp
    ((familyBoundaryLift_norm_le Fam f).trans (show BoundedProduct.norm Fam f.val < ρ ^ k from hf).le)).trans_lt hk

private theorem familyBoundaryLift_mem_plus (Fam : AdmissibleFamily M ρ) (f : FamilyTestRing Fam)
    (hf : f ∈ compatiblePlus Fam) : familyBoundaryLift Fam f ∈ (horizontalTest H).plus := by
  have hb := (familyBoundaryLift_norm_le Fam f).trans ((mem_compatiblePlus_iff Fam f).mp hf).1
  have h0 := (familyHorizontal_norm_le_iff Fam (familyBoundaryLift Fam f) 0).mp
    ((zpow_zero ρ).symm ▸ hb)
  rw [neg_zero, WithZero.exp_zero] at h0
  apply (HorizontalField.mem_powerSeriesSubring_iff H _).mpr
  obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe H _).mp h0
  exact ⟨p, (HorizontalField.toLaurentSeries H).injective hp⟩

end

/-- Paper: Complete IV.1.3.1, p. 384. Existence and uniqueness of the boundary projection
`R → R / I = H((h))` sending each `f ∈ R` to its unique Laurent series class modulo `I`. -/
theorem existsUnique_familyTestToHorizontal (Fam : AdmissibleFamily M ρ) :
    ∃! π : familyTest Fam ⟶ horizontalTest H,
      ∀ f : FamilyTestRing Fam,
        familyBoundaryMap Fam (π.toRingHom f) =
          Ideal.Quotient.mk (vanishingIdeal Fam) f.val := by
  let π : familyTest Fam ⟶ horizontalTest H :=
    { toRingHom := familyBoundaryLift Fam
      continuous_toRingHom := familyBoundaryLift_continuous Fam
      map_mem_plus := familyBoundaryLift_mem_plus Fam
      commutes := RingHom.ext fun b ↦ (familyBoundaryMap_spec Fam).2.2.2
        ((familyBoundaryLift_spec Fam ((familyTest Fam).algebraMapB b)).trans
          ((familyBoundaryMap_spec Fam).2.1 b).symm) }
  refine ⟨π, familyBoundaryLift_spec Fam, fun π' h ↦ ?_⟩
  apply UniformTateTest.Hom.ext
  exact RingHom.ext fun f ↦ (familyBoundaryMap_spec Fam).2.2.2
    ((h f).trans (familyBoundaryLift_spec Fam f).symm)

/-- Paper: Complete IV.1.3.1, p. 384. The boundary morphism `R → R / I = H((h))` in
`UniformTateTest (𝓞 H)`. -/
def familyTestToHorizontal (Fam : AdmissibleFamily M ρ) :
    familyTest Fam ⟶ horizontalTest H :=
  (existsUnique_familyTestToHorizontal Fam).exists.choose

/-- Characterization of `familyTestToHorizontal`: it lifts `f ↦ f mod I` along `familyBoundaryMap`,
is surjective, and has kernel `{ f ∈ R | f.val ∈ vanishingIdeal Fam }`. -/
theorem familyTestToHorizontal_spec (Fam : AdmissibleFamily M ρ) :
    (∀ f : FamilyTestRing Fam,
      familyBoundaryMap Fam ((familyTestToHorizontal Fam).toRingHom f) =
        Ideal.Quotient.mk (vanishingIdeal Fam) f.val) ∧
    Function.Surjective (familyTestToHorizontal Fam).toRingHom ∧
    (∀ f : FamilyTestRing Fam,
      (familyTestToHorizontal Fam).toRingHom f = 0 ↔ f.val ∈ vanishingIdeal Fam) := by
  have h := (existsUnique_familyTestToHorizontal Fam).exists.choose_spec
  have hinj := (familyBoundaryMap_spec Fam).2.2.2
  refine ⟨h, fun y ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (familyBoundaryMap Fam y)
    let f : FamilyTestRing Fam := ⟨x, ⟨y, hx.symm⟩⟩
    exact ⟨f, hinj ((h f).trans hx)⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← h f, ← map_zero (familyBoundaryMap Fam)]
    exact hinj.eq_iff.symm

section

open Filter Topology

private theorem familyMember_norm_mul (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (a b : (Fam.member i).test.carrier) :
    Fam.memberNorm i (a * b) ≤ Fam.memberNorm i a * Fam.memberNorm i b :=
  (normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁).2.2.2.1 a b

private theorem familyMember_seminorm_le (Fam : AdmissibleFamily M ρ) (i : ℕ)
    (x : RankOneSpectrum (Fam.member i).test ((Fam.member i).pt.coord 1) ρ)
    (a : (Fam.member i).test.carrier) : x.seminorm a ≤ Fam.memberNorm i a :=
  le_csSup ((normalizedSpectralNorm_spec _ _ (Fam.isUnit_h i)
    ((Fam.member i).pt.isTopologicallyNilpotent 1) ρ Fam.hρ₀ Fam.hρ₁).1 a) ⟨x, rfl⟩

private theorem familyMember_norm_sum_le (Fam : AdmissibleFamily M ρ) (i : ℕ)
    {s : Finset ℕ} {a : ℕ → (Fam.member i).test.carrier} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ j ∈ s, Fam.memberNorm i (a j) ≤ C) : Fam.memberNorm i (∑ j ∈ s, a j) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact familyMember_norm_le Fam i 0 C hC fun x ↦ (map_zero x.seminorm).trans_le hC
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (familyMember_norm_add Fam i _ _).trans
      (max_le (ha j (Finset.mem_insert_self _ _)) (ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)))

private theorem familyMember_norm_hasSum_le (Fam : AdmissibleFamily M ρ) (i : ℕ)
    {a : ℕ → (Fam.member i).test.carrier} {x : (Fam.member i).test.carrier}
    {C : ℝ} (ha : HasSum a x) (hC : 0 ≤ C) (hbound : ∀ n, Fam.memberNorm i (a n) ≤ C) :
    Fam.memberNorm i x ≤ C := by
  by_contra! hx
  have ht : Tendsto (fun s : Finset ℕ ↦ x - ∑ n ∈ s, a n) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : Finset ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    have hs : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, a n) atTop (𝓝 x) := ha
    simpa only [sub_self] using hc.sub hs
  obtain ⟨s, hs⟩ := ((familyMember_norm_basis Fam i).tendsto_right_iff.mp
    ht (Fam.memberNorm i x) (hC.trans_lt hx)).exists
  have h := (familyMember_norm_add Fam i (x - ∑ n ∈ s, a n) (∑ n ∈ s, a n)).trans_lt
    (max_lt (show Fam.memberNorm i (x - ∑ n ∈ s, a n) < Fam.memberNorm i x from hs)
      ((familyMember_norm_sum_le Fam i hC fun n _ ↦ hbound n).trans_lt hx))
  rw [sub_add_cancel] at h
  exact (lt_irrefl _) h

private theorem familyMember_norm_pow_sub_le (Fam : AdmissibleFamily M ρ) (i : ℕ)
    {x y : (Fam.member i).test.carrier} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (hx : Fam.memberNorm i x ≤ r) (hy : Fam.memberNorm i y ≤ r) {k : ℕ} (hk : 2 ≤ k) :
    Fam.memberNorm i (x ^ k - y ^ k) ≤ r * Fam.memberNorm i (x - y) := by
  rw [← (Commute.all x y).geom_sum₂_mul]
  refine (familyMember_norm_mul Fam i _ _).trans
    (mul_le_mul_of_nonneg_right (familyMember_norm_sum_le Fam i hr0 ?_)
      (familyMember_norm_nonneg Fam i _))
  intro j hj
  have hjk := Finset.mem_range.mp hj
  refine familyMember_norm_le Fam i _ r hr0 fun v ↦ ?_
  rw [map_mul, map_pow, map_pow]
  calc
    v.seminorm x ^ j * v.seminorm y ^ (k - 1 - j) ≤ r ^ j * r ^ (k - 1 - j) :=
      mul_le_mul (pow_le_pow_left₀ (apply_nonneg v.seminorm x)
        ((familyMember_seminorm_le Fam i v x).trans hx) _)
        (pow_le_pow_left₀ (apply_nonneg v.seminorm y) ((familyMember_seminorm_le Fam i v y).trans hy) _)
        (pow_nonneg (apply_nonneg v.seminorm y) _) (pow_nonneg hr0 _)
    _ = r ^ (k - 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ r := by simpa only [pow_one] using pow_le_pow_of_le_one hr0 hr (show 1 ≤ k - 1 by omega)

private theorem familyMember_norm_series_sub_le (Fam : AdmissibleFamily M ρ) (i : ℕ)
    {a : ℕ → (Fam.member i).test.carrier} (ha : ∀ k, Fam.memberNorm i (a k) ≤ 1)
    {x y s t : (Fam.member i).test.carrier} {r C : ℝ} (hr : r < 1) (hC : 0 ≤ C) (hCr : C * r < 1)
    (hx : Fam.memberNorm i x ≤ r) (hy : Fam.memberNorm i y ≤ r)
    (hu : IsUnit (a 1)) (hInv : Fam.memberNorm i (Ring.inverse (a 1)) ≤ C)
    (hs : HasSum (fun k ↦ a k * x ^ k) s) (ht : HasSum (fun k ↦ a k * y ^ k) t) :
    Fam.memberNorm i (x - y) ≤ C * Fam.memberNorm i (s - t) := by
  classical
  let N := Fam.memberNorm i
  let d := x - y
  let e := s - t - a 1 * d
  have hr0 : 0 ≤ r := (familyMember_norm_nonneg Fam i x).trans hx
  -- Removing the linear term leaves powers of degree at least two.
  have he : N e ≤ r * N d := by
    apply familyMember_norm_hasSum_le Fam i ((hs.sub ht).sub (hasSum_ite_eq (1 : ℕ) (a 1 * d)))
      (mul_nonneg hr0 (familyMember_norm_nonneg Fam i d))
    intro k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hz : a k * x ^ k - a k * y ^ k - (if k = 1 then a 1 * d else 0) = 0 := by
        interval_cases k
        · simp only [pow_zero, sub_self, Nat.zero_ne_one, ite_false]
        · simp only [pow_one, ite_true, d, mul_sub, sub_self]
      rw [hz]
      exact familyMember_norm_le Fam i 0 _ (mul_nonneg hr0 (familyMember_norm_nonneg Fam i d))
        fun v ↦ (map_zero v.seminorm).trans_le (mul_nonneg hr0 (familyMember_norm_nonneg Fam i d))
    · rw [ite_eq_right (by omega), sub_zero, ← mul_sub]
      exact (familyMember_norm_mul Fam i _ _).trans
        ((mul_le_of_le_one_left (familyMember_norm_nonneg Fam i _) (ha k)).trans
          (familyMember_norm_pow_sub_le Fam i hr0 hr.le hx hy hk))
  have hd : d = Ring.inverse (a 1) * ((s - t) - e) := by
    dsimp only [e]
    rw [sub_sub_cancel, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hle : N d ≤ C * max (N (s - t)) (r * N d) := calc
    N d = N (Ring.inverse (a 1) * ((s - t) - e)) := congrArg N hd
    _ ≤ N (Ring.inverse (a 1)) * N ((s - t) - e) := familyMember_norm_mul Fam i _ _
    _ ≤ C * max (N (s - t)) (r * N d) := by
      apply mul_le_mul hInv _ (familyMember_norm_nonneg Fam i _) hC
      rw [sub_eq_add_neg]
      exact (familyMember_norm_add Fam i _ _).trans (max_le_max le_rfl
        ((familyMember_norm_neg Fam i e).trans_le he))
  by_contra! hlt
  rw [mul_max_of_nonneg _ _ hC, ← mul_assoc] at hle
  have hdpos := (mul_nonneg hC (familyMember_norm_nonneg Fam i (s - t))).trans_lt hlt
  exact (not_lt_of_ge hle) (max_lt hlt (mul_lt_of_lt_one_left hdpos hCr))

end

section

open Filter Topology

private theorem familyHorizontal_norm_lt_one (Fam : AdmissibleFamily M ρ) {x : HorizontalField H}
    (hx : IsTopologicallyNilpotent x) : horizontalNorm H ρ x < 1 := by
  let v := Valued.v (R := LaurentSeries H)
  have hU : {a : LaurentSeries H | v.restrict a < 1} ∈ 𝓝 (0 : LaurentSeries H) :=
    (Valued.hasBasis_nhds_zero (LaurentSeries H) _).mem_of_mem (i := 1) trivial
  obtain ⟨n, hn⟩ := (show IsTopologicallyNilpotent (HorizontalField.toLaurentSeries H x) from
    hx).exists_pow_mem_of_mem_nhds hU
  have hv : v (HorizontalField.toLaurentSeries H x) < 1 := by
    have h := v.restrict_lt_one_iff.mp hn
    rw [map_pow] at h
    exact lt_of_not_ge fun hge ↦ h.not_ge (one_le_pow₀ hge)
  have hv' : v (HorizontalField.toLaurentSeries H x) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases hz : v (HorizontalField.toLaurentSeries H x) = 0
    · rw [hz]
      exact zero_le
    · rw [← WithZero.exp_log hz, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv
      rw [← WithZero.exp_log hz, WithZero.exp_le_exp]
      omega
  exact ((familyHorizontal_norm_le_iff Fam x 1).mpr hv').trans_lt
    ((zpow_one ρ).trans_lt Fam.hρ₁)

private theorem familyRing_eval_ext (Fam : AdmissibleFamily M ρ) {f g : FamilyTestRing Fam}
    (h : ∀ i, (familyTestProj Fam i).toRingHom f = (familyTestProj Fam i).toRingHom g) : f = g :=
  Subtype.ext (Subtype.ext (funext h))

private theorem familyEval_congr {B : Type u} [CommRing B] {G : FormalGroup B}
    (S : UniformTateTest B) (P : FormalGroupHom G G) {x y : S.carrier}
    (h : x = y) (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) :
    S.evalFormalEndo P x hx = S.evalFormalEndo P y hy := by
  subst y
  rfl

private theorem familyDivision_eval_sub_mem_vanishing (Fam : AdmissibleFamily M ρ) (n : ℕ+)
    (f : FamilyTestRing Fam) (hnil : IsTopologicallyNilpotent f)
    (hfπ : (familyTestToHorizontal Fam).toRingHom f = (horizontalPoint M).coord n)
    (e : FamilyTestRing Fam) (he : e = (familyTest Fam).evalFormalEndo (M.action.act (n : 𝓞 F)) f hnil) :
    (e - familyRing_u Fam).val ∈ vanishingIdeal Fam := by
  let π := familyTestToHorizontal Fam
  let P := M.action.act (n : 𝓞 F)
  have huπ : π.toRingHom (familyRing_u Fam) = (horizontalPoint M).coord 1 := by
    apply (familyBoundaryMap_spec Fam).2.2.2
    rw [(familyTestToHorizontal_spec Fam).1, horizontalPoint_coord, horizontalCoordSeries_one,
      (familyBoundaryMap_spec Fam).1]
    rfl
  apply ((familyTestToHorizontal_spec Fam).2.2 (e - familyRing_u Fam)).mp
  have hcompat := (horizontalPoint M).compat 1 n
  simp only [one_mul] at hcompat
  have heval := UniformTateTest.evalFormalEndo_map π P f hnil
  have hπe : π.toRingHom e = (horizontalPoint M).coord 1 :=
    (congrArg π.toRingHom he).trans
      (heval.trans ((familyEval_congr (horizontalTest H) P hfπ _ _).trans hcompat.symm))
  exact (map_sub π.toRingHom e (familyRing_u Fam)).trans
    (sub_eq_zero.mpr (hπe.trans huπ.symm))

private theorem familyDivision_member_norm_le (Fam : AdmissibleFamily M ρ) (n : ℕ+) (i : ℕ)
    {x : (Fam.member i).test.carrier} (hxnil : IsTopologicallyNilpotent x)
    {r C : ℝ} (hr : r < 1) (hC : 0 ≤ C) (hCr : C * r < 1)
    (hx : Fam.memberNorm i x ≤ r) (hy : Fam.memberNorm i ((Fam.member i).pt.coord n) ≤ r)
    (hu : IsUnit ((Fam.member i).test.algebraMapB ((n : ℕ) : 𝓞 H)))
    (hInv : Fam.memberNorm i (Ring.inverse ((Fam.member i).test.algebraMapB ((n : ℕ) : 𝓞 H))) ≤ C) :
    Fam.memberNorm i (x - (Fam.member i).pt.coord n) ≤ C * Fam.memberNorm i
      ((Fam.member i).test.evalFormalEndo (M.action.act (n : 𝓞 F)) x hxnil -
        (Fam.member i).pt.coord 1) := by
  let S := (Fam.member i).test
  let P := M.action.act (n : 𝓞 F)
  let a := fun k ↦ S.algebraMapB (PowerSeries.coeff k P.toPowerSeries)
  have ha (k : ℕ) : Fam.memberNorm i (a k) ≤ 1 := familyMember_norm_le Fam i _ 1 zero_le_one
    fun v ↦ v.le_one_on_plus _ (S.map_mem_plus _)
  have ha1 : a 1 = S.algebraMapB ((n : ℕ) : 𝓞 H) := by
    dsimp only [a, P]
    rw [M.action.coeff_one_act, map_natCast]
  have hs := S.hasSum_evalFormalEndo P x hxnil
  have hc := (Fam.member i).pt.compat 1 n
  simp only [one_mul] at hc
  have ht := S.hasSum_evalFormalEndo P ((Fam.member i).pt.coord n)
    ((Fam.member i).pt.isTopologicallyNilpotent n)
  rw [← hc] at ht
  exact familyMember_norm_series_sub_le Fam i ha hr hC hCr hx hy
    (ha1.symm ▸ hu) (ha1.symm ▸ hInv) hs ht

private theorem familyDivision_sub_mem_vanishing (Fam : AdmissibleFamily M ρ) (n : ℕ+)
    (f : FamilyTestRing Fam) (hf : BoundedProduct.norm Fam f.val < 1)
    (hfπ : (familyTestToHorizontal Fam).toRingHom f = (horizontalPoint M).coord n)
    (w : BoundedProduct Fam) (hw : ∀ i, w.val i = (Fam.member i).pt.coord n) :
    f.val - w ∈ vanishingIdeal Fam := by
  let P := M.action.act (n : 𝓞 F)
  let hnil := familyRing_isTopologicallyNilpotent_of_norm_lt_one Fam f hf
  let e : FamilyTestRing Fam := (familyTest Fam).evalFormalEndo P f hnil
  let d := e - familyRing_u Fam
  have hd : d.val ∈ vanishingIdeal Fam := familyDivision_eval_sub_mem_vanishing Fam n f hnil hfπ e rfl
  obtain ⟨r₀, hr₀, hw₀⟩ := Fam.cond_b n
  let r := max r₀ (BoundedProduct.norm Fam f.val)
  have hr : r < 1 := max_lt hr₀ hf
  have hr0 : 0 ≤ r := (familyProduct_norm_nonneg Fam f.val).trans (le_max_right _ _)
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  have hr'₀ := hr0.trans_lt hrr'
  let C := r'⁻¹
  have hC : 1 < C := (one_lt_inv₀ hr'₀).mpr hr'
  let b : 𝓞 H := (n : ℕ)
  have hb : b ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hcond := Fam.cond_a b hb
  have hcondC := hcond.2.2.eventually (gt_mem_nhds hC)
  have hle : ∀ᶠ i in cofinite, Fam.memberNorm i ((f.val - w).val i) ≤
      C * Fam.memberNorm i (d.val.val i) := by
    filter_upwards [hcond.1, hcondC] with i hi hCi
    let S := (Fam.member i).test
    let x := f.val.val i
    have hxnil : IsTopologicallyNilpotent x :=
      hnil.map (familyTestProj Fam i).continuous_toRingHom
    have hdelta : d.val.val i = S.evalFormalEndo P x hxnil - (Fam.member i).pt.coord 1 := by
      have he := UniformTateTest.evalFormalEndo_map (familyTestProj Fam i) P f hnil
      exact congrArg (fun z ↦ z - (Fam.member i).pt.coord 1) he
    have hw' : (f.val - w).val i = x - (Fam.member i).pt.coord n :=
      congrArg (fun y ↦ x - y) (hw i)
    rw [hw', hdelta]
    exact familyDivision_member_norm_le Fam n i hxnil hr (zero_le_one.trans hC.le)
      ((inv_mul_lt_one₀ hr'₀).mpr hrr')
      (((familyProduct_norm_le_iff Fam f.val _).mp le_rfl i).trans (le_max_right _ _))
      ((hw₀ i).trans (le_max_left _ _)) hi
      (show Fam.memberNorm i (Ring.inverse (S.algebraMapB b)) < C from hCi).le
  have ht : Tendsto (fun i ↦ C * Fam.memberNorm i (d.val.val i)) cofinite (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ ↦ C) cofinite (𝓝 C) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul
      (show Tendsto (fun i ↦ Fam.memberNorm i (d.val.val i)) cofinite (𝓝 0) from hd)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun i ↦ familyMember_norm_nonneg Fam i _) hle

private theorem familyDivision_coord (Fam : AdmissibleFamily M ρ) (n : ℕ+) :
    ∃ f : FamilyTestRing Fam, BoundedProduct.norm Fam f.val < 1 ∧
      (∀ i, (familyTestProj Fam i).toRingHom f = (Fam.member i).pt.coord n) ∧
      (familyTestToHorizontal Fam).toRingHom f = (horizontalPoint M).coord n := by
  let y := (horizontalPoint M).coord n
  obtain ⟨a, ha, ha₁⟩ := familyQuotient_exists_rep_lt Fam (familyBoundaryMap Fam y) 1
    ((familyBoundaryMap_spec Fam).2.2.1 y ▸
      familyHorizontal_norm_lt_one Fam ((horizontalPoint M).isTopologicallyNilpotent n))
  let f : FamilyTestRing Fam := ⟨a, ⟨y, ha.symm⟩⟩
  have hf : (familyTestToHorizontal Fam).toRingHom f = y :=
    (familyBoundaryMap_spec Fam).2.2.2 (((familyTestToHorizontal_spec Fam).1 f).trans ha)
  obtain ⟨r, hr, hw⟩ := Fam.cond_b n
  let w : BoundedProduct Fam := ⟨fun i ↦ (Fam.member i).pt.coord n, ⟨r, hw⟩⟩
  have heq : Ideal.Quotient.mk (vanishingIdeal Fam) f.val = Ideal.Quotient.mk (vanishingIdeal Fam) w :=
    Ideal.Quotient.eq.mpr (familyDivision_sub_mem_vanishing Fam n f ha₁ hf w fun _ ↦ rfl)
  let fn : FamilyTestRing Fam := ⟨w, ⟨y, ha.symm.trans heq⟩⟩
  exact ⟨fn, ((familyProduct_norm_le_iff Fam w r).mpr hw).trans_lt hr, fun _ ↦ rfl,
    (familyBoundaryMap_spec Fam).2.2.2
      (((familyTestToHorizontal_spec Fam).1 fn).trans (heq.symm.trans ha))⟩

end

/-- Paper: Complete IV.1.3.1, p. 383. Existence and uniqueness of the point of the punctured
division tower `X` over `R` whose projection to `A_i` is `(Fam.member i).pt` and whose reduction
modulo `I` is the horizontal point `T → X` of (IV.1.1.4.1) (`h_n ≡ ℓ⁻¹(ℓ(h)/n) mod I`). -/
theorem existsUnique_familyPoint (Fam : AdmissibleFamily M ρ) :
    ∃! x : PuncturedTowerPoint M.action (familyTest Fam),
      (∀ i : ℕ, x.map (familyTestProj Fam i) = (Fam.member i).pt) ∧
      x.map (familyTestToHorizontal Fam) = horizontalPoint M := by
  classical
  choose a ha hproj hπ using familyDivision_coord Fam
  have hnil (n : ℕ+) := familyRing_isTopologicallyNilpotent_of_norm_lt_one Fam (a n) (ha n)
  let x : PuncturedTowerPoint M.action (familyTest Fam) :=
    { coord := a
      isTopologicallyNilpotent := hnil
      compat := fun n r ↦ familyRing_eval_ext Fam fun i ↦ by
        have he := UniformTateTest.evalFormalEndo_map (familyTestProj Fam i)
          (M.action.act (r : 𝓞 F)) (a (n * r)) (hnil (n * r))
        have harg := familyEval_congr (Fam.member i).test (M.action.act (r : 𝓞 F))
          (hproj (n * r) i).symm
          ((Fam.member i).pt.isTopologicallyNilpotent (n * r))
          ((hnil (n * r)).map (familyTestProj Fam i).continuous_toRingHom)
        exact (hproj n i).trans (((Fam.member i).pt.compat n r).trans (harg.trans he.symm))
      punctured := by
        refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) ?_
        have hu : a 1 = familyRing_u Fam := familyRing_eval_ext Fam fun i ↦ hproj 1 i
        exact hu.symm ▸ familyRing_isUnit_u Fam }
  refine ⟨x, ⟨fun i ↦ PuncturedTowerPoint.ext (funext fun n ↦ hproj n i),
    PuncturedTowerPoint.ext (funext hπ)⟩, fun z hz ↦ ?_⟩
  apply PuncturedTowerPoint.ext
  funext n
  exact familyRing_eval_ext Fam fun i ↦
    (congrFun (congrArg PuncturedTowerPoint.coord (hz.1 i)) n).trans (hproj n i).symm

/-- The canonical point of `X` over `familyTest Fam` (`TestOverX M`). -/
@[expose] def familyTestObj (Fam : AdmissibleFamily M ρ) : TestOverX M :=
  ⟨familyTest Fam, (existsUnique_familyPoint Fam).exists.choose⟩

/-- Characterization of `familyTestObj`: it restricts to `Fam.member i` on each member and to
`horizontalTestObj M` modulo `I`. -/
theorem familyTestObj_spec (Fam : AdmissibleFamily M ρ) :
    (∀ i : ℕ, (familyTestObj Fam).pt.map (familyTestProj Fam i) = (Fam.member i).pt) ∧
    (familyTestObj Fam).pt.map (familyTestToHorizontal Fam) = horizontalPoint M :=
  (existsUnique_familyPoint Fam).exists.choose_spec

section

open Filter Topology

private theorem familyProduct_norm_sub (Fam : AdmissibleFamily M ρ) (f g : BoundedProduct Fam) :
    BoundedProduct.norm Fam (f - g) ≤ max (BoundedProduct.norm Fam f) (BoundedProduct.norm Fam g) := by
  refine (familyProduct_norm_le_iff Fam _ _).mpr fun i ↦ ?_
  have he : (f - g).val i = f.val i - g.val i := rfl
  rw [he, sub_eq_add_neg]
  have h := familyMember_norm_add Fam i (f.val i) (-g.val i)
  rw [familyMember_norm_neg] at h
  exact h.trans (max_le_max ((familyProduct_norm_le_iff Fam f _).mp le_rfl i)
    ((familyProduct_norm_le_iff Fam g _).mp le_rfl i))

private def familyProduct_restrict (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Tendsto σ cofinite cofinite) : BoundedProduct Fam →+* BoundedProduct (Fam.subfamily σ hσ) where
  toFun f := ⟨fun i ↦ f.val (σ i), let ⟨C, hC⟩ := f.property; ⟨C, fun i ↦ hC (σ i)⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private theorem familyProduct_norm_restrict_le (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Tendsto σ cofinite cofinite) (f : BoundedProduct Fam) :
    BoundedProduct.norm (Fam.subfamily σ hσ) (familyProduct_restrict Fam σ hσ f) ≤
      BoundedProduct.norm Fam f :=
  (familyProduct_norm_le_iff (Fam.subfamily σ hσ) _ _).mpr fun i ↦
    (familyProduct_norm_le_iff Fam f _).mp le_rfl (σ i)

private def familyQuotient_restrict (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Tendsto σ cofinite cofinite) :
    BoundedProduct Fam ⧸ vanishingIdeal Fam →+*
      BoundedProduct (Fam.subfamily σ hσ) ⧸ vanishingIdeal (Fam.subfamily σ hσ) :=
  Ideal.Quotient.lift (vanishingIdeal Fam)
    ((Ideal.Quotient.mk (vanishingIdeal (Fam.subfamily σ hσ))).comp
      (familyProduct_restrict Fam σ hσ))
    (fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (show familyProduct_restrict Fam σ hσ f ∈ vanishingIdeal (Fam.subfamily σ hσ) from
        (show Tendsto (fun i ↦ Fam.memberNorm i (f.val i)) cofinite (𝓝 0) from hf).comp hσ))

private theorem familyQuotient_restrict_mk (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Tendsto σ cofinite cofinite) (f : BoundedProduct Fam) :
    familyQuotient_restrict Fam σ hσ (Ideal.Quotient.mk (vanishingIdeal Fam) f) =
      Ideal.Quotient.mk (vanishingIdeal (Fam.subfamily σ hσ)) (familyProduct_restrict Fam σ hσ f) :=
  Ideal.Quotient.lift_mk _ _ _

open scoped RatFunc

private def familyHorizontal_ratFunc (H : Type u) [Field H] : RatFunc H →+* HorizontalField H :=
  (HorizontalField.toLaurentSeries H).symm.toRingHom.comp (algebraMap (RatFunc H) (LaurentSeries H))

private theorem familyHorizontal_toLaurentSeries_ratFunc (H : Type u) [Field H] (q : RatFunc H) :
    HorizontalField.toLaurentSeries H (familyHorizontal_ratFunc H q) =
      algebraMap (RatFunc H) (LaurentSeries H) q :=
  (HorizontalField.toLaurentSeries H).apply_symm_apply _

private theorem familyHorizontal_ratFunc_agree {A : Type*} [CommRing A]
    (φ ψ : HorizontalField H →+* A)
    (hB : ∀ b : 𝓞 H, φ (algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H b)) =
      ψ (algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H b)))
    (hX : φ (HorizontalField.ofPowerSeries H PowerSeries.X) =
      ψ (HorizontalField.ofPowerSeries H PowerSeries.X)) :
    ∀ q, φ (familyHorizontal_ratFunc H q) = ψ (familyHorizontal_ratFunc H q) := by
  have hH : φ.comp (algebraMap H (HorizontalField H)) =
      ψ.comp (algebraMap H (HorizontalField H)) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 H)) (RingHom.ext hB)
  have he : φ.comp (familyHorizontal_ratFunc H) = ψ.comp (familyHorizontal_ratFunc H) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial H))
    apply Polynomial.ringHom_ext
    · intro a
      change φ (familyHorizontal_ratFunc H (algebraMap (Polynomial H) (RatFunc H)
        (Polynomial.C a))) = ψ (familyHorizontal_ratFunc H (algebraMap (Polynomial H) (RatFunc H)
          (Polynomial.C a)))
      rw [RatFunc.algebraMap_C]
      have hc : familyHorizontal_ratFunc H (RatFunc.C a) = algebraMap H (HorizontalField H) a := by
        apply (HorizontalField.toLaurentSeries H).injective
        rw [familyHorizontal_toLaurentSeries_ratFunc, HorizontalField.algebraMap_eq,
          HorizontalField.toLaurentSeries_ofPowerSeries]
        exact (by simpa only [Polynomial.coe_C, RatFunc.coePolynomial_eq_algebraMap,
          RatFunc.algebraMap_C] using (RatFunc.coe_coe (Polynomial.C a)).symm)
      rw [hc]
      exact DFunLike.congr_fun hH a
    · change φ (familyHorizontal_ratFunc H
        (algebraMap (Polynomial H) (RatFunc H) Polynomial.X)) =
        ψ (familyHorizontal_ratFunc H (algebraMap (Polynomial H) (RatFunc H) Polynomial.X))
      rw [RatFunc.algebraMap_X]
      have hx : familyHorizontal_ratFunc H RatFunc.X = HorizontalField.ofPowerSeries H PowerSeries.X := by
        apply (HorizontalField.toLaurentSeries H).injective
        rw [familyHorizontal_toLaurentSeries_ratFunc, HorizontalField.toLaurentSeries_ofPowerSeries]
        exact (RatFunc.coe_X (F := H)).trans (PowerSeries.coe_X (R := H)).symm
      rw [hx]
      exact hX
  exact DFunLike.congr_fun he

private theorem familyHorizontal_ratFunc_approx (Fam : AdmissibleFamily M ρ) (s : HorizontalField H)
    (ε : ℝ) (hε : 0 < ε) : ∃ q, horizontalNorm H ρ (s - familyHorizontal_ratFunc H q) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε Fam.hρ₁
  let γ := Units.mk0 (WithZero.exp (-(n : ℤ))) WithZero.exp_ne_zero
  obtain ⟨q, hq⟩ := LaurentSeries.exists_ratFunc_val_lt (HorizontalField.toLaurentSeries H s) γ
  refine ⟨q, ((familyHorizontal_norm_le_iff Fam _ (n : ℤ)).mpr ?_).trans_lt ?_⟩
  · rw [map_sub, familyHorizontal_toLaurentSeries_ratFunc]
    exact hq.le
  · rwa [zpow_natCast]

private theorem familyQuotient_restrict_boundary (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Tendsto σ cofinite cofinite) (s : HorizontalField H) :
    familyQuotient_restrict Fam σ hσ (familyBoundaryMap Fam s) =
      familyBoundaryMap (Fam.subfamily σ hσ) s := by
  let T := Fam.subfamily σ hσ
  let τ := familyQuotient_restrict Fam σ hσ
  let φ := τ.comp (familyBoundaryMap Fam)
  let ψ := familyBoundaryMap T
  let mk := Ideal.Quotient.mk (vanishingIdeal T)
  have hrat := familyHorizontal_ratFunc_agree φ ψ (by
    intro b
    change τ (familyBoundaryMap Fam _) = familyBoundaryMap T _
    rw [(familyBoundaryMap_spec Fam).2.1, (familyBoundaryMap_spec T).2.1,
      familyQuotient_restrict_mk]
    rfl) (by
    change τ (familyBoundaryMap Fam _) = familyBoundaryMap T _
    rw [(familyBoundaryMap_spec Fam).1, (familyBoundaryMap_spec T).1, familyQuotient_restrict_mk]
    rfl)
  -- The two maps agree on rational functions. An arbitrarily close rational approximation
  -- therefore gives an arbitrarily small representative of the difference.
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal T) (φ s - ψ s)
  have hI : w ∈ vanishingIdeal T := by
    apply familyVanishing_of_small_reps T
    intro ε hε
    obtain ⟨q, hq⟩ := familyHorizontal_ratFunc_approx Fam s ε hε
    let x := s - familyHorizontal_ratFunc H q
    obtain ⟨a, ha, haε⟩ := familyQuotient_exists_rep_lt Fam (familyBoundaryMap Fam x) ε
      (by rwa [(familyBoundaryMap_spec Fam).2.2.1])
    obtain ⟨b, hb, hbε⟩ := familyQuotient_exists_rep_lt T (ψ x) ε
      (by rwa [(familyBoundaryMap_spec T).2.2.1 x])
    let a' := familyProduct_restrict Fam σ hσ a
    refine ⟨a' - b, ?_, (familyProduct_norm_sub T _ _).trans_lt
      (max_lt ((familyProduct_norm_restrict_le Fam σ hσ a).trans_lt haε) hbε)⟩
    have ha' : mk a' = φ x :=
      (familyQuotient_restrict_mk Fam σ hσ a).symm.trans (congrArg τ ha)
    calc
      mk (a' - b) = φ x - ψ x := by rw [map_sub, ha', hb]
      _ = φ s - ψ s := by simp only [x, map_sub, hrat, sub_sub_sub_cancel_right]
      _ = mk w := hw.symm
  exact sub_eq_zero.mp (hw.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hI))

end

/-- Restriction ring homomorphism `R →+* R_σ` for a subfamily `σ : ℕ → ℕ` tending to infinity. -/
theorem subfamilyRingHom_exists (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite) :
    ∃! φ : FamilyTestRing Fam →+* FamilyTestRing (Fam.subfamily σ hσ),
      (∀ (f : FamilyTestRing Fam) (i : ℕ),
        (familyTestProj (Fam.subfamily σ hσ) i).toRingHom (φ f) =
          (familyTestProj Fam (σ i)).toRingHom f) ∧
      ((familyTestToHorizontal (Fam.subfamily σ hσ)).toRingHom.comp φ =
        (familyTestToHorizontal Fam).toRingHom) := by
  let T := Fam.subfamily σ hσ
  let r := familyProduct_restrict Fam σ hσ
  have hr (f : FamilyTestRing Fam) :
      familyBoundaryMap T ((familyTestToHorizontal Fam).toRingHom f) =
        Ideal.Quotient.mk (vanishingIdeal T) (r f.val) := calc
    _ = familyQuotient_restrict Fam σ hσ
        (familyBoundaryMap Fam ((familyTestToHorizontal Fam).toRingHom f)) :=
      (familyQuotient_restrict_boundary Fam σ hσ _).symm
    _ = _ := by rw [(familyTestToHorizontal_spec Fam).1, familyQuotient_restrict_mk]
  let φ : FamilyTestRing Fam →+* FamilyTestRing T :=
    (r.comp (familyTestSubring Fam).subtype).codRestrict (familyTestSubring T)
      (fun f ↦ ⟨(familyTestToHorizontal Fam).toRingHom f, hr f⟩)
  refine ⟨φ, ⟨fun _ _ ↦ rfl, RingHom.ext fun f ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · exact (familyBoundaryMap_spec T).2.2.2
      (((familyTestToHorizontal_spec T).1 (φ f)).trans (hr f).symm)
  · exact RingHom.ext fun f ↦ familyRing_eval_ext T fun i ↦ hψ.1 f i

/-- The canonical restriction map `R →+* R_σ` to a subfamily `σ`. -/
def subfamilyRingHom (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite) :
    FamilyTestRing Fam →+* FamilyTestRing (Fam.subfamily σ hσ) :=
  (subfamilyRingHom_exists Fam σ hσ).exists.choose

/-- Characterization of `subfamilyRingHom`. -/
theorem subfamilyRingHom_spec (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite) :
    (∀ (f : FamilyTestRing Fam) (i : ℕ),
      (familyTestProj (Fam.subfamily σ hσ) i).toRingHom (subfamilyRingHom Fam σ hσ f) =
        (familyTestProj Fam (σ i)).toRingHom f) ∧
    ((familyTestToHorizontal (Fam.subfamily σ hσ)).toRingHom.comp (subfamilyRingHom Fam σ hσ) =
      (familyTestToHorizontal Fam).toRingHom) :=
  (subfamilyRingHom_exists Fam σ hσ).exists.choose_spec

/-- The canonical restriction map `R →+* R_N` discarding the first `N` indices. -/
@[expose] def tailRingHom (Fam : AdmissibleFamily M ρ) (N : ℕ) :
    FamilyTestRing Fam →+* FamilyTestRing (Fam.tail N) :=
  subfamilyRingHom Fam (fun i ↦ i + N)
    (Nat.cofinite_eq_atTop ▸ Filter.tendsto_add_atTop_nat N)

/-- Paper: Complete IV.1.3.1, Lemma IV.1.3.1.1, p. 384. A map of admissible families
`Fam₁ → Fam₂` (in the ring direction `R₁ → R₂`) inducing a prescribed continuous ring homomorphism
`boundaryMap : H((h)) →+* H((h))` modulo `I`. -/
structure FamilyHom (Fam₁ Fam₂ : AdmissibleFamily M ρ) where
  toRingHom : FamilyTestRing Fam₁ →+* FamilyTestRing Fam₂
  memberHom : ∀ i : ℕ, (Fam₁.member i).test ⟶ (Fam₂.member i).test
  boundaryMap : HorizontalField H →+* HorizontalField H
  continuous_boundaryMap : Continuous boundaryMap
  proj_comm : ∀ (i : ℕ) (f : FamilyTestRing Fam₁),
    (familyTestProj Fam₂ i).toRingHom (toRingHom f) =
      (memberHom i).toRingHom ((familyTestProj Fam₁ i).toRingHom f)
  boundary_comm :
    (familyTestToHorizontal Fam₂).toRingHom.comp toRingHom =
      boundaryMap.comp (familyTestToHorizontal Fam₁).toRingHom

/-- The identity map of an admissible family. -/
@[expose] def FamilyHom.id (Fam : AdmissibleFamily M ρ) : FamilyHom Fam Fam where
  toRingHom := RingHom.id _
  memberHom i := 𝟙 (Fam.member i).test
  boundaryMap := RingHom.id _
  continuous_boundaryMap := continuous_id
  proj_comm _ _ := rfl
  boundary_comm := rfl

end BoundedProductAndFamilyRing

end FamilyRingConstruction

end Masullo.PartIV.Chapter1
