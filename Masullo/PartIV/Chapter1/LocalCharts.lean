module

public import Masullo.PartIV.Chapter1.LocalChartIntegral
import Masullo.PartIV.Chapter1.LocalCharts_Imports

/-! Complete IV.1.4 (2026-12-13), the prescribed rank-one sections for gluing (pp. 387–388). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}


/-- Paper: Complete IV.1.4.2, p. 387. A complete rank-one valued field test.
Its carrier is a field and its plus ring is the full ring of power-bounded
elements. This subring is a valuation ring, with rank one forced by the Tate
pseudouniformizer and Hausdorff completeness. -/
@[expose] def RankOneFieldTest (U : TestOverX M) : Prop :=
  IsField U.test.carrier ∧
    U.test.plus = Huber.powerBoundedSubring U.test.carrier ∧
    ∀ x : U.test.carrier, x ∈ U.test.plus ∨ Ring.inverse x ∈ U.test.plus

/-- Paper: Complete IV.1.4.2, p. 387. The field test of a point on an
arbitrary affinoid over X carries the original tower point by restriction. -/
@[expose] def TestOverX.atRankOne (U : TestOverX M) {ϖ : U.test.carrier} {ρ : ℝ}
    (x : RankOneSpectrum U.test ϖ ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) : TestOverX M :=
  ⟨x.residueFieldTest hρ hρ', U.pt.map (x.residueFieldTestHom hρ hρ')⟩

/-- The canonical map to the completed residue field test. -/
@[expose] def TestOverX.toRankOne (U : TestOverX M) {ϖ : U.test.carrier} {ρ : ℝ}
    (x : RankOneSpectrum U.test ϖ ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    U ⟶ U.atRankOne x hρ hρ' := ⟨x.residueFieldTestHom hρ hρ', rfl⟩

theorem TestOverX.atRankOne_isFieldTest (U : TestOverX M) {ϖ : U.test.carrier} {ρ : ℝ}
    (x : RankOneSpectrum U.test ϖ ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    RankOneFieldTest (U.atRankOne x hρ hρ') := by
  refine ⟨Field.toIsField x.CompletedResidueField, ?_, ?_⟩
  · have := x.isUltrametricDist_completedResidueField
    apply SetLike.ext
    intro a
    exact (Huber.mem_powerBoundedSubring.trans
      (Huber.isPowerBounded_iff_norm_le_one (K := x.CompletedResidueField) (x := a))).symm
  · change ∀ a : x.CompletedResidueField, ‖a‖ ≤ 1 ∨ ‖Ring.inverse a‖ ≤ 1
    intro a
    rcases le_or_gt ‖a‖ 1 with ha | ha
    · exact Or.inl ha
    · rw [Ring.inverse_eq_inv, norm_inv]
      exact Or.inr (inv_lt_one_of_one_lt₀ ha).le

section

open Filter Topology
open scoped Pointwise

private theorem chartSpectrum_nonempty {B : Type u} [CommRing B] (S : UniformTateTest B)
    [Nontrivial S.carrier] {ϖ : S.carrier} (hϖ : Huber.IsPseudoUniformizer ϖ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) : Nonempty (RankOneSpectrum S ϖ ρ) := by
  by_contra! h
  have hz := (normalizedSpectralNorm_spec S ϖ hϖ.isUnit hϖ.isTopologicallyNilpotent
    ρ hρ hρ').2.2.2.2.2.2.1 1
  exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))

variable {U : TestOverX M} {ϖ : U.test.carrier} {ρ : ℝ}

private theorem chartFieldPoint (hU : RankOneFieldTest U) :
    ∃ t : U.test.carrier, Huber.IsPseudoUniformizer t ∧ Nonempty (RankOneSpectrum U.test t (1 / 2)) := by
  let := hU.1.toField
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := U.test.carrier)
  exact ⟨t, ht, chartSpectrum_nonempty U.test ht (by norm_num) (by norm_num)⟩

/-- The valuation ring condition forces the open unit ball into the plus ring. -/
private theorem fieldTest_strict (hU : RankOneFieldTest U) (x : RankOneSpectrum U.test ϖ ρ)
    {a : U.test.carrier} (ha : x.seminorm a < 1) : a ∈ U.test.plus := by
  let := hU.1.toField
  by_cases h : a = 0
  · exact h.symm ▸ U.test.plus.zero_mem
  refine (hU.2.2 a).resolve_right fun hi ↦ ?_
  rw [Ring.inverse_eq_inv] at hi
  have ht := (mul_le_of_le_one_right (apply_nonneg x.seminorm a)
    (x.le_one_on_plus _ hi)).trans_lt ha
  rw [← map_mul, mul_inv_cancel₀ h, map_one] at ht
  exact lt_irrefl _ ht

/-- Multiplication by one pseudouniformizer puts all powers of a into the open unit ball. -/
private theorem fieldTest_unitBall (hU : RankOneFieldTest U) (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ' : ρ < 1) (x : RankOneSpectrum U.test ϖ ρ)
    {a : U.test.carrier} (ha : x.seminorm a ≤ 1) : a ∈ U.test.plus := by
  obtain ⟨b, hb⟩ := hϖ.isUnit.exists_left_inv
  have hbd := (Huber.IsUniform.isBounded_powerBoundedSubring
    (A := U.test.carrier)).subset U.test.le_powerBounded
  rw [hU.2.1, Huber.mem_powerBoundedSubring, Huber.isPowerBounded_iff]
  refine ((Huber.isBounded_singleton b).mul hbd).subset ?_
  rintro _ ⟨n, rfl⟩
  have hm : ϖ * a ^ n ∈ U.test.plus := fieldTest_strict hU x (by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (apply_nonneg _ _) (pow_le_one₀
      (apply_nonneg x.seminorm a) ha)).trans_lt (x.normalized.trans_lt hρ'))
  exact ⟨b, rfl, _, hm, by simp only [← mul_assoc, hb, one_mul]⟩

private theorem fieldTest_basis (hU : RankOneFieldTest U) (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (x : RankOneSpectrum U.test ϖ ρ) :
    (𝓝 (0 : U.test.carrier)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | x.seminorm a < ε} := by
  have hbd := (Huber.IsUniform.isBounded_powerBoundedSubring
    (A := U.test.carrier)).subset U.test.le_powerBounded
  refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hbd.exists_pow_mul_subset hϖ.isTopologicallyNilpotent hS
    obtain ⟨b, hb⟩ := (hϖ.isUnit.pow n).exists_right_inv
    refine ⟨ρ ^ n, pow_pos hρ _, fun a ha ↦ hn ?_⟩
    have hmul : x.seminorm b * ρ ^ n = 1 := by
      have ht := congrArg x.seminorm hb
      rwa [map_mul, map_pow, x.normalized, mul_comm, map_one] at ht
    have hba : b * a ∈ U.test.plus := fieldTest_strict hU x (by
      rw [map_mul, ← hmul]
      exact mul_lt_mul_of_pos_left ha (lt_of_le_of_ne (apply_nonneg _ _) fun hz ↦ by
        rw [← hz, zero_mul] at hmul
        exact zero_ne_one hmul))
    exact ⟨ϖ ^ n, rfl, _, hba, by simp only [← mul_assoc, hb, one_mul]⟩
  · rintro ⟨ε, hε, hS⟩
    exact Filter.mem_of_superset ((isOpen_lt x.continuous_seminorm continuous_const).mem_nhds
      (show x.seminorm 0 < ε by rwa [map_zero])) hS

/-- Fractions lift to the field, so the residue map has dense image. Completeness closes it. -/
private theorem fieldTest_residueEquiv (hU : RankOneFieldTest U)
    (hϖ : Huber.IsPseudoUniformizer ϖ) (hρ : 0 < ρ) (x : RankOneSpectrum U.test ϖ ρ) :
    IsInducing x.residueMap ∧ Function.Bijective x.residueMap := by
  let := hU.1.toField
  have hi : IsInducing x.residueMap := by
    apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
    apply (fieldTest_basis hU hϖ hρ x).eq_of_same_basis
    simpa only [Set.preimage_ofPred_eq, Metric.ball, dist_zero_right, x.norm_residueMap] using
      ((Metric.nhds_basis_ball (x := (0 : x.CompletedResidueField))).comap x.residueMap)
  have hd : DenseRange x.residueMap := by
    let _ : IsDomain (U.test.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
    refine x.denseRange_residueFracMap.mono ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (U.test.carrier ⧸ x.kerIdeal) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a / b, by rw [map_div₀, map_div₀, x.residueFracMap_mk, x.residueFracMap_mk]⟩
  have he : IsUniformEmbedding x.residueMap :=
    ⟨AddMonoidHom.isUniformInducing_of_isInducing hi, RingHom.injective _⟩
  refine ⟨hi, he.injective, ?_⟩
  rw [← Set.range_eq_univ, ← hd.closure_range, he.isClosedEmbedding.isClosed_range.closure_eq]

private theorem fieldTest_horizontal (hU : RankOneFieldTest U) (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (x : RankOneSpectrum U.test ϖ ρ) (hh : IsHorizontal x) :
    Nonempty (horizontalTestObj M ⟶ U) := by
  obtain ⟨hi, hb⟩ := fieldTest_residueEquiv hU hϖ hρ x
  let e := RingEquiv.ofBijective x.residueMap hb
  have he (a : x.CompletedResidueField) : x.residueMap (e.symm a) = a := e.apply_symm_apply a
  have hc : Continuous e.symm.toRingHom := hi.continuous_iff.mpr
    (continuous_id.congr (fun a ↦ (he a).symm))
  let ψ : x.residueFieldTest hρ hρ' ⟶ U.test :=
    { toRingHom := e.symm.toRingHom
      continuous_toRingHom := hc
      map_mem_plus := fun a ha ↦ fieldTest_unitBall hU hϖ hρ' x
        ((x.norm_residueMap (e.symm a)).symm.trans_le ((congrArg norm (he a)).trans_le ha))
      commutes := RingHom.ext fun b ↦ e.symm_apply_apply (U.test.algebraMapB b) }
  have hp : (U.pt.map (x.residueFieldTestHom hρ hρ')).map ψ = U.pt := by
    apply PuncturedTowerPoint.ext
    funext n
    rw [PuncturedTowerPoint.map_coord, PuncturedTowerPoint.map_coord,
      x.residueFieldTestHom_toRingHom]
    exact e.symm_apply_apply (U.pt.coord n)
  obtain ⟨_, φ, hφ, _⟩ := horizontal_factors_through_horizontalTest M U hϖ hρ hρ' x hh
  exact ⟨⟨φ ≫ ψ, (PuncturedTowerPoint.map_comp _ _ _).trans
    ((congrArg (PuncturedTowerPoint.map ψ) hφ).trans hp)⟩⟩

private def chartBallIdeal (x : RankOneSpectrum U.test ϖ ρ) (ε : ℝ) (hε : 0 < ε) :
    Ideal (𝓞 H) where
  carrier := {a | x.seminorm (U.test.algebraMapB a) < ε}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using hε
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (x.isNonarchimedean _ _).trans_lt (max_lt ha hb)
  smul_mem' a b hb := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg x.seminorm _)
      (x.le_one_on_plus _ (U.test.map_mem_plus a))).trans_lt hb

private theorem chartBallIdeal_prime (x : RankOneSpectrum U.test ϖ ρ) :
    (chartBallIdeal x 1 zero_lt_one).IsPrime := by
  have he (a) : a ∈ chartBallIdeal x 1 zero_lt_one ↔ x.seminorm (U.test.algebraMapB a) < 1 :=
    Iff.rfl
  refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 := (he 1).mp (h ▸ Submodule.mem_top)
    rw [map_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [he, he]
    rw [he, map_mul, map_mul] at hab
    by_contra! h
    exact hab.not_ge (one_le_mul_of_one_le_of_one_le h.1 h.2)

/-- The strict unit ball cuts out a finite place. Its powers give continuity for the
adic topology on the base, so the structural map extends to the completed local integers. -/
private theorem fieldTest_local (hU : RankOneFieldTest U) (hϖ : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (x : RankOneSpectrum U.test ϖ ρ) (hh : ¬ IsHorizontal x) :
    ∃ (v : ChartPlace H) (W : IntegralLocalTest M v.w), W.toTestOverX = U := by
  let I := chartBallIdeal x 1 zero_lt_one
  have hI : I ≠ ⊥ := by
    intro he
    apply hh
    intro b hb
    refine (x.le_one_on_plus _ (U.test.map_mem_plus b)).eq_of_not_lt fun h ↦ ?_
    exact hb (Ideal.mem_bot.mp (he ▸ (show b ∈ I from h)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨I, chartBallIdeal_prime x, hI⟩
  obtain ⟨v, hv, _⟩ := chartPlace_exists w
  let i := algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)
  let : UniformSpace (𝓞 H) := UniformSpace.comap i inferInstance
  have hi : IsUniformInducing i := ⟨rfl⟩
  have : IsUniformAddGroup (𝓞 H) := IsUniformInducing.isUniformAddGroup i hi
  have hc : UniformContinuous U.test.algebraMapB := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, (fieldTest_basis hU hϖ hρ x).tendsto_right_iff]
    intro ε hε
    let J := chartBallIdeal x ε hε
    have hrad : I ≤ J.radical := fun a ha ↦ by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
        (show x.seminorm (U.test.algebraMapB a) < 1 from ha)
      refine Ideal.mem_radical_iff.mpr ⟨n, ?_⟩
      exact (show x.seminorm (U.test.algebraMapB (a ^ n)) < ε by rw [map_pow, map_pow]; exact hn)
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian I)
    have hm := (v.w.isOpen_maximalIdeal_pow_adicCompletionIntegers (K := H) n).mem_nhds
      (zero_mem (IsLocalRing.maximalIdeal (v.w.adicCompletionIntegers H) ^ n))
    have ht := hi.isInducing.continuous.tendsto (0 : 𝓞 H)
    rw [map_zero] at ht
    filter_upwards [ht hm] with a ha
    apply hn
    rw [← show v.w.asIdeal = I from congrArg HeightOneSpectrum.asIdeal hv,
      ← v.w.under_maximalIdeal_pow_adicCompletionIntegers (K := H)]
    exact ha
  have hd : DenseRange i := v.w.denseRange_algebraMap_adicCompletionIntegers (K := H)
  have hE := IsDenseInducing.continuous_extendRingHom hi hd hc
  refine ⟨v, ⟨U, IsDenseInducing.extendRingHom hi hd hc, hE, ?_,
    RingHom.ext (IsDenseInducing.extendRingHom_eq hi hd hc)⟩, rfl⟩
  intro a
  refine hd.induction_on a ?_ fun b ↦ ?_
  · exact (U.test.plus.toAddSubgroup.isClosed_of_isOpen U.test.isOpen_plus).preimage hE
  · rw [IsDenseInducing.extendRingHom_eq hi hd hc]
    exact U.test.map_mem_plus b

end

/-- Paper: Complete IV.1.4.2, p. 387. The horizontal and local prescriptions
cover all such fields. The second case includes characteristic p. -/
theorem RankOneFieldTest.cases {U : TestOverX M} (hU : RankOneFieldTest U) :
    Nonempty (horizontalTestObj M ⟶ U) ∨
      ∃ (v : ChartPlace H) (W : IntegralLocalTest M v.w), W.toTestOverX = U := by
  obtain ⟨ϖ, hϖ, ⟨x⟩⟩ := chartFieldPoint hU
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  by_cases hh : IsHorizontal x
  · exact Or.inl (fieldTest_horizontal hU hϖ hρ hρ' x hh)
  · exact Or.inr (fieldTest_local hU hϖ hρ x hh)

namespace HorizontalComparison.Normalization

variable {C : HorizontalComparison M} (P : C.Normalization)

/-- Paper: Complete IV.1.4.2, p. 387. Sections of the isomorphism scheme
on field tests, expressed as isomorphisms of the actual two finite algebras. -/
@[expose] def FieldFamily :=
  ∀ U : TestOverX M, RankOneFieldTest U →
    letI := U.test.algebraMapB.toAlgebra
    (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj

/-- Paper: Complete IV.1.4.2, p. 387. The prescribed section is the pullback
of the fixed horizontal identification or the extended V-identification, according
to the field. No global analytic section or clopen graph is assumed. -/
structure IsPrescribed (f : P.FieldFamily) : Prop where
  horizontal : ∀ {U : TestOverX M} (hU : RankOneFieldTest U)
      (φ : horizontalTestObj M ⟶ U) (s : P.P.V.unop.obj),
    letI := U.test.algebraMapB.toAlgebra
    f U hU (1 ⊗ₜ[𝓞 H] s) =
      C.Y.cover.pullbackMap φ (C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s))
  local_eq : ∀ (v : ChartPlace H) (W : IntegralLocalTest M v.w)
      (hW : RankOneFieldTest W.toTestOverX) (s : P.P.V.unop.obj),
    letI := W.toTestOverX.test.algebraMapB.toAlgebra
    letI := W.toV.toAlgebra
    f W.toTestOverX hW (1 ⊗ₜ[𝓞 H] s) =
      C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H] P.atPlace v s)

section

private theorem map_chart_tmul {R A S E : Type u} [CommRing R] [CommRing A] [CommRing S]
    [CommRing E] [Algebra R A] [Algebra R S] [Algebra A E]
    {G : Type u} [FunLike G (A ⊗[R] S) E] [AlgHomClass G A (A ⊗[R] S) E]
    (f : G) (b : A) (s : S) :
    f (b ⊗ₜ[R] s) = algebraMap A E b * f (1 ⊗ₜ[R] s) := by
  rw [← AlgHomClass.commutes f b, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.algebraMap_self_apply, mul_one, one_mul]

end

section

private def chartCoefficientChange {B K A E D : Type u} [CommRing B] [CommRing K]
    [CommRing A] [CommRing E] [CommRing D] [Algebra B E] [Algebra K D] [Algebra B K]
    (g : K →+* A) [Algebra B A] (hg : g.comp (algebraMap B K) = algebraMap B A)
    (e : K ⊗[B] E ≃ₐ[K] D) :
    letI := g.toAlgebra
    (A ⊗[B] E) ≃ₐ[A] (A ⊗[K] D) := by
  let := g.toAlgebra
  have : IsScalarTower B K A := IsScalarTower.of_algebraMap_eq
    fun b ↦ (RingHom.congr_fun hg b).symm
  exact (Algebra.TensorProduct.cancelBaseChange B K A A E).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e)

private theorem chartCoefficientChange_tmul {B K A E D : Type u} [CommRing B] [CommRing K]
    [CommRing A] [CommRing E] [CommRing D] [Algebra B E] [Algebra K D] [Algebra B K]
    (g : K →+* A) [Algebra B A] (hg : g.comp (algebraMap B K) = algebraMap B A)
    (e : K ⊗[B] E ≃ₐ[K] D) (b : A) (s : E) :
    letI := g.toAlgebra
    chartCoefficientChange g hg e (b ⊗ₜ[B] s) = b ⊗ₜ[K] e (1 ⊗ₜ[B] s) := by
  let := g.toAlgebra
  have : IsScalarTower B K A := IsScalarTower.of_algebraMap_eq
    fun b ↦ (RingHom.congr_fun hg b).symm
  simp only [chartCoefficientChange, AlgEquiv.trans_apply,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom]
  rfl

private theorem chartEquiv_ext {R A S E : Type u} [CommRing R] [CommRing A] [CommRing S]
    [CommRing E] [Algebra R A] [Algebra R S] [Algebra A E]
    {f g : (A ⊗[R] S) ≃ₐ[A] E} (h : ∀ s, f (1 ⊗ₜ[R] s) = g (1 ⊗ₜ[R] s)) : f = g := by
  refine AlgEquiv.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a s => rw [map_chart_tmul f, map_chart_tmul g, h]

private def localAlong (v : ChartPlace H) (W : IntegralLocalTest M v.w) :
    letI := W.test.algebraMapB.toAlgebra
    (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
      (C.Y.cover.alg W.toTestOverX).obj :=
  let := W.test.algebraMapB.toAlgebra
  (chartCoefficientChange W.toV W.commutes (P.baseChange v).exists.choose).trans (C.integralIso v W)

private theorem localAlong_one_tmul (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    (s : P.P.V.unop.obj) :
    letI := W.test.algebraMapB.toAlgebra
    letI := W.toV.toAlgebra
    P.localAlong v W (1 ⊗ₜ[𝓞 H] s) =
      C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H] P.atPlace v s) := by
  let := W.test.algebraMapB.toAlgebra
  have h := chartCoefficientChange_tmul W.toV W.commutes (P.baseChange v).exists.choose 1 s
  rw [(P.baseChange v).exists.choose_spec] at h
  exact congrArg (C.integralIso v W) h

private def horizontalAtSource :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    ((horizontalTestObj M).test.carrier ⊗[𝓞 H] P.P.V.unop.obj)
      ≃ₐ[(horizontalTestObj M).test.carrier]
        (C.Y.cover.alg (horizontalTestObj M)).obj :=
  letI : Algebra (𝓞 H) (HorizontalField H) := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let e := chartCoefficientChange (B := 𝓞 H) (algebraMap H (HorizontalField H)) rfl P.generic
  let i := AlgEquiv.ofAlgHom C.e.hom.toAlgHom C.e.inv.toAlgHom
    (congrArg (fun f ↦ f.toAlgHom) C.e.hom_inv_id)
    (congrArg (fun f ↦ f.toAlgHom) C.e.inv_hom_id)
  let j := e.trans i
  j

private theorem horizontalAtSource_one_tmul (s : P.P.V.unop.obj) :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    P.horizontalAtSource (1 ⊗ₜ[𝓞 H] s) =
      C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTestObj M).test.algebraMapB.toAlgebra
  have h := chartCoefficientChange_tmul (B := 𝓞 H) (algebraMap H (HorizontalField H))
    rfl P.generic 1 s
  rw [P.generic_spec] at h
  exact congrArg C.e.hom.toAlgHom h

private def horizontalAlong {U : TestOverX M} (φ : horizontalTestObj M ⟶ U) :
    letI := U.test.algebraMapB.toAlgebra
    (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj :=
  let := U.test.algebraMapB.toAlgebra
  let := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let e := chartCoefficientChange φ.hom.toRingHom φ.hom.commutes P.horizontalAtSource
  e.trans (AlgEquiv.ofBijective _ (C.Y.cover.isBaseChange φ))

private theorem horizontalAlong_one_tmul {U : TestOverX M} (φ : horizontalTestObj M ⟶ U)
    (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    P.horizontalAlong φ (1 ⊗ₜ[𝓞 H] s) =
      C.Y.cover.pullbackMap φ (C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)) := by
  let := U.test.algebraMapB.toAlgebra
  let := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  have h := chartCoefficientChange_tmul φ.hom.toRingHom φ.hom.commutes P.horizontalAtSource 1 s
  rw [P.horizontalAtSource_one_tmul] at h
  refine (congrArg (baseChangeHom M φ (C.Y.cover.pullbackMap φ)
    (C.Y.cover.pullbackMap_algebraMap φ)) h).trans ?_
  let y : (C.Y.cover.alg (horizontalTestObj M)).obj :=
    C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)
  exact (show algebraMap U.test.carrier (C.Y.cover.alg U).obj 1 * C.Y.cover.pullbackMap φ y =
    C.Y.cover.pullbackMap φ y by rw [map_one, one_mul])

private theorem chartHorizontal {U : TestOverX M} (φ : horizontalTestObj M ⟶ U)
    {ϖ : U.test.carrier} {ρ : ℝ} (x : RankOneSpectrum U.test ϖ ρ) : IsHorizontal x := by
  intro b hb
  let a := algebraMap (𝓞 H) H b
  have ha : a ≠ 0 := (IsFractionRing.injective (𝓞 H) H).ne hb
  let k : H →+* (horizontalTestObj M).test.carrier := algebraMap H (HorizontalField H)
  have hm : k a⁻¹ ∈ (horizontalTestObj M).test.plus := ⟨PowerSeries.C a⁻¹, trivial, rfl⟩
  have he : φ.hom.toRingHom (k a) = U.test.algebraMapB b := RingHom.congr_fun φ.hom.commutes b
  refine (x.le_one_on_plus _ (U.test.map_mem_plus b)).antisymm ?_
  rw [← he]
  have h := mul_le_of_le_one_right (apply_nonneg x.seminorm (φ.hom.toRingHom (k a)))
    (x.le_one_on_plus _ (φ.hom.map_mem_plus _ hm))
  rwa [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one, map_one] at h

private theorem chartLocal {w : HeightOneSpectrum (𝓞 H)} (W : IntegralLocalTest M w)
    {ϖ : W.test.carrier} {ρ : ℝ} (x : RankOneSpectrum W.test ϖ ρ) :
    w.asIdeal = chartBallIdeal (U := W.toTestOverX) x 1 zero_lt_one := by
  refine w.isMaximal.eq_of_le (chartBallIdeal_prime (U := W.toTestOverX) x).ne_top ?_
  intro b hb
  rw [← w.under_maximalIdeal_adicCompletionIntegers (K := H)] at hb
  let i := algebraMap (𝓞 H) (w.adicCompletionIntegers H)
  have hb' : i b ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) := hb
  have ht : IsTopologicallyNilpotent (i b) := by
    intro S hS
    obtain ⟨n, hn⟩ := w.exists_maximalIdeal_pow_subset_of_mem_nhds (K := H) hS
    exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop n).mono fun k hk ↦
      hn (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hb' k)))
  have hnil : IsTopologicallyNilpotent (W.test.algebraMapB b) :=
    (show W.toV (i b) = W.test.algebraMapB b from RingHom.congr_fun W.commutes b) ▸
      ht.map W.continuous_toV
  have h : Filter.Tendsto (fun n : ℕ ↦ x.seminorm (W.test.algebraMapB b) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, map_zero, map_pow] using
      (x.continuous_seminorm.tendsto 0).comp hnil
  obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
  exact lt_of_not_ge fun he ↦ (not_lt_of_ge (one_le_pow₀ he)) hn

private theorem chartHorizontal_unique {U : TestOverX M} (hU : RankOneFieldTest U)
    (φ ψ : horizontalTestObj M ⟶ U) : φ = ψ := by
  let := hU.1.toField
  obtain ⟨ϖ, hϖ, ⟨x⟩⟩ := chartFieldPoint hU
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  let f := x.residueFieldTestHom hρ hρ'
  have hm (θ : horizontalTestObj M ⟶ U) :
      (horizontalPoint M).map (θ.hom ≫ f) = U.pt.map f :=
    (PuncturedTowerPoint.map_comp _ _ _).trans (congrArg (PuncturedTowerPoint.map f) θ.map_pt)
  have he := (horizontal_factors_through_horizontalTest M U hϖ hρ hρ' x
    (chartHorizontal φ x)).2.unique (hm φ) (hm ψ)
  have hi : Function.Injective f.toRingHom := by
    rw [show f = x.residueFieldTestHom hρ hρ' from rfl, x.residueFieldTestHom_toRingHom]
    exact x.residueMap.injective
  exact TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦
    hi (congrArg (fun θ ↦ θ.toRingHom a) he)))

private theorem chart_disjoint {w : HeightOneSpectrum (𝓞 H)} (W : IntegralLocalTest M w)
    (hW : RankOneFieldTest W.toTestOverX) (φ : horizontalTestObj M ⟶ W.toTestOverX) : False := by
  obtain ⟨ϖ, _, ⟨x⟩⟩ := chartFieldPoint hW
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  rw [chartLocal W x] at ha
  exact (chartHorizontal φ x a ha0).not_lt ha

private theorem chart_residueChar (v : ChartPlace H) : residueChar v.w = v.p := by
  have hp : (v.p : 𝓞 H ⧸ v.w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr v.above
  exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime v.w) v.prime).mp
    ((CharP.cast_eq_zero_iff _ (residueChar v.w) v.p).mp hp)

/-- The choice of uniformizer affects neither of the two unique extensions. -/
private theorem localAlong_uniformizer {w : HeightOneSpectrum (𝓞 H)} {p : ℕ}
    (hp : p.Prime) (hw : (p : 𝓞 H) ∈ w.asIdeal)
    (a b : w.adicCompletionIntegers H)
    (ha : Valued.v (a : w.adicCompletion H) = WithZero.exp (-1 : ℤ))
    (hb : Valued.v (b : w.adicCompletion H) = WithZero.exp (-1 : ℤ))
    (W : IntegralLocalTest M w) :
    P.localAlong ⟨w, p, hp, hw, a, ha⟩ W = P.localAlong ⟨w, p, hp, hw, b, hb⟩ W := by
  let v : ChartPlace H := ⟨w, p, hp, hw, a, ha⟩
  let z : ChartPlace H := ⟨w, p, hp, hw, b, hb⟩
  have hm : C.mixedIso v = C.mixedIso z :=
    (C.existsUnique_mixedIso v).unique (C.mixedIso_spec v)
      ⟨(C.mixedIso_spec z).natural, (C.mixedIso_spec z).agreement⟩
  have hi : C.ExtendsMixed v (C.integralIso z) := by
    refine ⟨(C.integralIso_spec z).natural, fun Z r ↦ ?_⟩
    rw [hm]
    exact (C.integralIso_spec z).agreement Z r
  have he := (C.existsUnique_integralIso v).unique (C.integralIso_spec v) hi
  let := W.test.algebraMapB.toAlgebra
  refine chartEquiv_ext fun s ↦ ?_
  exact (P.localAlong_one_tmul v W s).trans
    ((DFunLike.congr_fun (congrFun he W) _).trans (P.localAlong_one_tmul z W s).symm)

/-- Dense image of B in V determines the extension of the structural map. -/
private theorem chartLocal_unique {w : HeightOneSpectrum (𝓞 H)} (W Z : IntegralLocalTest M w)
    (h : W.toTestOverX = Z.toTestOverX) : W = Z := by
  rcases W with ⟨U, f, hf, _, hfc⟩
  rcases Z with ⟨V, k, hk, _, hkc⟩
  dsimp only at h
  subst V
  have he : f = k := RingHom.ext fun a ↦ congrFun
    ((w.denseRange_algebraMap_adicCompletionIntegers (K := H)).equalizer hf hk
      (funext fun b ↦ RingHom.congr_fun (hfc.trans hkc.symm) b)) a
  subst k
  rfl

private theorem chartLocal_place {w z : HeightOneSpectrum (𝓞 H)}
    (W : IntegralLocalTest M w) (Z : IntegralLocalTest M z)
    (hW : RankOneFieldTest W.toTestOverX) (h : W.toTestOverX = Z.toTestOverX) : w = z := by
  rcases W with ⟨U, f, hf, hfp, hfc⟩
  rcases Z with ⟨V, k, hk, hkp, hkc⟩
  dsimp only at h hW
  subst V
  obtain ⟨ϖ, _, ⟨x⟩⟩ := chartFieldPoint hW
  exact HeightOneSpectrum.ext ((chartLocal (w := w) ⟨U, f, hf, hfp, hfc⟩ x).trans
    (chartLocal (w := z) ⟨U, k, hk, hkp, hkc⟩ x).symm)

private theorem localAlong_unique (v z : ChartPlace H) (W : IntegralLocalTest M v.w)
    (Z : IntegralLocalTest M z.w) (hW : RankOneFieldTest W.toTestOverX)
    (h : W.toTestOverX = Z.toTestOverX) : HEq (P.localAlong v W) (P.localAlong z Z) := by
  have hw := chartLocal_place W Z hW h
  have hp := (chart_residueChar v).symm.trans
    ((congrArg residueChar hw).trans (chart_residueChar z))
  rcases v with ⟨w, p, hpr, hav, a, ha⟩
  rcases z with ⟨w', p', hpr', hav', b, hb⟩
  dsimp only at hw hp W Z
  subst w' p'
  obtain rfl := chartLocal_unique W Z h
  exact heq_of_eq (P.localAlong_uniformizer hpr hav a b ha hb W)

/-- Make a pointwise choice only after checking that every presentation gives the same map.
The local equality compares maps over tests identified by the supplied equality. -/
private theorem chartChoice (U : TestOverX M) (hU : RankOneFieldTest U) :
    letI := U.test.algebraMapB.toAlgebra
    ∃ e : (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj,
      (∀ φ : horizontalTestObj M ⟶ U, e = P.horizontalAlong φ) ∧
      ∀ (v : ChartPlace H) (W : IntegralLocalTest M v.w), U = W.toTestOverX →
        HEq e (P.localAlong v W) := by
  rcases hU.cases with hφ | ⟨v, W, rfl⟩
  · obtain ⟨φ⟩ := hφ
    refine ⟨P.horizontalAlong φ, fun ψ ↦ congrArg P.horizontalAlong (chartHorizontal_unique hU φ ψ),
      fun v W h ↦ ?_⟩
    subst U
    exact (chart_disjoint W hU φ).elim
  · exact ⟨P.localAlong v W, fun φ ↦ (chart_disjoint W hU φ).elim,
      fun z Z h ↦ P.localAlong_unique v z W Z hU h⟩

end

/-- Paper: Complete IV.1.4.2, p. 387. The local and horizontal
identifications specify a unique section on each rank-one field. -/
theorem existsUnique_prescribed : ∃! f, P.IsPrescribed f := by
  let f : P.FieldFamily := fun U hU ↦ (P.chartChoice U hU).choose
  have hf : P.IsPrescribed f := by
    constructor
    · intro U hU φ s
      exact (DFunLike.congr_fun ((P.chartChoice U hU).choose_spec.1 φ) _).trans
        (P.horizontalAlong_one_tmul φ s)
    · intro v W hW s
      have he := (P.chartChoice W.toTestOverX hW).choose_spec.2 v W rfl
      exact (DFunLike.congr_fun (eq_of_heq he) _).trans (P.localAlong_one_tmul v W s)
  refine ⟨f, hf, fun k hk ↦ ?_⟩
  funext U hU
  let := U.test.algebraMapB.toAlgebra
  refine chartEquiv_ext fun s ↦ ?_
  rcases hU.cases with hφ | ⟨v, W, rfl⟩
  · obtain ⟨φ⟩ := hφ
    exact (hk.horizontal hU φ s).trans (hf.horizontal hU φ s).symm
  · exact (hk.local_eq v W hU s).trans (hf.local_eq v W hU s).symm

/-- Paper: Complete IV.1.4.2, p. 387. The prescribed section for §IV.1.5. -/
@[expose] def prescribed : P.FieldFamily := P.existsUnique_prescribed.exists.choose

theorem prescribed_spec : P.IsPrescribed P.prescribed :=
  P.existsUnique_prescribed.exists.choose_spec

/-- Paper: Complete IV.1.4.2–IV.1.5.1, p. 387. The prescribed sections
commute with extensions of valued fields, on all pure tensors. -/
theorem prescribed_natural {U Z : TestOverX M} (hU : RankOneFieldTest U)
    (hZ : RankOneFieldTest Z) (φ : U ⟶ Z) (b : U.test.carrier) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := Z.test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap φ (P.prescribed U hU (b ⊗ₜ[𝓞 H] s)) =
      P.prescribed Z hZ (φ.hom.toRingHom b ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := Z.test.algebraMapB.toAlgebra
  have hgen : C.Y.cover.pullbackMap φ (P.prescribed U hU (1 ⊗ₜ[𝓞 H] s)) =
      P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] s) := by
    rcases hU.cases with hθ | ⟨v, W, rfl⟩
    · obtain ⟨θ⟩ := hθ
      rw [P.prescribed_spec.horizontal hU θ, P.prescribed_spec.horizontal hZ (θ ≫ φ),
        C.Y.cover.pullbackMap_comp]
      rfl
    · let V : IntegralLocalTest M v.w :=
        { toTestOverX := Z
          toV := φ.hom.toRingHom.comp W.toV
          continuous_toV := φ.hom.continuous_toRingHom.comp W.continuous_toV
          map_plus := fun x ↦ φ.hom.map_mem_plus _ (W.map_plus x)
          commutes := by rw [RingHom.comp_assoc, W.commutes, φ.hom.commutes] }
      let ψ : IntegralLocalTest.Hom W V := ⟨φ, rfl⟩
      rw [P.prescribed_spec.local_eq v W hU s, P.prescribed_spec.local_eq v V hZ s]
      simpa only [map_one] using (C.integralIso_spec v).natural ψ 1 (P.atPlace v s)
  have hb := RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap φ) b
  let eU : (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier]
      (C.Y.cover.alg U).obj := P.prescribed U hU
  let eZ : (Z.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[Z.test.carrier]
      (C.Y.cover.alg Z).obj := P.prescribed Z hZ
  show C.Y.cover.pullbackMap φ (eU (b ⊗ₜ[𝓞 H] s)) = eZ (φ.hom.toRingHom b ⊗ₜ[𝓞 H] s)
  rw [map_chart_tmul eU, map_chart_tmul eZ, map_mul]
  exact congrArg₂ (· * ·) hb hgen

/-- Paper: Complete IV.1.4.2, p. 387. Equivariance of the prescriptions
for the discrete scalar action. -/
theorem prescribed_equivariant (U : TestOverX M) (hU : RankOneFieldTest U)
    (a : Fˣ) (b : U.test.carrier) (s : P.P.V.unop.obj) :
    let Z := (scalarEndo M a).obj U
    letI := U.test.algebraMapB.toAlgebra
    letI := Z.test.algebraMapB.toAlgebra
    C.Y.act a U (P.prescribed Z hU ((b : Z.test.carrier) ⊗ₜ[𝓞 H] s)) =
      P.prescribed U hU (b ⊗ₜ[𝓞 H] ((P.P.ρ a).asHom.unop).hom.hom s) := by
  let Z := (scalarEndo M a).obj U
  let := U.test.algebraMapB.toAlgebra
  let := Z.test.algebraMapB.toAlgebra
  let r := ((P.P.ρ a).asHom.unop).hom.hom s
  have hgen : C.Y.act a U (P.prescribed Z hU (1 ⊗ₜ[𝓞 H] s)) =
      P.prescribed U hU (1 ⊗ₜ[𝓞 H] r) := by
    rcases hU.cases with hθ | ⟨v, W, rfl⟩
    · obtain ⟨θ⟩ := hθ
      let τ : horizontalTestObj M ⟶ Z := horizontalActionTestHom M a ≫ scalarEndoMap M a θ
      let x := C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)
      have hhor : C.Y.act a (horizontalTestObj M)
          (C.Y.cover.pullbackMap (horizontalActionTestHom M a) x) =
          C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι r) := by
        refine (restrictToHorizontal_obj_act M C.Y a x).symm.trans
          ((C.e.hom.comm a _).trans ?_)
        apply congrArg C.e.hom.toAlgHom
        refine (DFunLike.congr_fun (horizontalPullback_obj_act c C.P a)
          ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)).trans ?_
        have ht := horizontalTensorAct_tmul c C.P a (1 : HorizontalField H) (P.ι s)
        simp only [map_one] at ht
        exact ht.trans (congrArg (fun z ↦ (1 : HorizontalField H) ⊗ₜ[H] z) (P.equivariant a s).symm)
      rw [P.prescribed_spec.horizontal (U := Z) hU τ, P.prescribed_spec.horizontal hU θ]
      have hcomp := RingHom.congr_fun
        (C.Y.cover.pullbackMap_comp (horizontalActionTestHom M a) (scalarEndoMap M a θ)) x
      exact (congrArg (C.Y.act a U) hcomp).trans
        ((C.Y.act_natural a θ _).trans (congrArg (C.Y.cover.pullbackMap θ) hhor))
    · exact (congrArg (C.Y.act a W.toTestOverX)
        (P.prescribed_spec.local_eq v (W.scalarAct a) hU s)).trans
        ((P.integralIso_equivariant v W a s).trans (P.prescribed_spec.local_eq v W hU r).symm)
  let eZ : (Z.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[Z.test.carrier]
      (C.Y.cover.alg Z).obj := P.prescribed Z hU
  let eU : (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier]
      (C.Y.cover.alg U).obj := P.prescribed U hU
  have hz := map_chart_tmul eZ (show Z.test.carrier from b) s
  have hu := map_chart_tmul eU b r
  show C.Y.act a U (eZ ((show Z.test.carrier from b) ⊗ₜ[𝓞 H] s)) = eU (b ⊗ₜ[𝓞 H] r)
  exact (congrArg (C.Y.act a U) hz).trans ((map_mul _ _ _).trans
    ((congrArg₂ (· * ·) ((C.Y.act a U).commutes b) hgen).trans hu.symm))

/-- Paper: Complete IV.1.4.2, p. 387. Evaluation of the prescription at
a rank-one point on a global affinoid, ready for comparison with a family section. -/
@[expose] def prescribedAt (U : TestOverX M) {ϖ : U.test.carrier} {ρ : ℝ}
    (x : RankOneSpectrum U.test ϖ ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :=
  P.prescribed (U.atRankOne x hρ hρ') (U.atRankOne_isFieldTest x hρ hρ')

/-- Paper: Complete IV.1.4.2, p. 387. Agreement with the successive-multiple
construction on the invertible-log part of a mixed field test. -/
theorem prescribed_on_log (v : ChartPlace H) (W : InvertibleLogTest M v.w)
    (hW : RankOneFieldTest W.toTestOverX) (s : P.P.V.unop.obj) :
    letI := W.toTestOverX.test.algebraMapB.toAlgebra
    letI : Algebra H W.test.carrier := W.instAlgebraH
    P.prescribed W.toTestOverX hW (1 ⊗ₜ[𝓞 H] s) =
      invertibleLogIso M v.w v.p v.prime v.above C.Y C.P C.e W (1 ⊗ₜ[H] P.ι s) := by
  refine (P.prescribed_spec.local_eq v W.toLocalTestOverX.integral hW s).trans ?_
  refine (C.integralIso_on_log v W (P.atPlace v s)).trans ?_
  congr 1
  simp only [genericValue, atPlace, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

/-- Paper: Complete IV.1.3.2–IV.1.4.2, pp. 385–387. The global restriction
comparison on the log locus uses the same horizontal identification. -/
theorem mixedIso_eq_global_on_log (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (he : ∀ (b : HorizontalField H) (s : P.P.V.unop.obj),
      C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) =
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s))
    (v : ChartPlace H) (W : LocalTestOverX M v.w)
    (hW : IsUnit (evalIdealLog W (W.pt.coord 1))) (b : W.test.carrier) (s : P.P.V.unop.obj) :
    letI : Algebra H W.test.carrier := W.instAlgebraH
    letI := W.toTestOverX.test.algebraMapB.toAlgebra
    C.mixedIso v W (b ⊗ₜ[H] P.ι s) =
      e.hom.toCoverHom.app W.toTestOverX (b ⊗ₜ[𝓞 H] s) := by
  refine (DFunLike.congr_fun ((C.mixedIso_spec v).agreement W hW) _).trans ?_
  exact invertibleLogIso_eq_global_restriction M v.w v.p v.prime v.above C.Y P.P C.P C.e
    P.ι.toRingHom (fun r ↦ P.ι.commutes r) P.equivariant e he W hW b s

section

private def globalChartEquiv (e : C.Y ≅ (pullbackToQuotient M).obj P.P) (U : TestOverX M) :
    letI := U.test.algebraMapB.toAlgebra
    (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj :=
  AlgEquiv.ofAlgHom (e.hom.toCoverHom.app U) (e.inv.toCoverHom.app U)
    (congrArg (fun f ↦ f.toCoverHom.app U) e.hom_inv_id)
    (congrArg (fun f ↦ f.toCoverHom.app U) e.inv_hom_id)

private theorem globalChartEquiv_natural (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    {U Z : TestOverX M} (φ : U ⟶ Z) (b : U.test.carrier) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := Z.test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap φ (P.globalChartEquiv e U (b ⊗ₜ[𝓞 H] s)) =
      P.globalChartEquiv e Z (φ.hom.toRingHom b ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := Z.test.algebraMapB.toAlgebra
  exact (e.hom.toCoverHom.naturality φ (b ⊗ₜ[𝓞 H] s)).symm

private theorem chartCoefficientChange_natural (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    {U Z : TestOverX M} (φ : U ⟶ Z)
    {K D : Type u} [CommRing K] [CommRing D] [Algebra (𝓞 H) K] [Algebra K D]
    (gU : K →+* U.test.carrier) (gZ : K →+* Z.test.carrier)
    (hgU : gU.comp (algebraMap (𝓞 H) K) = U.test.algebraMapB)
    (hgZ : gZ.comp (algebraMap (𝓞 H) K) = Z.test.algebraMapB)
    (hφ : φ.hom.toRingHom.comp gU = gZ)
    (q : K ⊗[𝓞 H] P.P.V.unop.obj ≃ₐ[K] D) (b : U.test.carrier) (r : D) :
    letI := U.test.algebraMapB.toAlgebra
    letI := Z.test.algebraMapB.toAlgebra
    letI := gU.toAlgebra
    letI := gZ.toAlgebra
    C.Y.cover.pullbackMap φ (P.globalChartEquiv e U
      ((chartCoefficientChange gU hgU q).symm (b ⊗ₜ[K] r))) =
      P.globalChartEquiv e Z ((chartCoefficientChange gZ hgZ q).symm (φ.hom.toRingHom b ⊗ₜ[K] r)) := by
  let := U.test.algebraMapB.toAlgebra
  let := Z.test.algebraMapB.toAlgebra
  let := gU.toAlgebra
  let := gZ.toAlgebra
  let eU := chartCoefficientChange gU hgU q
  let eZ := chartCoefficientChange gZ hgZ q
  let φK : U.test.carrier →ₐ[K] Z.test.carrier :=
    { φ.hom.toRingHom with commutes' := RingHom.congr_fun hφ }
  let m := Algebra.TensorProduct.map φK (AlgHom.id K D)
  suffices h : ∀ x, C.Y.cover.pullbackMap φ (P.globalChartEquiv e U (eU.symm x)) =
      P.globalChartEquiv e Z (eZ.symm (m x)) from h (b ⊗ₜ[K] r)
  intro x
  obtain ⟨x, rfl⟩ := eU.surjective x
  rw [AlgEquiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b s =>
    have hU := chartCoefficientChange_tmul gU hgU q b s
    have hZ := chartCoefficientChange_tmul gZ hgZ q (φ.hom.toRingHom b) s
    have hm : m (b ⊗ₜ[K] q (1 ⊗ₜ[𝓞 H] s)) = φ.hom.toRingHom b ⊗ₜ[K] q (1 ⊗ₜ[𝓞 H] s) :=
      Algebra.TensorProduct.map_tmul _ _ _ _
    have hz : eZ.symm (m (eU (b ⊗ₜ[𝓞 H] s))) = φ.hom.toRingHom b ⊗ₜ[𝓞 H] s :=
      eZ.symm_apply_eq.mpr ((congrArg m hU).trans (hm.trans hZ.symm))
    exact (P.globalChartEquiv_natural e φ b s).trans
      (congrArg (P.globalChartEquiv e Z) hz.symm)

private def globalMixedFamily (e : C.Y ≅ (pullbackToQuotient M).obj P.P) (v : ChartPlace H) :
    C.MixedFamily v := fun W ↦
  let := W.test.algebraMapB.toAlgebra
  (chartCoefficientChange W.toH W.toH_comp_algebraMapB P.generic).symm.trans
    (P.globalChartEquiv e W.toTestOverX)

private theorem globalMixedFamily_tmul (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (v : ChartPlace H) (W : LocalTestOverX M v.w) (b : W.test.carrier) (s : P.P.V.unop.obj) :
    letI := W.instAlgebraH
    letI := W.test.algebraMapB.toAlgebra
    P.globalMixedFamily e v W (b ⊗ₜ[H] P.ι s) =
      P.globalChartEquiv e W.toTestOverX (b ⊗ₜ[𝓞 H] s) := by
  let := W.instAlgebraH
  let := W.test.algebraMapB.toAlgebra
  have h := chartCoefficientChange_tmul W.toH W.toH_comp_algebraMapB P.generic b s
  rw [P.generic_spec] at h
  exact congrArg (P.globalChartEquiv e W.toTestOverX)
    (by exact (AlgEquiv.symm_apply_eq _).mpr h.symm)

private theorem globalMixedFamily_spec (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (he : ∀ (b : HorizontalField H) (s : P.P.V.unop.obj),
      C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) =
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s))
    (v : ChartPlace H) : C.ExtendsLog v (P.globalMixedFamily e v) := by
  constructor
  · intro W Z φ b r
    have hφ : φ.hom.toRingHom.comp W.toH = Z.toH := by
      rw [LocalTestOverX.toH, ← RingHom.comp_assoc, φ.comm_toK]
      rfl
    exact P.chartCoefficientChange_natural e φ.toHom W.toH Z.toH W.toH_comp_algebraMapB
      Z.toH_comp_algebraMapB hφ P.generic b r
  · intro W hW
    let := W.instAlgebraH
    let := W.test.algebraMapB.toAlgebra
    let q := chartCoefficientChange W.toH W.toH_comp_algebraMapB P.generic
    refine AlgEquiv.ext fun x ↦ ?_
    -- The global integral coefficients generate after extending scalars to the test.
    obtain ⟨x, rfl⟩ := q.surjective x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul b s =>
      have hq := chartCoefficientChange_tmul W.toH W.toH_comp_algebraMapB P.generic b s
      rw [P.generic_spec] at hq
      have he := P.mixedIso_eq_global_on_log e he v W hW b s
      rw [(C.mixedIso_spec v).agreement W hW] at he
      have hm := P.globalMixedFamily_tmul e v W b s
      exact (congrArg (P.globalMixedFamily e v W) hq).trans
        (hm.trans (he.symm.trans (congrArg _ hq.symm)))

private theorem globalMixedFamily_eq (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (he : ∀ (b : HorizontalField H) (s : P.P.V.unop.obj),
      C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) =
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s))
    (v : ChartPlace H) : P.globalMixedFamily e v = C.mixedIso v :=
  (C.existsUnique_mixedIso v).unique (P.globalMixedFamily_spec e he v) (C.mixedIso_spec v)

private def globalIntegralFamily (e : C.Y ≅ (pullbackToQuotient M).obj P.P) (v : ChartPlace H) :
    C.IntegralFamily v := fun W ↦
  let := W.test.algebraMapB.toAlgebra
  (chartCoefficientChange W.toV W.commutes (P.baseChange v).exists.choose).symm.trans
    (P.globalChartEquiv e W.toTestOverX)

private theorem globalIntegralFamily_tmul (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (v : ChartPlace H) (W : IntegralLocalTest M v.w) (b : W.test.carrier) (s : P.P.V.unop.obj) :
    letI := W.toV.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    P.globalIntegralFamily e v W (b ⊗ₜ[v.w.adicCompletionIntegers H] P.atPlace v s) =
      P.globalChartEquiv e W.toTestOverX (b ⊗ₜ[𝓞 H] s) := by
  let := W.toV.toAlgebra
  let := W.test.algebraMapB.toAlgebra
  have h := chartCoefficientChange_tmul W.toV W.commutes (P.baseChange v).exists.choose b s
  rw [(P.baseChange v).exists.choose_spec] at h
  exact congrArg (P.globalChartEquiv e W.toTestOverX)
    (by exact (AlgEquiv.symm_apply_eq _).mpr h.symm)

private theorem globalIntegralFamily_agreement (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (he : ∀ (b : HorizontalField H) (s : P.P.V.unop.obj),
      C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) =
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s))
    (v : ChartPlace H) (W : LocalTestOverX M v.w) (r : (C.localModel v).obj) :
    letI := W.integral.toV.toAlgebra
    P.globalIntegralFamily e v W.integral (1 ⊗ₜ[v.w.adicCompletionIntegers H] r) =
      C.mixedIso v W (C.genericValue v W r) := by
  let V : Type u := v.w.adicCompletionIntegers H
  let : Algebra V W.test.carrier := W.integral.toV.toAlgebra
  let := W.instAlgebraH
  let := W.test.algebraMapB.toAlgebra
  let q := (P.baseChange v).exists.choose
  let L : (C.localModel v).obj →+* (C.Y.cover.alg W.toTestOverX).obj :=
    (P.globalIntegralFamily e v W.integral).toRingHom.comp
      (Algebra.TensorProduct.includeRight : (C.localModel v).obj →ₐ[V]
        W.test.carrier ⊗[V] (C.localModel v).obj).toRingHom
  let Cₖ : Type u := v.w.adicCompletion H
  let Wₖ : Cₖ →ₐ[H] W.test.carrier := { W.toK with commutes' := fun _ ↦ rfl }
  let J : (C.localModel v).obj →+* (W.test.carrier ⊗[H] C.P.V.unop.obj) :=
    (Algebra.TensorProduct.map Wₖ (AlgHom.id H C.P.V.unop.obj)).toRingHom.comp
      (Subalgebra.val (integralClosure V (Cₖ ⊗[H] C.P.V.unop.obj))).toRingHom
  let R := (C.mixedIso v W).toRingHom.comp J
  show L r = R r
  obtain ⟨x, rfl⟩ := q.surjective r
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    have hq := map_chart_tmul q a s
    rw [(P.baseChange v).exists.choose_spec] at hq
    have hscalar : L (algebraMap V (C.localModel v).obj a) =
        R (algebraMap V (C.localModel v).obj a) := by
      have hs : J (algebraMap V (C.localModel v).obj a) =
          algebraMap W.test.carrier (W.test.carrier ⊗[H] C.P.V.unop.obj) (W.integral.toV a) := by
        rfl
      let i : (C.localModel v).obj →ₐ[V] W.test.carrier ⊗[V] (C.localModel v).obj :=
        Algebra.TensorProduct.includeRight
      have hL : L (algebraMap V (C.localModel v).obj a) =
          algebraMap W.test.carrier (C.Y.cover.alg W.toTestOverX).obj (W.integral.toV a) :=
        (congrArg (P.globalIntegralFamily e v W.integral) (i.commutes a)).trans
          ((P.globalIntegralFamily e v W.integral).commutes (W.integral.toV a))
      exact hL.trans (((congrArg (C.mixedIso v W) hs).trans
        ((C.mixedIso v W).commutes (W.integral.toV a))).symm)
    have hgen : L (P.atPlace v s) = R (P.atPlace v s) := by
      have hs : J (P.atPlace v s) = (1 : W.test.carrier) ⊗ₜ[H] P.ι s := by
        have h := Algebra.TensorProduct.map_tmul Wₖ (AlgHom.id H C.P.V.unop.obj)
          (1 : Cₖ) (P.ι s)
        rw [map_one, AlgHom.id_apply] at h
        exact h
      have heq := DFunLike.congr_fun (congrFun (P.globalMixedFamily_eq e he v) W)
        ((1 : W.test.carrier) ⊗ₜ[H] P.ι s)
      exact (P.globalIntegralFamily_tmul e v W.integral 1 s).trans
        ((P.globalMixedFamily_tmul e v W 1 s).symm.trans
          (heq.trans (congrArg (C.mixedIso v W) hs.symm)))
    rw [hq, map_mul, map_mul, hscalar, hgen]

private theorem globalIntegralFamily_spec (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (he : ∀ (b : HorizontalField H) (s : P.P.V.unop.obj),
      C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) =
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s))
    (v : ChartPlace H) : C.ExtendsMixed v (P.globalIntegralFamily e v) := by
  refine ⟨?_, P.globalIntegralFamily_agreement e he v⟩
  intro W Z φ b r
  exact P.chartCoefficientChange_natural e φ.toHom W.toV Z.toV W.commutes Z.commutes
    φ.comm_toV (P.baseChange v).exists.choose b r

end

/-- Paper: Complete IV.1.3.2–IV.1.4.2, pp. 385–387. Any global equivariant
identification inducing the fixed horizontal one restricts to the prescription,
including at torsion and characteristic-p points. -/
theorem prescribed_eq_global (e : C.Y ≅ (pullbackToQuotient M).obj P.P)
    (he : ∀ (b : HorizontalField H) (s : P.P.V.unop.obj),
      C.e.hom.toAlgHom (b ⊗ₜ[H] P.ι s) =
        letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
        e.hom.toCoverHom.app (horizontalTestObj M) (b ⊗ₜ[𝓞 H] s))
    (U : TestOverX M) (hU : RankOneFieldTest U) (b : U.test.carrier) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    P.prescribed U hU (b ⊗ₜ[𝓞 H] s) = e.hom.toCoverHom.app U (b ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  have hgen : P.prescribed U hU (1 ⊗ₜ[𝓞 H] s) = P.globalChartEquiv e U (1 ⊗ₜ[𝓞 H] s) := by
    rcases hU.cases with hθ | ⟨v, W, rfl⟩
    · obtain ⟨θ⟩ := hθ
      exact (P.prescribed_spec.horizontal hU θ s).trans
        ((congrArg (C.Y.cover.pullbackMap θ) (he 1 s)).trans
          (by
            have hn := P.globalChartEquiv_natural e θ 1 s
            rw [map_one] at hn
            exact hn))
    · have h := (C.existsUnique_integralIso v).unique (C.integralIso_spec v)
        (P.globalIntegralFamily_spec e he v)
      exact (P.prescribed_spec.local_eq v W hU s).trans
        ((DFunLike.congr_fun (congrFun h W) _).trans (P.globalIntegralFamily_tmul e v W 1 s))
  let f : (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier]
      (C.Y.cover.alg U).obj := P.prescribed U hU
  show f (b ⊗ₜ[𝓞 H] s) = P.globalChartEquiv e U (b ⊗ₜ[𝓞 H] s)
  rw [map_chart_tmul f, map_chart_tmul (P.globalChartEquiv e U)]
  exact congrArg _ hgen

end HorizontalComparison.Normalization

open LocalChart

section

open Filter Topology
open scoped Pointwise

variable {g₀ : Ground ℚ ℚ} {c₀ : CoherentGenerators g₀} {M₀ : IntegralModel c₀}

private theorem eval_rational_two (S : UniformTateTest (𝓞 ℚ))
    (hact : (M₀.action.act (2 : 𝓞 ℚ)).toPowerSeries = 2 * PowerSeries.X - PowerSeries.X ^ 2)
    (x : S.carrier) (hx : IsTopologicallyNilpotent x) :
    S.evalFormalEndo (M₀.action.act (2 : 𝓞 ℚ)) x hx = 2 * x - x ^ 2 := by
  have h := S.hasSum_evalFormalEndo (M₀.action.act (2 : 𝓞 ℚ)) x hx
  refine h.unique ?_
  have hs := (hasSum_ite_eq (1 : ℕ) (2 * x)).sub (hasSum_ite_eq (2 : ℕ) (x ^ 2))
  convert hs using 1
  funext k
  rw [hact, two_mul, map_sub, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
    map_sub, map_add]
  by_cases h₁ : k = 1
  · subst k
    simp only [(by decide : (1 : ℕ) ≠ 2), ↓reduceIte, map_one, map_zero, sub_zero, pow_one,
      one_add_one_eq_two]
  · by_cases h₂ : k = 2
    · subst k
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, map_zero, map_one, zero_add,
        zero_sub, neg_mul, one_mul]
    · simp only [h₁, h₂, ↓reduceIte, zero_add, sub_zero, map_zero, zero_mul]

private def localResidue {w : HeightOneSpectrum (𝓞 ℚ)} (W : LocalTestOverX M₀ w)
    {u : W.test.carrier} {ρ : ℝ} (x : RankOneSpectrum W.test u ρ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) : LocalTestOverX M₀ w where
  toTestOverX := W.toTestOverX.atRankOne x hρ hρ'
  toK := (x.residueFieldTestHom hρ hρ').toRingHom.comp W.toK
  continuous_toK := (x.residueFieldTestHom hρ hρ').continuous_toRingHom.comp W.continuous_toK
  toK_map_plus b hb := (x.residueFieldTestHom hρ hρ').map_mem_plus _ (W.toK_map_plus b hb)
  toK_comp_algebraMapB := by
    exact (RingHom.comp_assoc _ _ (x.residueFieldTestHom hρ hρ').toRingHom).trans
      ((congrArg (fun f ↦ (x.residueFieldTestHom hρ hρ').toRingHom.comp f)
        W.toK_comp_algebraMapB).trans (x.residueFieldTestHom hρ hρ').commutes)

private theorem primitive_of_square_tower {E : Type} [CommMonoid E] (f : ℕ → E)
    (h0 : f 0 = 1) (h1 : f 1 ≠ 1) (hs : ∀ n, f (n + 1) ^ 2 = f n) (n : ℕ) :
    IsPrimitiveRoot (f n) (2 ^ n) := by
  have hp (n k : ℕ) : f (n + k) ^ (2 ^ k) = f n := by
    induction k with
    | zero => simp only [Nat.add_zero, pow_zero, pow_one]
    | succ k hk =>
      rw [pow_succ', pow_mul, ← Nat.add_assoc, hs, hk]
  have hn : f n ^ (2 ^ n) = 1 := by simpa only [Nat.zero_add, h0] using hp 0 n
  have hd : orderOf (f n) ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hkn : k = n := by
    by_contra hne
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n by omega)
    have hh := hp 1 (k + j)
    rw [show 1 + (k + j) = n by omega, pow_add, pow_mul, ← he, pow_orderOf_eq_one, one_pow] at hh
    exact h1 hh.symm
  rw [hkn] at he
  exact he ▸ IsPrimitiveRoot.orderOf (f n)

/-- In this parameter the multiplicative coordinate is 1 − h. The nonzero second
division coordinate forces the exact order at every level. -/
private theorem rationalSquareTower (Z : TestOverX M₀) [Nontrivial Z.test.carrier]
    (hact : (M₀.action.act (2 : 𝓞 ℚ)).toPowerSeries = 2 * PowerSeries.X - PowerSeries.X ^ 2)
    (hz : Z.pt.coord 1 = 0) (hu : IsUnit (Z.pt.coord 2)) (n : ℕ) :
    IsPrimitiveRoot (1 - Z.pt.coord ⟨2 ^ n, pow_pos (by decide) n⟩) (2 ^ n) := by
  let k (m : ℕ) : ℕ+ := ⟨2 ^ m, pow_pos (by decide) m⟩
  refine primitive_of_square_tower (fun i ↦ 1 - Z.pt.coord (k i)) ?_ ?_ ?_ n
  · have he : k 0 = 1 := by apply PNat.eq; exact pow_zero 2
    rw [he, hz, sub_zero]
  · have he : k 1 = 2 := by apply PNat.eq; exact pow_one 2
    rw [he, ne_eq, sub_eq_self]
    exact hu.ne_zero
  · intro i
    have hk : k i * 2 = k (i + 1) := by apply PNat.eq; exact (pow_succ 2 i).symm
    have hc := Z.pt.compat (k i) 2
    have hcast : ((2 : ℕ+) : 𝓞 ℚ) = 2 := by
      rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, Nat.cast_ofNat]
    rw [hcast, eval_rational_two _ hact, hk] at hc
    rw [hc]
    ring

private theorem rationalTorsionField (v : ChartPlace ℚ) (T : TowerParameter v M₀) (hv : v.p = 2)
    (hact : (M₀.action.act (2 : 𝓞 ℚ)).toPowerSeries = 2 * PowerSeries.X - PowerSeries.X ^ 2) :
    ∃ Z : LocalTestOverX M₀ v.w, RankOneFieldTest Z.toTestOverX ∧ Z.pt.coord 1 = 0 ∧
      evalIdealLog Z (Z.pt.coord 1) = 0 ∧ IsUnit (Z.pt.coord 2) ∧
      (∀ n : ℕ, IsPrimitiveRoot (1 - Z.pt.coord ⟨2 ^ n, pow_pos (by decide) n⟩) (2 ^ n)) ∧
      IsUnit (T.root Z.integral 0) := by
  obtain ⟨W, hW, hz, hlog, hu, _⟩ := torsion_point T
  have := hW.nontrivial
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨x⟩ := chartSpectrum_nonempty W.test (T.punctured W.integral) hρ hρ'
  let Z := localResidue W x hρ hρ'
  let φ : LocalTestOverX.Hom W Z := ⟨W.toTestOverX.toRankOne x hρ hρ', rfl⟩
  have hfield : RankOneFieldTest Z.toTestOverX := W.toTestOverX.atRankOne_isFieldTest x hρ hρ'
  have hmap (n : ℕ+) : φ.hom.toRingHom (W.pt.coord n) = Z.pt.coord n :=
    (PuncturedTowerPoint.map_coord φ.hom W.pt n).symm.trans
      (congrArg (fun p ↦ p.coord n) φ.map_pt)
  have hz' : Z.pt.coord 1 = 0 := by rw [← hmap, hz, map_zero]
  have hu' : IsUnit (Z.pt.coord 2) := by
    have he : (⟨v.p, v.prime.pos⟩ : ℕ+) = (2 : ℕ+) := PNat.eq (n := (2 : ℕ+)) hv
    rw [he] at hu
    rw [← hmap]
    exact hu.map φ.hom.toRingHom
  have : Nontrivial Z.test.carrier := hfield.1.nontrivial
  refine ⟨Z, hfield, hz', ?_, hu', rationalSquareTower Z.toTestOverX hact hz' hu',
    (T.punctured Z.integral).isUnit⟩
  rw [← hmap, ← evalIdealLog_map φ _ (W.pt.isTopologicallyNilpotent 1), hlog, map_zero]

private theorem gauss_to_rankOne {B : Type} [CommRing B] (A : UniformTateTest B)
    [Nontrivial A.carrier] (n : MulRingNorm A.carrier) (hn : Continuous n) (t : A.carrier)
    (ht : Huber.IsPseudoUniformizer t) :
    ∃ ρ : ℝ, ∃ x : RankOneSpectrum A t ρ, 0 < ρ ∧ ρ < 1 ∧
      ∀ b, x.seminorm b = 0 → b = 0 := by
  have hρ : 0 < n t := lt_of_le_of_ne (apply_nonneg n t)
    (fun h ↦ ht.isUnit.ne_zero (eq_zero_of_map_eq_zero n h.symm))
  have ht' := (hn.tendsto 0).comp ht.isTopologicallyNilpotent
  simp only [Function.comp_def, map_pow, map_zero] at ht'
  have h1 : n t < 1 := by
    have := tendsto_pow_atTop_nhds_zero_iff.mp ht'
    simpa only [abs_of_pos hρ] using this
  refine ⟨n t, ⟨n.toMulRingSeminorm, hn, ?_, rfl⟩, hρ, h1, fun b hb ↦
    eq_zero_of_map_eq_zero n hb⟩
  intro a ha
  show n a ≤ 1
  have hbounded := Huber.isPowerBounded_iff.mp
    (Huber.mem_powerBoundedSubring.mp (A.le_powerBounded ha))
  have hball : {b : A.carrier | n b < 1} ∈ 𝓝 (0 : A.carrier) :=
    (isOpen_lt hn continuous_const).mem_nhds
      (by simp only [Set.mem_ofPred_eq, map_zero, zero_lt_one])
  obtain ⟨m, hm⟩ := hbounded.exists_pow_mul_subset ht.isTopologicallyNilpotent hball
  by_contra! h
  have hpos : 0 < n t ^ m := pow_pos hρ m
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually
    (eventually_gt_atTop (n t ^ m)⁻¹)).exists
  have hlt : n (t ^ m * a ^ k) < 1 := hm (Set.mul_mem_mul (Set.mem_singleton _) ⟨k, rfl⟩)
  rw [map_mul, map_pow, map_pow] at hlt
  have hgt := (div_lt_iff₀ hpos).mp (show 1 / n t ^ m < n a ^ k by rwa [one_div])
  exact hlt.not_ge (by rw [mul_comm]; exact hgt.le)

/-- On the special fibre every scalar translate has first coordinate equal to its own
tower parameter. That parameter is a unit on the puncture. -/
private theorem special_coord_ne_zero (v : ChartPlace ℚ) (T : TowerParameter v M₀)
    (W : IntegralLocalTest M₀ v.w) (z : RankOneSpectrum W.test (T.root W 0) (1 / 2))
    (hz : z.seminorm (W.toV v.π) = 0) (a : ℚˣ) : (a • W.pt).coord 1 ≠ 0 := by
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  let f := z.residueFieldTestHom hρ hρ'
  let Q : IntegralLocalTest M₀ v.w :=
    { test := z.residueFieldTest hρ hρ'
      pt := (a • W.pt).map f
      toV := f.toRingHom.comp W.toV
      continuous_toV := f.continuous_toRingHom.comp W.continuous_toV
      map_plus := fun b ↦ f.map_mem_plus _ (W.map_plus b)
      commutes := by rw [RingHom.comp_assoc, W.commutes, f.commutes] }
  have hπ : Q.toV v.π = 0 := by
    have h := z.norm_residueMap (W.toV v.π)
    rw [hz, norm_eq_zero] at h
    exact (RingHom.congr_fun (z.residueFieldTestHom_toRingHom hρ hρ') _).trans h
  have : Nontrivial Q.test.carrier := inferInstanceAs (Nontrivial z.CompletedResidueField)
  have h := (T.punctured Q).isUnit.ne_zero
  rw [T.root_special Q hπ] at h
  exact fun he ↦ h ((PuncturedTowerPoint.map_coord f (a • W.pt) 1).trans
    ((congrArg f.toRingHom he).trans (map_zero _)))

private theorem chartMap_coord {U V : TestOverX M₀} (φ : U ⟶ V) (a : ℚˣ) :
    φ.hom.toRingHom ((a • U.pt).coord 1) = (a • V.pt).coord 1 :=
  (PuncturedTowerPoint.map_coord φ.hom (a • U.pt) 1).symm.trans
    (congrArg (fun p ↦ p.coord 1) ((scalarAct_map M₀ φ.hom a U.pt).trans
      (congrArg (a • ·) φ.map_pt)))

private theorem chartResidue_injective {B : Type} [CommRing B] {A : UniformTateTest B}
    {t : A.carrier} {ρ : ℝ} (x : RankOneSpectrum A t ρ) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hx : ∀ b, x.seminorm b = 0 → b = 0) :
    Function.Injective (x.residueFieldTestHom hρ hρ').toRingHom := by
  have hi : Function.Injective x.residueMap :=
    (injective_iff_map_eq_zero x.residueMap).mpr fun a ha ↦
      hx a ((x.norm_residueMap a).symm.trans (norm_eq_zero.mpr ha))
  rw [x.residueFieldTestHom_toRingHom]
  exact hi

/-- A zero at the Gauss point would force a scalar translate to vanish on the whole
integral chart by injectivity, contradicting its value at the special point. -/
private theorem mixedLogField (v : ChartPlace ℚ) (T : TowerParameter v M₀)
    (S : SplittingCharts T (baseField v) 2)
    (z : RankOneSpectrum S.charts.integral.test (T.root S.point.testOverV 0) (1 / 2))
    (hz : z.seminorm (S.point.toV v.π) = 0) :
    ∃ W : InvertibleLogTest M₀ v.w, RankOneFieldTest W.toTestOverX ∧ W.pt.coord 1 ≠ 0 := by
  let m : {n : ℕ // 2 < n} := ⟨3, by decide⟩
  let A := S.charts.mixed m
  let V := S.band m
  obtain ⟨n, hn, _⟩ := A.gauss (↑(2 : ℕ)) (Or.inl rfl)
  have : IsDomain A.test.carrier := A.domain
  obtain ⟨ρ, x, hρ, hρ', hx⟩ := gauss_to_rankOne A.test n hn (T.root V.integral 0)
    (T.punctured V.integral)
  let Z := localResidue V x hρ hρ'
  have hZ : RankOneFieldTest Z.toTestOverX := V.toTestOverX.atRankOne_isFieldTest x hρ hρ'
  let φ : S.point.testOverV.toTestOverX ⟶ Z.toTestOverX :=
    S.res m ≫ V.toTestOverX.toRankOne x hρ hρ'
  have hφ : Function.Injective φ.hom.toRingHom :=
    (chartResidue_injective x hρ hρ' hx).comp (S.charts.res_injective m)
  have hnz (a : ℚˣ) : (a • Z.pt).coord 1 ≠ 0 := fun h ↦
    special_coord_ne_zero v T S.point.testOverV z hz a
      (hφ ((chartMap_coord φ a).trans (h.trans (map_zero _).symm)))
  have hh : Z.pt.coord 1 ≠ 0 := by simpa only [one_smul] using hnz 1
  have hl : evalIdealLog Z (Z.pt.coord 1) ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := torsion_of_log_zero v Z hZ.1 h
    exact hnz _ hj
  let := hZ.1.toField
  exact ⟨⟨Z, hZ.1.nontrivial, isUnit_iff_ne_zero.mpr hl⟩, hZ, hh⟩

/-- Two copies of each test ring with the componentwise pullback. -/
private def pairPullback {U V : TestOverX M₀} (φ : U ⟶ V) :
    (Fin 2 → U.test.carrier) →+* (Fin 2 → V.test.carrier) :=
  RingHom.pi fun i ↦ φ.hom.toRingHom.comp (Pi.evalRingHom (fun _ : Fin 2 ↦ U.test.carrier) i)

private theorem pairBaseChange {U V : TestOverX M₀} (φ : U ⟶ V) :
    Function.Bijective (baseChangeHom M₀ φ
      (EU := CommAlgCat.FiniteEtale.of U.test.carrier (Fin 2 → U.test.carrier))
      (EV := CommAlgCat.FiniteEtale.of V.test.carrier (Fin 2 → V.test.carrier))
      (pairPullback φ) rfl) := by
  let := φ.hom.toRingHom.toAlgebra
  let e := Algebra.TensorProduct.piScalarRight U.test.carrier V.test.carrier V.test.carrier (Fin 2)
  refine Eq.mp (congrArg Function.Bijective ?_) e.bijective
  funext x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b r =>
    funext i
    exact (Algebra.smul_def (r i) b).trans (mul_comm _ _)

private def pairCover (M₀ : IntegralModel c₀) : EquivariantFiniteEtaleCover M₀ where
  cover :=
    { alg := fun U ↦ CommAlgCat.FiniteEtale.of U.test.carrier (Fin 2 → U.test.carrier)
      pullbackMap := pairPullback
      pullbackMap_algebraMap := fun _ ↦ rfl
      pullbackMap_id := fun _ ↦ rfl
      pullbackMap_comp := fun _ _ ↦ rfl
      isBaseChange := pairBaseChange }
  act := fun _ _ ↦ AlgEquiv.refl
  act_natural := fun _ {_ _} _ _ ↦ rfl
  act_one := fun _ _ ↦ rfl
  act_mul := fun _ _ _ _ ↦ rfl

private def pairCoefficients : Action (CommAlgCat.FiniteEtale.{0} ℚ)ᵒᵖ ℚˣ :=
  Action.trivial ℚˣ (op (CommAlgCat.FiniteEtale.of ℚ (Fin 2 → ℚ)))

private def pairEquiv (M₀ : IntegralModel c₀) :
    ((horizontalPullback c₀).obj pairCoefficients).alg.obj ≃ₐ[HorizontalField ℚ]
      ((restrictToHorizontal M₀).obj (pairCover M₀)).alg.obj :=
  Algebra.TensorProduct.piScalarRight ℚ (HorizontalField ℚ) (HorizontalField ℚ) (Fin 2)

private theorem pairEquivariant (M₀ : IntegralModel c₀) (a : ℚˣ)
    (x : HorizontalField ℚ ⊗[ℚ] pairCoefficients.V.unop.obj) :
    ((restrictToHorizontal M₀).obj (pairCover M₀)).act a (pairEquiv M₀ x) =
      pairEquiv M₀ (horizontalTensorAct c₀ pairCoefficients a x) := by
  let e : (HorizontalField ℚ ⊗[ℚ] pairCoefficients.V.unop.obj) ≃ₐ[HorizontalField ℚ]
      (Fin 2 → HorizontalField ℚ) := pairEquiv M₀
  let f : HorizontalField ℚ →+* HorizontalField ℚ := (horizontalActionTestHom M₀ a).hom.toRingHom
  have hf : f = (horizontalActionEquiv c₀ a).toRingHom :=
    (congrArg (fun φ ↦ φ.toRingHom) (horizontalActionTestHom_hom M₀ a)).trans
      (horizontalActionHom_toRingHom c₀ a)
  have he (y : HorizontalField ℚ ⊗[ℚ] pairCoefficients.V.unop.obj) (i : Fin 2) :
      f (e y i) = e (horizontalTensorAct c₀ pairCoefficients a y) i := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add, Pi.add_apply, map_add, map_add, map_add, Pi.add_apply, hy, hz]
    | tmul b r =>
      rw [horizontalTensorAct_tmul, hf]
      let q : Fin 2 → ℚ := r
      exact map_smul (horizontalActionEquiv c₀ a) (q i) b
  have h : (fun i ↦ f (e x i)) = e (horizontalTensorAct c₀ pairCoefficients a x) := funext (he x)
  exact (restrictToHorizontal_obj_act M₀ (pairCover M₀) a (pairEquiv M₀ x)).trans h

private def pairComparison (M₀ : IntegralModel c₀) : HorizontalComparison M₀ where
  Y := pairCover M₀
  P := pairCoefficients
  e :=
    { hom := ⟨(pairEquiv M₀).toAlgHom, pairEquivariant M₀⟩
      inv := ⟨(pairEquiv M₀).symm.toAlgHom, fun a y ↦ by
        apply (pairEquiv M₀).injective
        refine (pairEquivariant M₀ a ((pairEquiv M₀).symm y)).symm.trans ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ((pairEquiv M₀).apply_symm_apply _).symm⟩
      hom_inv_id := EquivariantHorizontalCover.Hom.ext
        (AlgHom.ext fun x ↦ (pairEquiv M₀).apply_symm_apply x)
      inv_hom_id := EquivariantHorizontalCover.Hom.ext
        (AlgHom.ext fun x ↦ (pairEquiv M₀).symm_apply_apply x) }

private theorem pairEvaluations (L : Type) [Field L] :
    Function.Bijective (fun i : Fin 2 ↦ Pi.evalAlgHom L (fun _ : Fin 2 ↦ L) i) := by
  classical
  constructor
  · intro i j h
    by_contra hij
    have he := AlgHom.congr_fun h (Pi.single i (1 : L))
    have hzero : (1 : L) = 0 := by
      simpa only [Pi.evalAlgHom_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] using he
    exact one_ne_zero hzero
  · intro f
    let p : PrimeSpectrum (Fin 2 → L) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
    obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq p
    refine ⟨i, (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L (Fin 2 → L)).injective ?_⟩
    refine (PrimeSpectrum.ext ?_).trans hq
    have hbot : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
    rw [Algebra.IsFiniteSplit.coe_algHomEquivPrimeSpectrum, PrimeSpectrum.comap_asIdeal,
      hbot, RingHom.ker_eq_comap_bot]
    rfl

private theorem pairSplit (K : Type) [Field K] [Algebra ℚ K] :
    let R := K ⊗[ℚ] (Fin 2 → ℚ)
    (∃ e : (K ⊗[K] R) ≃ₐ[K] ((R →ₐ[K] K) → K), ∀ r s, e (1 ⊗ₜ[K] r) s = s r) ∧
    ∃ s t : R →ₐ[K] K, s ≠ t := by
  let R := K ⊗[ℚ] (Fin 2 → ℚ)
  let e := Algebra.TensorProduct.piScalarRight ℚ K K (Fin 2)
  let labels : Fin 2 ≃ (R →ₐ[K] K) :=
    (Equiv.ofBijective _ (pairEvaluations K)).trans (e.arrowCongr (AlgEquiv.refl : K ≃ₐ[K] K)).symm
  refine ⟨⟨(Algebra.TensorProduct.lid K R).trans
    (e.trans (AlgEquiv.piCongrLeft' K (fun _ ↦ K) labels)), ?_⟩,
    labels 0, labels 1, labels.injective.ne (by decide)⟩
  intro r s
  obtain ⟨i, rfl⟩ := labels.surjective s
  have he : labels i r = e r i := rfl
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.lid_tmul, one_smul, AlgEquiv.trans_apply,
    AlgEquiv.piCongrLeft'_apply, he]
  exact congrArg (e r) (labels.symm_apply_apply i)

/-- Use the completion algebra from the chart throughout, including the sheet labels. -/
private theorem pairComparison_spec (M₀ : IntegralModel c₀) (v : ChartPlace ℚ) :
    ∃ C : HorizontalComparison M₀, C.Splits (baseField v) ∧
      (letI : Algebra ℚ (v.w.adicCompletion ℚ) :=
         HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v.w
       ∃ s t : (v.w.adicCompletion ℚ ⊗[ℚ] C.P.V.unop.obj) →ₐ[v.w.adicCompletion ℚ] (baseField v).L,
         s ≠ t) ∧
      ∀ U : TestOverX M₀, Nontrivial U.test.carrier → Nontrivial (C.Y.cover.alg U).obj := by
  let : Algebra ℚ (v.w.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v.w
  obtain ⟨hs, hst⟩ := pairSplit (v.w.adicCompletion ℚ)
  refine ⟨pairComparison M₀, hs, hst, fun U hU ↦ ?_⟩
  exact inferInstanceAs (Nontrivial (Fin 2 → U.test.carrier))

private theorem rationalChartModel :
    ∃ (g₀ : Ground ℚ ℚ) (c₀ : CoherentGenerators g₀) (M₀ : IntegralModel c₀) (v : ChartPlace ℚ),
      v.p = 2 ∧ (∀ q, c₀.pi q = (q.asIdeal.absNorm : 𝓞 ℚ)) ∧
      (M₀.action.act (2 : 𝓞 ℚ)).toPowerSeries = 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
  obtain ⟨g₀, c₀, w, _, M₀, _, _, hc, hw, _, _, hq, hs, _⟩ :=
    multiplicativeGroup_divisionSeries_witness 2 Nat.prime_two
  obtain ⟨v, _, hv⟩ := chartPlace_exists w
  refine ⟨g₀, c₀, M₀, v, hv.trans hw, hc, ?_⟩
  have h := M₀.X_mul_intQuotient ((2 : ℕ) : ℤ)
  rw [hq, hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, Int.cast_natCast, Nat.cast_ofNat] at h
  rw [← h]
  ring

end

/-- Paper: Complete IV.1.4, pp. 385–387. One rational example over 2 tests
the specialization, a torsion point with h = 0, the special point of U₂, a
nonzero mixed band, and a split cover with two distinguishable sheets.
The same Y, P_H and horizontal identification occur throughout. -/
theorem jointLocalCharts :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : ChartPlace ℚ) (T : TowerParameter v M)
      (C : HorizontalComparison M) (P : C.Normalization)
      (W : InvertibleLogTest M v.w) (Z : LocalTestOverX M v.w)
      (S : SplittingCharts T (baseField v) 2)
      (s t : (v.w.adicCompletion ℚ ⊗[ℚ] C.P.V.unop.obj) →ₐ[v.w.adicCompletion ℚ] (baseField v).L)
      (e : C.ExtendedSheets S),
      v.p = 2 ∧ (∀ q, c.pi q = (q.asIdeal.absNorm : 𝓞 ℚ)) ∧
      C.Splits (baseField v) ∧ s ≠ t ∧
      (baseField v).Inertia AlgEquiv.refl ∧
      Ideal.Quotient.mk (S.charts.reductionIdeal (C.chartAlgebra S).obj) (e.idempotent s) ≠
        Ideal.Quotient.mk (S.charts.reductionIdeal (C.chartAlgebra S).obj) (e.idempotent t) ∧
      RankOneFieldTest W.toTestOverX ∧ W.pt.coord 1 ≠ 0 ∧
      RankOneFieldTest Z.toTestOverX ∧ Z.pt.coord 1 = 0 ∧
      evalIdealLog Z (Z.pt.coord 1) = 0 ∧ IsUnit (Z.pt.coord 2) ∧
      (∀ n : ℕ, IsPrimitiveRoot (1 - Z.pt.coord ⟨2 ^ n, pow_pos (by decide) n⟩) (2 ^ n)) ∧
      IsUnit (T.root Z.integral 0) ∧
      C.ExtendsLog v (C.mixedIso v) ∧ C.ExtendsMixed v (C.integralIso v) ∧
      P.IsPrescribed P.prescribed ∧
      Nontrivial (C.Y.cover.alg (S.band ⟨3, by decide⟩).toTestOverX).obj ∧
      ∃ z : RankOneSpectrum S.charts.integral.test (T.root S.point.testOverV 0) (1/2),
        z.seminorm (S.point.toV v.π) = 0 ∧
        Nontrivial (C.Y.cover.alg (S.point.testOverV.toTestOverX.atRankOne z
          (by norm_num) (by norm_num))).obj := by
  obtain ⟨g, c, M, v, hv, hc, hact⟩ := rationalChartModel
  obtain ⟨T⟩ := towerParameter_nonempty v M
  obtain ⟨S⟩ := splittingCharts_nonempty T (baseField v) 2 (by decide)
  have hspecial := (unique_special_point S.point).exists
  rw [show (v.p : ℝ)⁻¹ = 1 / 2 by rw [hv, Nat.cast_ofNat, one_div]] at hspecial
  obtain ⟨z, hz⟩ := hspecial
  obtain ⟨W, hW, hW₀⟩ := mixedLogField v T S z hz
  obtain ⟨Z, hZ, hZ₀, hlog, hu, hprim, ht⟩ := rationalTorsionField v T hv hact
  let : Algebra ℚ (v.w.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v.w
  obtain ⟨C, hs, ⟨s, t, hne⟩, hC⟩ := pairComparison_spec M v
  obtain ⟨P⟩ := C.normalization_nonempty
  obtain ⟨e⟩ := C.extendedSheets_nonempty S
    (inferInstanceAs (IsGalois (v.w.adicCompletion ℚ) (v.w.adicCompletion ℚ))) hs
  refine ⟨g, c, M, v, T, C, P, W, Z, S, s, t, e, hv, hc, hs, hne, ?_,
    e.reduction_injective.ne hne, hW, hW₀, hZ, hZ₀, hlog, hu, hprim, ht,
    C.mixedIso_spec v, C.integralIso_spec v, P.prescribed_spec, hC _ ?_,
    z, hz, hC _ (S.point.testOverV.toTestOverX.atRankOne_isFieldTest z
      (by norm_num) (by norm_num)).1.nontrivial⟩
  · intro b _
    rw [AlgEquiv.coe_refl, id_eq, sub_self, map_zero]
    exact zero_lt_one
  · have := (S.charts.mixed ⟨3, by decide⟩).domain
    exact inferInstanceAs (Nontrivial (S.charts.mixed ⟨3, by decide⟩).test.carrier)

end Masullo.PartIV.Chapter1
