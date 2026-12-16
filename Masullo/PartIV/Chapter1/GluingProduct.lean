module

public import Masullo.PartIV.Chapter1.LocalCharts
import Masullo.PartIV.Chapter1.GluingProduct_Imports

/-! Complete IV.1.5.1 (2026-12-13), the full bounded product and its rational localizations (p. 389). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

universe v

variable {S : TestOverX M} {ι : Type v}

/-- Paper: Complete IV.1.5.1, p. 389. Q for an arbitrary family on an
affinoid (applied to J below). The joint projection identifies the ring
with *all* bounded tuples in the completed residue fields, equipped with
the uniform topology and unit ball. There is no condition at infinity. -/
structure PointProduct (S : TestOverX M) (z : ι → RankOneSpectrum S.test (S.pt.coord 1) ρ) where
  pos : 0 < ρ
  lt : ρ < 1
  unit : IsUnit (S.pt.coord 1)
  obj : TestOverX M
  eval : S ⟶ obj
  proj : ∀ i, obj ⟶ S.atRankOne (z i) pos lt
  eval_proj : ∀ i, eval ≫ proj i = S.toRankOne (z i) pos lt
  bijection : ∀ a : ∀ i, (z i).CompletedResidueField,
    (∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) ↔
      ∃! f : obj.test.carrier, ∀ i, (proj i).hom.toRingHom f = a i
  bounded : ∀ f : obj.test.carrier, ∃ C : ℝ, ∀ i,
    @Norm.norm (z i).CompletedResidueField _ ((proj i).hom.toRingHom f) ≤ C
  plus : ∀ f, f ∈ obj.test.plus ↔ ∀ i,
    @Norm.norm (z i).CompletedResidueField _ ((proj i).hom.toRingHom f) ≤ 1
  topology : ∀ N : Set obj.test.carrier, N ∈ 𝓝 0 ↔
    ∃ ε > (0 : ℝ), {f | ∀ i, @Norm.norm (z i).CompletedResidueField _ ((proj i).hom.toRingHom f) < ε} ⊆ N

namespace PointProduct

variable {z : ι → RankOneSpectrum S.test (S.pt.coord 1) ρ}

/-- Paper: Complete IV.1.5.1, p. 389. Evaluation is bounded on each
element after multiplying by a fixed power of h. -/
theorem evaluation_bound (hu : IsUnit (S.pt.coord 1)) (a : S.test.carrier) :
    ∃ n : ℕ, S.pt.coord 1 ^ n * a ∈ S.test.plus := by
  have _ := hu
  have h : Tendsto (fun n : ℕ ↦ S.pt.coord 1 ^ n * a) atTop (𝓝 0) := by
    simpa only [zero_mul] using (S.pt.isTopologicallyNilpotent 1).mul_const a
  exact (h.eventually (S.test.isOpen_plus.mem_nhds S.test.plus.zero_mem)).exists

variable (Q : PointProduct S z)

/-- Paper: Complete IV.1.5.1, p. 389. Coordinate evaluation in κ(zᵢ). -/
@[expose] def coord (i : ι) : Q.obj.test.carrier →+* (z i).CompletedResidueField :=
  (Q.proj i).hom.toRingHom

section

open scoped ENNReal

private theorem continuous_of_pow_mul_basis {R A : Type*} [CommRing R] [CommRing A]
    [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace A] [IsTopologicalRing A]
    {P : Subring R} (hP : IsOpen (P : Set R)) {t : R} (ht : IsUnit t) (φ : R →+* A)
    (hφ : ∀ U ∈ 𝓝 (0 : A), ∃ n : ℕ, ∀ a ∈ P, φ (t ^ n * a) ∈ U) : Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  intro U hU
  rw [map_zero] at hU
  obtain ⟨n, hn⟩ := hφ U hU
  obtain ⟨w, hw⟩ := ht.pow n
  let W : Set R := {a | (↑w⁻¹ : R) * a ∈ P}
  have hopen : IsOpen W := hP.preimage (continuous_const.mul continuous_id)
  have hzero : (0 : R) ∈ W := by
    show (↑w⁻¹ : R) * 0 ∈ P
    rw [mul_zero]
    exact P.zero_mem
  refine Filter.mem_map.2 <| mem_of_superset (hopen.mem_nhds hzero) fun a ha ↦ ?_
  have ha' : a = t ^ n * ((↑w⁻¹ : R) * a) := by rw [← hw, Units.mul_inv_cancel_left]
  exact ha'.symm ▸ hn _ ha

private def lpCoordinate {J : Type u} (K : J → Type u) [∀ j, NormedField (K j)] (j : J) :
    lp K ∞ →+* K j where
  toFun f := f j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem lp_norm_le_iff {J : Type u} (K : J → Type u) [∀ j, NormedField (K j)]
    (f : lp K ∞) {r : ℝ} (hr : 0 ≤ r) : ‖f‖ ≤ r ↔ ∀ j, ‖lpCoordinate K j f‖ ≤ r :=
  ⟨fun h j ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero f j).trans h,
    fun h ↦ lp.norm_le_of_forall_le hr h⟩

private def lpTateTest {B J : Type u} [CommRing B] (K : J → Type u)
    [∀ j, NormedField (K j)] [∀ j, CompleteSpace (K j)] [∀ j, IsUltrametricDist (K j)]
    {t : lp K ∞} (hu : IsUnit t) (ht : ‖t‖ < 1) (μ : B →+* lp K ∞)
    (hμ : ∀ b j, ‖lpCoordinate K j (μ b)‖ ≤ 1) : UniformTateTest B := by
  let π := lpCoordinate K
  have hnorm := lp_norm_le_iff K
  have hpow : IsPowMul (‖·‖ : lp K ∞ → ℝ) := by
    intro f n hn
    show ‖f ^ n‖ = ‖f‖ ^ n
    rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup,
      Real.iSup_pow_of_ne_zero (fun j ↦ norm_nonneg (f j)) (Nat.ne_of_gt hn)]
    congr 1
    funext j
    exact (norm_pow (f j) n)
  have : IsUltrametricDist (lp K ∞) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun f g ↦ (hnorm _ ((norm_nonneg f).trans (le_max_left _ _))).2 fun j ↦ by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero f j)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero g j))
  have : Huber.IsTateRing (lp K ∞) := Huber.IsTateRing.of_isUnit_norm_lt_one hu ht
  have : Huber.IsUniform (lp K ∞) :=
    Huber.IsUniform.of_isPowMul (Huber.IsPseudoUniformizer.of_norm_lt_one hu ht) hpow
  let Aplus : Subring (lp K ∞) := {
    carrier := {f | ∀ j, ‖π j f‖ ≤ 1}
    zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, norm_zero, zero_le_one, implies_true]
    one_mem' := by simp only [Set.mem_ofPred_eq, map_one, norm_one, le_refl, implies_true]
    add_mem' hf hg j := by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf j) (hg j))
    neg_mem' hf j := by rw [map_neg, norm_neg]; exact hf j
    mul_mem' hf hg j := by
      rw [map_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg j)).trans (hf j) }
  have hplus (f : lp K ∞) : f ∈ Aplus ↔ ∀ j, ‖π j f‖ ≤ 1 := Iff.rfl
  exact
    { carrier := lp K ∞
      plus := Aplus
      isOpen_plus := Aplus.toAddSubgroup.isOpen_of_mem_nhds
        (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun f hf ↦
          (hplus _).2 ((hnorm _ zero_le_one).1 (mem_ball_zero_iff.1 hf).le))
      le_powerBounded := fun f hf ↦ Huber.mem_powerBoundedSubring.2
        (Huber.IsPowerBounded.of_norm_le_one ((hnorm _ zero_le_one).2 ((hplus _).1 hf)))
      isIntegrallyClosed_plus := fun f hf ↦ (hplus _).2 fun j ↦ by
        let r : Aplus →+* normedFieldPlus (K j) :=
          ((π j).comp Aplus.subtype).codRestrict _ (fun a ↦ (hplus _).1 a.property j)
        exact normedFieldPlus_isIntegrallyClosed (K j) (π j f)
          (IsIntegral.map_of_comp_eq r (π j) rfl hf)
      algebraMapB := μ
      map_mem_plus := fun b ↦ (hplus _).2 (hμ b) }

private theorem exists_product_sameUniverse (hu : IsUnit (S.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) {J : Type u}
    (x : J → RankOneSpectrum S.test (S.pt.coord 1) ρ) : Nonempty (PointProduct S x) := by
  let K (j : J) := (x j).CompletedResidueField
  let _ (j : J) : NormedField (K j) := inferInstanceAs (NormedField (x j).CompletedResidueField)
  have _ (j : J) : CompleteSpace (K j) := inferInstanceAs (CompleteSpace (x j).CompletedResidueField)
  have _ (j : J) : IsUltrametricDist (K j) := (x j).isUltrametricDist_completedResidueField
  let π := lpCoordinate K
  let η : S.test.carrier →+* lp K ∞ :=
    (RingHom.pi fun j ↦ (x j).residueMap).codRestrict (lpInftySubring K) (by
      intro a
      obtain ⟨n, hn⟩ := evaluation_bound hu a
      refine memℓp_infty_iff.2 ⟨(ρ ^ n)⁻¹, ?_⟩
      rintro _ ⟨j, rfl⟩
      have h := (x j).le_one_on_plus _ hn
      rw [map_mul, map_pow, (x j).normalized] at h
      show ‖(x j).residueMap a‖ ≤ (ρ ^ n)⁻¹
      rw [(x j).norm_residueMap, ← one_div,
        le_div_iff₀ (pow_pos hρ n), mul_comm]
      exact h)
  have hη (j : J) (a : S.test.carrier) : π j (η a) = (x j).residueMap a := rfl
  have hnorm := lp_norm_le_iff K
  have hh : ‖η (S.pt.coord 1)‖ < 1 := by
    refine ((hnorm _ hρ.le).2 fun j ↦ ?_).trans_lt hρ'
    rw [hη, (x j).norm_residueMap, (x j).normalized]
  have hunit := hu.map η
  have hηplus (a : S.test.carrier) (ha : a ∈ S.test.plus) : ∀ j, ‖π j (η a)‖ ≤ 1 :=
    fun j ↦ by
      rw [hη, (x j).norm_residueMap]
      exact (x j).le_one_on_plus a ha
  let A := lpTateTest K hunit hh (η.comp S.test.algebraMapB)
    (fun b ↦ hηplus _ (S.test.map_mem_plus b))
  have hplus (f : lp K ∞) : f ∈ A.plus ↔ ∀ j, ‖π j f‖ ≤ 1 := Iff.rfl
  let φ : S.test ⟶ A :=
    { toRingHom := η
      continuous_toRingHom := continuous_of_pow_mul_basis S.test.isOpen_plus hu η (by
        intro U hU
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ'
        refine ⟨n, fun a ha ↦ hsub (mem_ball_zero_iff.2 ?_)⟩
        refine ((hnorm _ (pow_nonneg hρ.le n)).2 fun j ↦ ?_).trans_lt hn
        have hle := hηplus _ ha j
        rw [map_mul, map_mul, map_pow, map_pow, hη, norm_mul, norm_pow,
          (x j).norm_residueMap, (x j).normalized]
        exact mul_le_of_le_one_right (pow_nonneg hρ.le n) hle)
      map_mem_plus := fun a ha ↦ (hplus _).2 (hηplus a ha)
      commutes := rfl }
  let V : TestOverX M := ⟨A, S.pt.map φ⟩
  let p (j : J) : A ⟶ (S.atRankOne (x j) hρ hρ').test :=
    { toRingHom := π j
      continuous_toRingHom := (lp.lipschitzWith_one_eval ∞ j).continuous
      map_mem_plus := fun f hf ↦ (hplus _).1 hf j
      commutes := RingHom.ext fun b ↦ hη j _ }
  have hcomp (j : J) : φ ≫ p j = (x j).residueFieldTestHom hρ hρ' :=
    UniformTateTest.Hom.ext (by
      rw [(x j).residueFieldTestHom_toRingHom]
      exact RingHom.ext (hη j))
  refine ⟨{ pos := hρ, lt := hρ', unit := hu, obj := V, eval := ⟨φ, rfl⟩
            proj := fun j ↦ ⟨p j, by
              rw [← PuncturedTowerPoint.map_comp, hcomp]
              rfl⟩
            eval_proj := fun j ↦ TestOverX.Hom.ext (hcomp j)
            bijection := ?_, bounded := fun f ↦
              let g : lp K ∞ := f
              ⟨‖g‖, (hnorm _ (norm_nonneg g)).1 le_rfl⟩
            plus := hplus, topology := ?_ }⟩
  · intro a
    constructor
    · rintro ⟨C, hC⟩
      let f : lp K ∞ := ⟨a, memℓp_infty_iff.2 ⟨C, by rintro _ ⟨j, rfl⟩; exact hC j⟩⟩
      refine ⟨f, fun _ ↦ rfl, fun g hg ↦ lp.ext ?_⟩
      exact funext hg
    · rintro ⟨f, hf, -⟩
      let g : lp K ∞ := f
      exact ⟨‖g‖, fun j ↦ (congrArg (fun y : K j ↦ ‖y‖) (hf j)).ge.trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero g j)⟩
  · intro N
    show N ∈ 𝓝 (0 : lp K ∞) ↔
      ∃ ε > (0 : ℝ), {f : lp K ∞ | ∀ j, ‖π j f‖ < ε} ⊆ N
    constructor
    · intro hN
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨ε / 2, half_pos hε, fun f hf ↦ hsub (mem_ball_zero_iff.2 ?_)⟩
      exact ((hnorm _ (half_pos hε).le).2 fun j ↦ (hf j).le).trans_lt (half_lt_self hε)
    · rintro ⟨ε, hε, hsub⟩
      exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun f hf ↦ hsub fun j ↦
        (lp.norm_apply_le_norm ENNReal.top_ne_zero f j).trans_lt (mem_ball_zero_iff.1 hf)⟩

end

section

private def reindexProduct {J : Type u} (e : J ≃ ι)
    (Q : PointProduct S (z ∘ e)) : PointProduct S z := by
  let p := e.piCongrLeft (fun i ↦ Q.obj ⟶ S.atRankOne (z i) Q.pos Q.lt) Q.proj
  have hp (j : J) : p (e j) = Q.proj j := Equiv.piCongrLeft_apply_apply _ _ _ _
  refine { pos := Q.pos, lt := Q.lt, unit := Q.unit, obj := Q.obj, eval := Q.eval, proj := p
           eval_proj := e.forall_congr_right.1 fun j ↦ ?_
           bijection := fun a ↦ ?_, bounded := fun f ↦ ?_, plus := fun f ↦ ?_
           topology := fun N ↦ ?_ }
  · rw [hp]
    exact Q.eval_proj j
  · have he (f : Q.obj.test.carrier) :
        (∀ j, (Q.proj j).hom.toRingHom f = a (e j)) ↔
          ∀ i, (p i).hom.toRingHom f = a i :=
      e.forall_congr fun j ↦ by rw [hp]
    have hb (D : ℝ) : (∀ j, ‖a (e j)‖ ≤ D) ↔ ∀ i, ‖a i‖ ≤ D :=
      e.forall_congr_right (q := fun i ↦ ‖a i‖ ≤ D)
    simpa only [he, hb] using Q.bijection (fun j ↦ a (e j))
  · obtain ⟨D, hD⟩ := Q.bounded f
    exact ⟨D, e.forall_congr_right.1 fun j ↦ by rw [hp]; exact hD j⟩
  · exact (Q.plus f).trans (e.forall_congr fun j ↦ by rw [hp])
  · have he (ε : ℝ) : {f | ∀ j, @Norm.norm (z (e j)).CompletedResidueField _ ((Q.proj j).hom.toRingHom f) < ε} =
        {f | ∀ i, @Norm.norm (z i).CompletedResidueField _ ((p i).hom.toRingHom f) < ε} :=
      Set.ext fun _ ↦ e.forall_congr fun j ↦ by rw [hp]
    simpa only [he] using Q.topology N

end

/-- Paper: Complete IV.1.5.1, p. 389. The full product exists for every
index set small in the coefficient universe, including the spectrum itself. -/
theorem exists_product [Small.{u} ι] (hu : IsUnit (S.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) (z : ι → RankOneSpectrum S.test (S.pt.coord 1) ρ) :
    Nonempty (PointProduct S z) := by
  let e : Shrink.{u} ι ≃ ι := (equivShrink ι).symm
  obtain ⟨Q⟩ := exists_product_sameUniverse hu hρ hρ' (z ∘ e)
  exact ⟨reindexProduct e Q⟩

/-- Paper: Complete IV.1.5.1, p. 389. The evaluation homomorphism has the specified residues. -/
theorem coord_eval (i : ι) (a : S.test.carrier) :
    Q.coord i (Q.eval.hom.toRingHom a) = (z i).residueMap a := by
  have h := congrArg (fun f : S ⟶ S.atRankOne (z i) Q.pos Q.lt ↦ f.hom.toRingHom a)
    (Q.eval_proj i)
  exact h.trans (RingHom.congr_fun ((z i).residueFieldTestHom_toRingHom Q.pos Q.lt) a)

section

private theorem eval_tower_coord (n : ℕ+) :
    Q.eval.hom.toRingHom (S.pt.coord n) = Q.obj.pt.coord n := by
  exact congrArg (fun p ↦ p.coord n) Q.eval.map_pt

private theorem norm_coord_h (i : ι) : ‖Q.coord i (Q.obj.pt.coord 1)‖ = ρ := by
  rw [← eval_tower_coord Q, Q.coord_eval, (z i).norm_residueMap, (z i).normalized]

private theorem tendsto_rankOne_iff {B : Type u} [CommRing B] {A : UniformTateTest B}
    {t : A.carrier} {L : Filter ι} {f : ι → RankOneSpectrum A t ρ}
    {q : RankOneSpectrum A t ρ} :
    Tendsto f L (𝓝 q) ↔ ∀ a, Tendsto (fun i ↦ (f i).seminorm a) L (𝓝 (q.seminorm a)) := by
  have he : Topology.IsInducing (fun (x : RankOneSpectrum A t ρ) (a : A.carrier) ↦ x.seminorm a) :=
    ⟨rfl⟩
  exact he.tendsto_nhds_iff.trans tendsto_pi_nhds

private def coordinatePoint (i : ι) : RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ where
  seminorm :=
    { toFun := fun f ↦ ‖Q.coord i f‖
      map_zero' := by rw [map_zero, norm_zero]
      map_one' := by rw [map_one, norm_one]
      add_le' := fun f g ↦ (congrArg (fun x ↦ ‖x‖) (map_add (Q.coord i) f g)).le.trans
        (norm_add_le _ _)
      neg' := fun f ↦ by rw [map_neg, norm_neg]
      map_mul' := fun f g ↦ by rw [map_mul, norm_mul] }
  continuous_seminorm := by
    have hn : Continuous (fun y : (z i).CompletedResidueField ↦ ‖y‖) := continuous_norm
    have hp : Continuous (Q.coord i) := (Q.proj i).hom.continuous_toRingHom
    exact hn.comp hp
  le_one_on_plus f hf := (Q.plus f).1 hf i
  normalized := norm_coord_h Q i

private theorem coordinatePoint_apply (i : ι) (f : Q.obj.test.carrier) :
    (coordinatePoint Q i).seminorm f = ‖Q.coord i f‖ := rfl

end

/-- Paper: Complete IV.1.5.1, p. 389. The ultralimit gives a normalized
continuous multiplicative seminorm on the full product. -/
theorem existsUnique_limit (l : Ultrafilter ι) :
    ∃! q : RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ,
      ∀ f, Tendsto (fun i ↦ ‖Q.coord i f‖) l.toFilter (𝓝 (q.seminorm f)) := by
  have ht : Huber.IsPseudoUniformizer (Q.obj.pt.coord 1) :=
    Huber.isPseudoUniformizer_iff.2
      ⟨eval_tower_coord Q 1 ▸ Q.unit.map Q.eval.hom.toRingHom, Q.obj.pt.isTopologicallyNilpotent 1⟩
  have := RankOneSpectrum.compactSpace_rankOneSpectrum ht Q.pos Q.lt
  let l' := l.map (coordinatePoint Q)
  have h := tendsto_rankOne_iff.1 (show Tendsto (coordinatePoint Q) l.toFilter (𝓝 l'.lim)
    from l'.le_nhds_lim)
  simp only [coordinatePoint_apply] at h
  refine ⟨l'.lim, h, fun q hq ↦ RankOneSpectrum.ext (DFunLike.ext _ _ fun f ↦ ?_)⟩
  exact tendsto_nhds_unique (hq f) (h f)

/-- Paper: Complete IV.1.5.1, p. 389. The ultrafilter point on Q. -/
def point (l : Ultrafilter ι) := (Q.existsUnique_limit l).exists.choose

/-- Paper: Complete IV.1.5.1, p. 389. Evaluation of a function at the ultrafilter point. -/
theorem point_spec (l : Ultrafilter ι) (f : Q.obj.test.carrier) :
    Tendsto (fun i ↦ ‖Q.coord i f‖) l.toFilter (𝓝 ((Q.point l).seminorm f)) :=
  (Q.existsUnique_limit l).exists.choose_spec f

/-- Paper: Complete IV.1.5.1, p. 389. Coordinate points converge to the
ultrafilter point in the rank-one spectrum of Q. -/
theorem point_tendsto (l : Ultrafilter ι) :
    Tendsto (fun i ↦ Q.point (pure i)) l.toFilter (𝓝 (Q.point l)) := by
  refine tendsto_rankOne_iff.2 fun f ↦ (Q.point_spec l f).congr fun i ↦ ?_
  have h := Q.point_spec (pure i) f
  rw [Ultrafilter.coe_pure, Tendsto, Filter.map_pure, pure_le_nhds_iff] at h
  exact h

/-- Paper: Complete IV.1.5.1, p. 389. The induced point on the source
affinoid is the corresponding ultralimit there. -/
theorem induced_limit (l : Ultrafilter ι) :
    ∃ x : RankOneSpectrum S.test (S.pt.coord 1) ρ, Tendsto z l.toFilter (𝓝 x) ∧
      ∀ a, x.seminorm a = (Q.point l).seminorm (Q.eval.hom.toRingHom a) := by
  have ht : Huber.IsPseudoUniformizer (S.pt.coord 1) :=
    Huber.isPseudoUniformizer_iff.2 ⟨Q.unit, S.pt.isTopologicallyNilpotent 1⟩
  have := RankOneSpectrum.compactSpace_rankOneSpectrum ht Q.pos Q.lt
  let l' := l.map z
  have hx : Tendsto z l.toFilter (𝓝 l'.lim) := l'.le_nhds_lim
  refine ⟨l'.lim, hx, fun a ↦ ?_⟩
  have ha := Q.point_spec l (Q.eval.hom.toRingHom a)
  simp only [Q.coord_eval, RankOneSpectrum.norm_residueMap] at ha
  exact tendsto_nhds_unique (tendsto_rankOne_iff.1 hx a) ha

/-- Paper: Complete IV.1.5.1, p. 389. Partition the indices by a largest
generator, bounded away from zero. On that factor divide the denominator
and numerators by this generator, leaving just the denominator condition. -/
theorem partition (T : Finset Q.obj.test.carrier) (s : Q.obj.test.carrier)
    (h : Ideal.span (insert s (T : Set Q.obj.test.carrier)) = ⊤) :
    ∃ (δ : ℝ) (g : ι → Q.obj.test.carrier), 0 < δ ∧ ∀ i,
      g i ∈ insert s (T : Set Q.obj.test.carrier) ∧ δ ≤ ‖Q.coord i (g i)‖ ∧
      ∀ a ∈ insert s (T : Set Q.obj.test.carrier), ‖Q.coord i a‖ ≤ ‖Q.coord i (g i)‖ := by
  classical
  let U := insert s T
  have hU : (U : Set Q.obj.test.carrier) = insert s (T : Set Q.obj.test.carrier) :=
    Finset.coe_insert _ _
  have hne : U.Nonempty := ⟨s, Finset.mem_insert_self _ _⟩
  choose g hg hmax using fun i ↦ Finset.exists_max_image U (fun a ↦ ‖Q.coord i a‖) hne
  let r (i : ι) := ‖Q.coord i (g i)‖
  have h1 : (1 : Q.obj.test.carrier) ∈ Ideal.span (U : Set Q.obj.test.carrier) := by
    rw [hU, h]
    exact Submodule.mem_top
  have _ (i : ι) : IsUltrametricDist (z i).CompletedResidueField :=
    (z i).isUltrametricDist_completedResidueField
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ i, ‖Q.coord i 1‖ ≤ C * r i := by
    refine Submodule.span_induction
      (p := fun a _ ↦ ∃ C : ℝ, 0 < C ∧ ∀ i, ‖Q.coord i a‖ ≤ C * r i) ?_ ?_ ?_ ?_ h1
    · exact fun a ha ↦ ⟨1, one_pos, fun i ↦ by rw [one_mul]; exact hmax i a ha⟩
    · exact ⟨1, one_pos, fun i ↦ by rw [map_zero, norm_zero, one_mul]; exact norm_nonneg _⟩
    · rintro a b - - ⟨D, hD, ha⟩ ⟨E, hE, hb⟩
      refine ⟨max D E, hD.trans_le (le_max_left _ _), fun i ↦ ?_⟩
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((ha i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((hb i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    · rintro a b - ⟨D, hD, hb⟩
      obtain ⟨E, hE⟩ := Q.bounded a
      refine ⟨max 1 E * D, mul_pos (one_pos.trans_le (le_max_left _ _)) hD, fun i ↦ ?_⟩
      rw [smul_eq_mul, map_mul, norm_mul, mul_assoc]
      exact mul_le_mul ((hE i).trans (le_max_right _ _)) (hb i) (norm_nonneg _)
        (zero_le_one.trans (le_max_left _ _))
  obtain ⟨C, hC, hle⟩ := hC
  refine ⟨1 / C, g, div_pos one_pos hC, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hU ▸ (hg i : g i ∈ (U : Set Q.obj.test.carrier))
  · rw [div_le_iff₀ hC, mul_comm]
    simpa only [map_one, norm_one] using hle i
  · intro a ha
    have ha' : a ∈ (U : Set Q.obj.test.carrier) := hU.symm ▸ ha
    exact hmax i a ha'

section

private def truncation (b f : Q.obj.test.carrier) (δ : ℝ) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧ r = ‖Q.coord i f‖})

private theorem bddAbove_truncation_set (b f : Q.obj.test.carrier) (δ : ℝ) :
    BddAbove (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧ r = ‖Q.coord i f‖}) := by
  obtain ⟨C, hC⟩ := Q.bounded f
  refine ⟨max 0 C, fun r hr ↦ ?_⟩
  rcases Set.mem_insert_iff.1 hr with rfl | ⟨i, -, rfl⟩
  · exact le_max_left _ _
  · exact (hC i).trans (le_max_right _ _)

private theorem truncation_nonneg (b f : Q.obj.test.carrier) (δ : ℝ) :
    0 ≤ truncation Q b f δ :=
  le_csSup (bddAbove_truncation_set Q b f δ) (Set.mem_insert _ _)

private theorem norm_coord_le_truncation (b f : Q.obj.test.carrier) {δ : ℝ} {i : ι}
    (hi : δ < ‖Q.coord i b‖) : ‖Q.coord i f‖ ≤ truncation Q b f δ :=
  le_csSup (bddAbove_truncation_set Q b f δ) (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)

private theorem truncation_le (b f : Q.obj.test.carrier) {δ C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, δ < ‖Q.coord i b‖ → ‖Q.coord i f‖ ≤ C) :
    truncation Q b f δ ≤ C := by
  refine csSup_le (Set.insert_nonempty _ _) fun r hr ↦ ?_
  rcases Set.mem_insert_iff.1 hr with rfl | ⟨i, hi, rfl⟩
  · exact hC
  · exact h i hi

private theorem truncation_antitone (b f : Q.obj.test.carrier) :
    Antitone (truncation Q b f) :=
  fun _ _ h ↦ truncation_le Q b f (truncation_nonneg Q b f _)
    fun _ hi ↦ norm_coord_le_truncation Q b f (h.trans_lt hi)

private def truncationSeminorm (b : Q.obj.test.carrier) (δ : ℝ) :
    RingSeminorm Q.obj.test.carrier where
  toFun f := truncation Q b f δ
  map_zero' := (truncation_le Q b 0 le_rfl (fun i _ ↦ by rw [map_zero, norm_zero])).antisymm
    (truncation_nonneg Q b 0 δ)
  add_le' f g := truncation_le Q b (f + g)
    (add_nonneg (truncation_nonneg Q b f _) (truncation_nonneg Q b g _)) fun i hi ↦ by
      rw [map_add]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_coord_le_truncation Q b f hi) (norm_coord_le_truncation Q b g hi))
  neg' f := by
    have h : {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧ r = ‖Q.coord i (-f)‖} =
        {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧ r = ‖Q.coord i f‖} := by
      simp only [map_neg, norm_neg]
    exact congrArg (fun U ↦ sSup (insert 0 U)) h
  mul_le' f g := truncation_le Q b (f * g)
    (mul_nonneg (truncation_nonneg Q b f _) (truncation_nonneg Q b g _)) fun i hi ↦ by
      rw [map_mul, norm_mul]
      exact mul_le_mul (norm_coord_le_truncation Q b f hi) (norm_coord_le_truncation Q b g hi)
        (norm_nonneg _) (truncation_nonneg Q b f _)

private theorem truncation_pow (b f : Q.obj.test.carrier) (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    truncation Q b (f ^ n) δ = truncation Q b f δ ^ n := by
  let a (g : Q.obj.test.carrier) (j : Option {i : ι // δ < ‖Q.coord i b‖}) :=
    j.elim 0 (fun i ↦ ‖Q.coord i.val g‖)
  have ha (g : Q.obj.test.carrier) : truncation Q b g δ = ⨆ j, a g j := by
    refine congrArg sSup (Set.ext fun r ↦ ⟨?_, ?_⟩)
    · intro hr
      rcases Set.mem_insert_iff.1 hr with rfl | ⟨i, hi, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, hi⟩, rfl⟩
    · rintro ⟨(_ | i), rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨i.val, i.property, rfl⟩
  have h0 (j) : 0 ≤ a f j := by
    cases j with
    | none => exact le_rfl
    | some i => exact norm_nonneg (Q.coord i.val f)
  rw [ha, ha, Real.iSup_pow_of_ne_zero h0 hn.ne']
  congr 1
  funext j
  cases j with
  | none => exact (zero_pow hn.ne').symm
  | some i => show ‖Q.coord i.val (f ^ n)‖ = ‖Q.coord i.val f‖ ^ n
              rw [map_pow, norm_pow]

end

/-- Paper: Complete IV.1.5.1, p. 389. For the remaining denominator
condition the quotient seminorm is the limit of the indicated suprema.
Adjoining zero handles empty truncations. Boundedness follows from Q.bounded. -/
theorem localization_norm (b : Q.obj.test.carrier) (hb : b ∈ Q.obj.test.plus) :
    ∃ ν : RingSeminorm Q.obj.test.carrier, IsPowMul ν ∧ ∀ f,
      Tendsto (fun δ : ℝ ↦ sSup (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧
        r = ‖Q.coord i f‖})) (𝓝[<] 1) (𝓝 (ν f)) := by
  have _ := hb
  let p (δ : Set.Iio (1 : ℝ)) := truncationSeminorm Q b δ.val
  have hp : Directed (· ≥ ·) (fun δ ↦ (p δ : Q.obj.test.carrier → ℝ)) := by
    intro δ δ'
    exact ⟨max δ δ', fun f ↦ truncation_antitone Q b f (le_max_left δ.val δ'.val),
      fun f ↦ truncation_antitone Q b f (le_max_right δ.val δ'.val)⟩
  refine ⟨RingSeminorm.iInfOfDirected p hp,
    RingSeminorm.isPowMul_iInfOfDirected p hp (fun δ f _ hn ↦ truncation_pow Q b f δ.val hn), ?_⟩
  intro f
  have hbelow : BddBelow (truncation Q b f '' Set.Iio 1) :=
    ⟨0, by rintro _ ⟨δ, -, rfl⟩; exact truncation_nonneg Q b f δ⟩
  have h := ((truncation_antitone Q b f).antitoneOn (Set.Iio 1)).tendsto_nhdsLT hbelow
  rw [Set.image_eq_range] at h
  rw [RingSeminorm.iInfOfDirected_apply]
  exact h

section

private theorem exists_tuple (a : ∀ i, (z i).CompletedResidueField)
    (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    ∃ f : Q.obj.test.carrier, ∀ i, Q.coord i f = a i :=
  ((Q.bijection a).1 ha).exists

private theorem ext_coord {f g : Q.obj.test.carrier}
    (h : ∀ i, Q.coord i f = Q.coord i g) : f = g :=
  ((Q.bijection (fun i ↦ Q.coord i g)).1 (Q.bounded g)).unique h (fun _ ↦ rfl)

private theorem exists_cutoff (b : Q.obj.test.carrier) (δ : ℝ) :
    ∃ e : Q.obj.test.carrier, IsIdempotentElem e ∧
      ∀ i, Q.coord i e = if ‖Q.coord i b‖ ≤ δ then 1 else 0 := by
  classical
  obtain ⟨e, he⟩ := exists_tuple Q (fun i ↦ if ‖Q.coord i b‖ ≤ δ then 1 else 0)
    ⟨1, fun i ↦ by split <;> simp only [norm_one, norm_zero, le_refl, zero_le_one]⟩
  refine ⟨e, ext_coord Q fun i ↦ ?_, he⟩
  rw [map_mul, he]
  split <;> simp only [one_mul, zero_mul]

private theorem seminorm_le_of_coord_le {ν : RingSeminorm Q.obj.test.carrier}
    {b f : Q.obj.test.carrier}
    (hlim : Tendsto (truncation Q b f) (𝓝[<] 1) (𝓝 (ν f)))
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ i, ‖Q.coord i f‖ ≤ D) : ν f ≤ D :=
  le_of_tendsto hlim (.of_forall fun _ ↦ truncation_le Q b f hD fun i _ ↦ h i)

private theorem continuous_limit_seminorm (b : Q.obj.test.carrier)
    (ν : RingSeminorm Q.obj.test.carrier)
    (hlim : ∀ f, Tendsto (truncation Q b f) (𝓝[<] 1) (𝓝 (ν f))) :
    Continuous ν := by
  refine continuous_iff_continuousAt.2 fun f ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let N : Set Q.obj.test.carrier := {g | ∀ i, ‖Q.coord i g‖ < ε / 2}
  have hN : N ∈ 𝓝 (0 : Q.obj.test.carrier) :=
    (Q.topology N).2 ⟨ε / 2, half_pos hε, Set.Subset.rfl⟩
  have hc : ContinuousAt (fun g ↦ g - f) f := (continuous_id.sub continuous_const).continuousAt
  rw [← sub_self f] at hN
  filter_upwards [hc.preimage_mem_nhds hN] with g hg
  rw [Real.dist_eq]
  apply (abs_sub_map_le_sub ν g f).trans_lt
  exact (seminorm_le_of_coord_le Q (hlim (g - f)) (half_pos hε).le
    fun i ↦ (hg i).le).trans_lt (half_lt_self hε)

private theorem limit_seminorm_eq_zero_of_cutoff (b f e : Q.obj.test.carrier)
    {δ : ℝ} (hδ : δ < 1) (he : ∀ i, Q.coord i e = if ‖Q.coord i b‖ ≤ δ then 1 else 0)
    (hf : e * f = f) {ν : RingSeminorm Q.obj.test.carrier}
    (hlim : Tendsto (truncation Q b f) (𝓝[<] 1) (𝓝 (ν f))) : ν f = 0 := by
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hδ] with δ' hδ'
  refine le_antisymm (truncation_nonneg Q b f δ') (truncation_le Q b f le_rfl fun i hi ↦ ?_)
  have h := congrArg (Q.coord i) hf
  rw [map_mul, he, ite_eq_right (hδ'.1.trans hi).not_ge, zero_mul] at h
  rw [← h, norm_zero]

end

/-- Paper: Complete IV.1.5.1, p. 389. The null ideal is the closure
of the union of the summands supported on |bᵢ| ≤ δ for some δ < 1.
Each such summand is cut out by its characteristic idempotent in Q. -/
theorem null_by_truncation (b : Q.obj.test.carrier) (hb : b ∈ Q.obj.test.plus)
    (ν : RingSeminorm Q.obj.test.carrier)
    (hlim : ∀ f, Tendsto (fun δ : ℝ ↦ sSup (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧
      r = ‖Q.coord i f‖})) (𝓝[<] 1) (𝓝 (ν f))) :
    {f | ν f = 0} = closure {f | ∃ δ < (1 : ℝ), ∃ e : Q.obj.test.carrier,
      IsIdempotentElem e ∧ (∀ i, Q.coord i e = if ‖Q.coord i b‖ ≤ δ then 1 else 0) ∧
      e * f = f} := by
  have _ := hb
  have hl (f : Q.obj.test.carrier) : Tendsto (truncation Q b f) (𝓝[<] 1) (𝓝 (ν f)) :=
    hlim f
  ext f
  constructor
  · intro hf
    refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
    have hc : ContinuousAt (fun g : Q.obj.test.carrier ↦ g + f) 0 :=
      (continuous_id.add continuous_const).continuousAt
    have hpre : {g | g + f ∈ U} ∈ 𝓝 (0 : Q.obj.test.carrier) :=
      hc.preimage_mem_nhds (by simpa only [zero_add] using hU)
    obtain ⟨ε, hε, hsub⟩ := (Q.topology _).1 hpre
    have hsmall := (hl f).eventually (Iio_mem_nhds (show ν f < ε from hf.symm ▸ hε))
    have hlt : ∀ᶠ δ : ℝ in 𝓝[<] 1, δ < 1 := _root_.self_mem_nhdsWithin
    obtain ⟨δ, hδ, hd⟩ := (hlt.and hsmall).exists
    obtain ⟨e, he, heval⟩ := exists_cutoff Q b δ
    refine ⟨e * f, ⟨?_, δ, hδ, e, he, heval, ?_⟩⟩
    · have hh : ∀ i, ‖Q.coord i (e * f - f)‖ < ε := by
        intro i
        rw [map_sub, map_mul, heval]
        split_ifs with h
        · rw [one_mul, sub_self, norm_zero]
          exact hε
        · rw [zero_mul, zero_sub, norm_neg]
          exact (norm_coord_le_truncation Q b f (lt_of_not_ge h)).trans_lt hd
      have hmem := hsub hh
      rwa [Set.mem_ofPred_eq, sub_add_cancel] at hmem
    · rw [← mul_assoc, show e * e = e from he]
  · intro hf
    refine closure_minimal ?_ ((isClosed_singleton (x := (0 : ℝ))).preimage
      (continuous_limit_seminorm Q b ν hl)) hf
    rintro g ⟨δ, hδ, e, -, he, hg⟩
    exact limit_seminorm_eq_zero_of_cutoff Q b g e hδ he hg (hl g)

/-- Paper: Complete IV.1.5.1, p. 389. The truncated reciprocal represents
a power-bounded inverse modulo the null ideal. -/
theorem truncated_inverse (b : Q.obj.test.carrier) (hb : b ∈ Q.obj.test.plus)
    (ν : RingSeminorm Q.obj.test.carrier)
    (hlim : ∀ f, Tendsto (fun δ : ℝ ↦ sSup (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧
      r = ‖Q.coord i f‖})) (𝓝[<] 1) (𝓝 (ν f))) :
    ∃ g : Q.obj.test.carrier,
      (∀ i, Q.coord i g = if 1 / 2 < ‖Q.coord i b‖ then (Q.coord i b)⁻¹ else 0) ∧
      ν (b * g - 1) = 0 ∧ ∀ n : ℕ, ν (g ^ n) ≤ 1 := by
  classical
  have _ := hb
  obtain ⟨g, hg⟩ := exists_tuple Q (fun i ↦
    if 1 / 2 < ‖Q.coord i b‖ then (Q.coord i b)⁻¹ else 0) (by
      refine ⟨(1 / 2 : ℝ)⁻¹, fun i ↦ ?_⟩
      have hhalf : (0 : ℝ) < 1 / 2 := half_pos one_pos
      split_ifs with h
      · rw [norm_inv]
        exact (inv_le_inv₀ (hhalf.trans h) hhalf).2 h.le
      · rw [norm_zero]
        exact (inv_pos.mpr hhalf).le)
  refine ⟨g, hg, ?_, fun n ↦ ?_⟩
  · obtain ⟨e, _, he⟩ := exists_cutoff Q b (1 / 2)
    have heq : e * (b * g - 1) = b * g - 1 := by
      refine ext_coord Q fun i ↦ ?_
      simp only [map_mul, map_sub, map_one, he, hg]
      by_cases h : 1 / 2 < ‖Q.coord i b‖
      · simp only [ite_eq_left h, ite_eq_right h.not_ge,
          mul_inv_cancel₀ (norm_pos_iff.1 ((half_pos one_pos).trans h)), sub_self, mul_zero]
      · simp only [ite_eq_right h, ite_eq_left (le_of_not_gt h), one_mul]
    exact limit_seminorm_eq_zero_of_cutoff Q b _ e (half_lt_self one_pos) he heq (hlim _)
  · have hId : Tendsto (fun δ : ℝ ↦ δ⁻¹ ^ n) (𝓝[<] 1) (𝓝 1) := by
      have ht : Tendsto (fun δ : ℝ ↦ δ) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [inv_one, one_pow] using (ht.inv₀ one_ne_zero).pow n
    refine le_of_tendsto_of_tendsto (hlim (g ^ n)) hId ?_
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self (one_pos : (0 : ℝ) < 1))] with δ hδ
    have hδ₀ : 0 < δ := (half_pos one_pos).trans hδ.1
    refine truncation_le Q b (g ^ n) (pow_nonneg (inv_pos.mpr hδ₀).le _) fun i hi ↦ ?_
    rw [map_pow, norm_pow, hg, ite_eq_left (hδ.1.trans hi), norm_inv]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
      ((inv_le_inv₀ (hδ₀.trans hi) hδ₀).2 hi.le) n

section

private def nullIdeal (ν : RingSeminorm Q.obj.test.carrier) : Ideal Q.obj.test.carrier where
  carrier := {f | ν f = 0}
  zero_mem' := map_zero ν
  add_mem' {f g} hf hg := by
    have hf' : ν f = 0 := hf
    have hg' : ν g = 0 := hg
    exact le_antisymm (by simpa only [hf', hg', add_zero] using map_add_le_add ν f g)
      (apply_nonneg ν (f + g))
  smul_mem' a f hf := by
    have hf' : ν f = 0 := hf
    exact le_antisymm (by simpa only [smul_eq_mul, hf', mul_zero] using map_mul_le_mul ν a f)
      (apply_nonneg ν (a • f))

private theorem nullIdeal_mk_eq (ν : RingSeminorm Q.obj.test.carrier) {a f : Q.obj.test.carrier}
    (h : ν (a - f) = 0) :
    Ideal.Quotient.mk (nullIdeal Q ν) a = Ideal.Quotient.mk (nullIdeal Q ν) f :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h

private theorem cutoff_representative (b f : Q.obj.test.carrier)
    (ν : RingSeminorm Q.obj.test.carrier)
    (hlim : ∀ a, Tendsto (truncation Q b a) (𝓝[<] 1) (𝓝 (ν a)))
    {ε : ℝ} (hε : ν f < ε) :
    ∃ a, ν (a - f) = 0 ∧ ∀ i, ‖Q.coord i a‖ < ε := by
  have hlt : ∀ᶠ δ : ℝ in 𝓝[<] 1, δ < 1 := _root_.self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsmall⟩ := (hlt.and ((hlim f).eventually (Iio_mem_nhds hε))).exists
  obtain ⟨e, he, heval⟩ := exists_cutoff Q b δ
  refine ⟨(1 - e) * f, ?_, fun i ↦ ?_⟩
  · rw [sub_mul, one_mul, sub_sub_cancel_left, map_neg_eq_map]
    exact limit_seminorm_eq_zero_of_cutoff Q b (e * f) e hδ heval
      (by rw [← mul_assoc, show e * e = e from he]) (hlim _)
  · rw [map_mul, map_sub, map_one, heval]
    split_ifs with h
    · rw [sub_self, zero_mul, norm_zero]
      exact (apply_nonneg ν f).trans_lt hε
    · rw [sub_zero, one_mul]
      exact (norm_coord_le_truncation Q b f (lt_of_not_ge h)).trans_lt hsmall

private theorem isBounded_coord_ball (D : ℝ) :
    Huber.IsBounded {f : Q.obj.test.carrier | ∀ i, ‖Q.coord i f‖ ≤ D} := by
  refine Huber.isBounded_iff.2 fun U hU ↦ ?_
  obtain ⟨ε, hε, hsub⟩ := (Q.topology U).1 hU
  let C := max 1 D
  have hC : 0 < C := one_pos.trans_le (le_max_left _ _)
  let N : Set Q.obj.test.carrier := {f | ∀ i, ‖Q.coord i f‖ < ε / C}
  refine ⟨N, (Q.topology N).2 ⟨ε / C, div_pos hε hC, Set.Subset.rfl⟩, ?_⟩
  rintro _ ⟨f, hf, g, hg, rfl⟩
  refine hsub fun i ↦ ?_
  show ‖Q.coord i (f * g)‖ < ε
  rw [map_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left ((hg i).trans (le_max_right _ _)) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hC).1 (hf i))

private theorem tendsTo_zero_of_supported (b f e : Q.obj.test.carrier) {δ : ℝ} (hδ : δ < 1)
    (he : ∀ i, Q.coord i e = if ‖Q.coord i b‖ ≤ δ then 1 else 0) (hf : e * f = f) :
    Tendsto (fun n : ℕ ↦ b ^ n * f) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := Q.bounded f
  let C := max 0 D
  let r := max 0 δ
  have hr : 0 ≤ r := le_max_left _ _
  have hr' : r < 1 := max_lt zero_lt_one hδ
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const C
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := (Q.topology U).1 hU
  refine Filter.mem_map.2 ?_
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn
  refine hsub fun i ↦ ?_
  show ‖Q.coord i (b ^ n * f)‖ < ε
  rw [map_mul, map_pow, norm_mul, norm_pow]
  by_cases hi : ‖Q.coord i b‖ ≤ δ
  · exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hi.trans (le_max_right _ _)) _)
      ((hD i).trans (le_max_right _ _)) (norm_nonneg _) (pow_nonneg hr _)).trans_lt hn
  · have h := congrArg (Q.coord i) hf
    rw [map_mul, he, ite_eq_right hi, zero_mul] at h
    rw [← h, norm_zero, mul_zero]
    exact hε

private theorem quotient_powerBounded (b : Q.obj.test.carrier)
    (ν : RingSeminorm Q.obj.test.carrier)
    (hlim : ∀ a, Tendsto (truncation Q b a) (𝓝[<] 1) (𝓝 (ν a)))
    (a : Q.obj.test.carrier) (ha : ∀ n : ℕ, ν (a ^ n) ≤ 1) :
    Huber.IsPowerBounded (Ideal.Quotient.mk (nullIdeal Q ν) a) := by
  let I := nullIdeal Q ν
  have hq := QuotientRing.isOpenQuotientMap_mk I
  apply Huber.isPowerBounded_iff.2
  apply ((isBounded_coord_ball Q 2).image_of_isOpenMap hq.continuous.continuousAt hq.isOpenMap).subset
  rintro _ ⟨n, rfl⟩
  obtain ⟨g, hgf, hg⟩ := cutoff_representative Q b (a ^ n) ν hlim ((ha n).trans_lt one_lt_two)
  exact ⟨g, fun i ↦ (hg i).le, (nullIdeal_mk_eq Q ν hgf).trans (map_pow _ _ _)⟩

private theorem quotient_norm_inf (b f : Q.obj.test.carrier)
    (ν : RingSeminorm Q.obj.test.carrier)
    (hlim : ∀ a, Tendsto (truncation Q b a) (𝓝[<] 1) (𝓝 (ν a)))
    {A : Type*} [CommRing A] (q : Q.obj.test.carrier →+* A) (hq : ∀ a, q a = 0 ↔ ν a = 0) :
    ν f = sInf {r : ℝ | ∃ g, q g = q f ∧ r = ⨆ i, ‖Q.coord i g‖} := by
  let U : Set ℝ := {r | ∃ g, q g = q f ∧ r = ⨆ i, ‖Q.coord i g‖}
  have h0 (a : Q.obj.test.carrier) : 0 ≤ ⨆ i, ‖Q.coord i a‖ :=
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hU : BddBelow U := ⟨0, by rintro _ ⟨a, -, rfl⟩; exact h0 a⟩
  refine (le_csInf (show U.Nonempty from ⟨_, f, rfl, rfl⟩) ?_).antisymm ?_
  · rintro _ ⟨a, ha, rfl⟩
    have hz : ν (f - a) = 0 := (hq _).1 (by rw [map_sub, ha, sub_self])
    have hfa := abs_sub_map_le_sub ν f a
    rw [hz, abs_nonpos_iff, sub_eq_zero] at hfa
    rw [hfa]
    refine seminorm_le_of_coord_le Q (hlim a) (h0 a) fun i ↦ le_ciSup (f := fun j ↦ ‖Q.coord j a‖) ?_ i
    obtain ⟨D, hD⟩ := Q.bounded a
    exact ⟨D, by rintro _ ⟨j, rfl⟩; exact hD j⟩
  · refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
    obtain ⟨a, ha, hbound⟩ := cutoff_representative Q b f ν hlim hε
    have heq : q a = q f := by
      have hz := (hq _).2 ha
      rwa [map_sub, sub_eq_zero] at hz
    exact (csInf_le hU ⟨a, heq, rfl⟩).trans (Real.iSup_le (fun i ↦ (hbound i).le) ((apply_nonneg ν f).trans hε.le))

end

section

private theorem kills_nullIdeal {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (b : Q.obj.test.carrier) (hb : b ∈ Q.obj.test.plus) (ν : RingSeminorm Q.obj.test.carrier)
    (hlim : ∀ a, Tendsto (truncation Q b a) (𝓝[<] 1) (𝓝 (ν a)))
    (q : Q.obj.test.carrier →+* R) (hq : Continuous q) (v : R) (hv : q b * v = 1)
    (hpb : Huber.IsPowerBounded v) (f : Q.obj.test.carrier) (hf : ν f = 0) : q f = 0 := by
  have hmem : f ∈ closure {a | ∃ δ < (1 : ℝ), ∃ e : Q.obj.test.carrier,
      IsIdempotentElem e ∧ (∀ i, Q.coord i e = if ‖Q.coord i b‖ ≤ δ then 1 else 0) ∧
      e * a = a} := Q.null_by_truncation b hb ν hlim ▸ hf
  refine closure_minimal ?_ ((isClosed_singleton (x := (0 : R))).preimage hq) hmem
  rintro a ⟨δ, hδ, e, -, he, ha⟩
  have hzero := (hq.tendsto 0).comp (tendsTo_zero_of_supported Q b a e hδ he ha)
  rw [map_zero] at hzero
  have hprod := (Huber.isPowerBounded_iff.1 hpb).tendsto_mul hzero
    (Eventually.of_forall fun n : ℕ ↦ ⟨n, rfl⟩)
  have hconst : Tendsto (fun _ : ℕ ↦ q a) atTop (𝓝 0) := hprod.congr fun n ↦ by
    show q (b ^ n * a) * v ^ n = q a
    rw [map_mul, map_pow, mul_right_comm, ← mul_pow, hv, one_pow, one_mul]
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end

/-- Paper: Complete IV.1.5.1, p. 389. For |b| ≥ 1 the completed rational
algebra is the quotient by the null ideal of the displayed seminorm.
The quotient topology and the norm infimum are both specified. -/
theorem localization_quotient (b : Q.obj.test.carrier) (hb : b ∈ Q.obj.test.plus)
    (P : Huber.PairOfDefinition Q.obj.test.carrier)
    (ν : RingSeminorm Q.obj.test.carrier) (hν : IsPowMul ν)
    (hlim : ∀ f, Tendsto (fun δ : ℝ ↦ sSup (insert 0 {r : ℝ | ∃ i, δ < ‖Q.coord i b‖ ∧
      r = ‖Q.coord i f‖})) (𝓝[<] 1) (𝓝 (ν f))) :
    let T : Set Q.obj.test.carrier := {1}
    let hden := P.hasDenominatorPower_of_isOpen_span T b (Localization.Away b)
      (by simp [T])
    letI := P.locUniformSpace T b (Localization.Away b) hden
    letI := P.isUniformAddGroup_locUniformSpace T b (Localization.Away b) hden
    letI := P.isTopologicalRing_locUniformSpace T b (Localization.Away b) hden
    ∃ q : Q.obj.test.carrier →+* UniformSpace.Completion (Localization.Away b),
      (∀ f, q f = ↑(algebraMap Q.obj.test.carrier (Localization.Away b) f)) ∧
      Topology.IsQuotientMap q ∧ (∀ f, q f = 0 ↔ ν f = 0) ∧
      ∀ f, ν f = sInf {r : ℝ | ∃ g, q g = q f ∧ r = ⨆ i, ‖Q.coord i g‖} := by
  have _ := hν
  let A := Q.obj.test.carrier
  let T : Set A := {1}
  let L := Localization.Away b
  let hden := P.hasDenominatorPower_of_isOpen_span T b L (by simp only [T, Ideal.span_singleton_one,
    Submodule.top_coe, isOpen_univ])
  let _ := P.locUniformSpace T b L hden
  have _ := P.isUniformAddGroup_locUniformSpace T b L hden
  have _ := P.isTopologicalRing_locUniformSpace T b L hden
  have _ := P.isHuberRing_locUniformSpace T b L hden
  let q := P.toCompletionLoc T b L hden
  have qc := P.continuous_toCompletionLoc T b L hden
  have hqu : IsUnit (q b) := P.isUnit_toCompletionLoc_of_dvd T b L hden dvd_rfl
  have hqv : q b * (↑hqu.unit⁻¹ : UniformSpace.Completion L) = 1 :=
    Units.mul_inv_of_eq hqu.unit_spec
  have hqbound := P.isPowerBounded_toCompletionLoc_mul_unit_inv T b L hden
    (mul_one b).symm hqu (show 1 * 1 ∈ T by simp only [T, one_mul, Set.mem_singleton_iff])
  rw [map_one, one_mul] at hqbound
  let I := nullIdeal Q ν
  let mk := Ideal.Quotient.mk I
  have hm := QuotientRing.isOpenQuotientMap_mk I
  have qzero : ∀ f ∈ I, q f = 0 :=
    fun f hf ↦ kills_nullIdeal Q b hb ν hlim q qc _ hqv hqbound f hf
  have hclosed : IsClosed (I : Set A) :=
    (isClosed_singleton (x := (0 : ℝ))).preimage (continuous_limit_seminorm Q b ν hlim)
  have _ : T1Space (A ⧸ I) := (QuotientAddGroup.t1Space_iff (N := I.toAddSubgroup)).2 hclosed
  let _ : UniformSpace (A ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (A ⧸ I) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (A ⧸ I) := QuotientAddGroup.completeSpace_right A I.toAddSubgroup
  obtain ⟨g, -, hbg, hg⟩ := Q.truncated_inverse b hb ν hlim
  have hmulg : mk b * mk g = 1 := by
    have hg0 := nullIdeal_mk_eq Q ν (f := 0) (by rwa [sub_zero] : ν ((b * g - 1) - 0) = 0)
    rwa [map_zero, map_sub, map_mul, map_one, sub_eq_zero] at hg0
  have hu : IsUnit (mk b) := isUnit_iff_exists_inv.2 ⟨mk g, hmulg⟩
  have hunit : (↑hu.unit⁻¹ : A ⧸ I) = mk g :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hu.unit_spec]; exact hmulg)
  have hpow : Huber.IsBounded (Submonoid.closure ((fun t ↦ mk t * ↑hu.unit⁻¹) '' T) : Set (A ⧸ I)) := by
    refine Huber.isBounded_submonoidClosure ((Set.finite_singleton _).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t = 1 := ht
    rw [ht']
    show Huber.IsPowerBounded (mk 1 * ↑hu.unit⁻¹)
    rw [map_one, one_mul, hunit]
    exact quotient_powerBounded Q b ν hlim g hg
  obtain ⟨ψ, ⟨hψ, hψq⟩, -⟩ :=
    P.existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
      T b L hden hm.continuous.continuousAt hu hpow
  let φ := Ideal.Quotient.lift I q qzero
  have hφmk : φ.comp mk = q := RingHom.ext (fun _ ↦ Ideal.Quotient.lift_mk I q qzero)
  have hφ : Continuous φ := by
    apply hm.isQuotientMap.continuous_iff.2
    show Continuous (φ.comp mk)
    rwa [hφmk]
  have hinv : ψ.comp φ = RingHom.id (A ⧸ I) := by
    apply Ideal.Quotient.ringHom_ext
    rw [RingHom.comp_assoc, hφmk, hψq, RingHom.id_comp]
  have hinv' : φ.comp ψ = RingHom.id (UniformSpace.Completion L) :=
    P.eq_id_of_comp_toCompletionLoc_eq_self T b L hden _ (hφ.comp hψ) (by
      rw [RingHom.comp_assoc, hψq, hφmk])
  let e : (A ⧸ I) ≃ₜ UniformSpace.Completion L :=
    ⟨(RingEquiv.ofRingHom φ ψ hinv' hinv).toEquiv, hφ, hψ⟩
  have hquot : Topology.IsQuotientMap q := by
    rw [← hφmk]
    exact e.isQuotientMap.comp hm.isQuotientMap
  have hker (a : A) : q a = 0 ↔ ν a = 0 := by
    have he : Function.Injective φ := e.injective
    rw [← hφmk, RingHom.comp_apply, ← map_zero φ, he.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  exact ⟨q, P.toCompletionLoc_apply T b L hden, hquot, hker,
    fun a ↦ quotient_norm_inf Q b a ν hlim q hker⟩

section

private theorem tower_isPseudoUniformizer : Huber.IsPseudoUniformizer (Q.obj.pt.coord 1) :=
  Huber.isPseudoUniformizer_iff.2
    ⟨eval_tower_coord Q 1 ▸ Q.unit.map Q.eval.hom.toRingHom, Q.obj.pt.isTopologicallyNilpotent 1⟩

private theorem isUniform_of_localization_model {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (b : Q.obj.test.carrier) (ν : RingSeminorm Q.obj.test.carrier)
    (hν : IsPowMul ν) (hlim : ∀ f, Tendsto (truncation Q b f) (𝓝[<] 1) (𝓝 (ν f)))
    (q : Q.obj.test.carrier →+* R) (hq : Topology.IsQuotientMap q)
    (hker : ∀ a, q a = 0 ↔ ν a = 0) : Huber.IsUniform R := by
  let d (y : R) := ν (hq.surjective y).choose
  have hd (a : Q.obj.test.carrier) : d (q a) = ν a := by
    let f := (hq.surjective (q a)).choose
    have he : q f = q a := (hq.surjective (q a)).choose_spec
    have hz : ν (f - a) = 0 := (hker _).1 (by rw [map_sub, he, sub_self])
    have h := abs_sub_map_le_sub ν f a
    rwa [hz, abs_nonpos_iff, sub_eq_zero] at h
  have hdc : Continuous d := hq.continuous_iff.2
    ((continuous_limit_seminorm Q b ν hlim).congr fun a ↦ (hd a).symm)
  let N := d ⁻¹' Set.Iio 1
  have hN : N ∈ 𝓝 (0 : R) :=
    (isOpen_Iio.preimage hdc).mem_nhds (by
      show d 0 < 1
      rw [← map_zero q, hd, map_zero]
      exact zero_lt_one)
  have ht := tower_isPseudoUniformizer Q
  have htm := ht.map hq.continuous
  refine ⟨((isBounded_coord_ball Q 2).image_of_isPseudoUniformizer ht
    hq.continuous.continuousAt).subset ?_⟩
  intro y hy
  obtain ⟨a, rfl⟩ := hq.surjective y
  have hbound := Huber.isPowerBounded_iff.1 hy
  obtain ⟨m, hm⟩ := hbound.exists_pow_mul_subset htm.isTopologicallyNilpotent hN
  obtain ⟨w, hw⟩ := ht.isUnit.pow m
  have hle (n : ℕ) : ν (a ^ n) ≤ ν (↑w⁻¹ : Q.obj.test.carrier) := by
    have hmem : q (Q.obj.pt.coord 1 ^ m * a ^ n) ∈ N := by
      apply hm
      rw [map_mul, map_pow, map_pow]
      exact Set.mul_mem_mul rfl ⟨n, rfl⟩
    have hn : d (q (Q.obj.pt.coord 1 ^ m * a ^ n)) < 1 := hmem
    rw [hd] at hn
    calc
      ν (a ^ n) = ν ((↑w⁻¹ : Q.obj.test.carrier) * (Q.obj.pt.coord 1 ^ m * a ^ n)) := by
        rw [← hw, Units.inv_mul_cancel_left]
      _ ≤ ν (↑w⁻¹ : Q.obj.test.carrier) * ν (Q.obj.pt.coord 1 ^ m * a ^ n) := map_mul_le_mul ν _ _
      _ ≤ ν (↑w⁻¹ : Q.obj.test.carrier) := mul_le_of_le_one_right (apply_nonneg ν _) hn.le
  have ha : ν a ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ν (↑w⁻¹ : Q.obj.test.carrier)) h
    have hn' := hν a (Nat.succ_pos n) ▸ hle (n + 1)
    exact (hn.trans_le (pow_le_pow_right₀ h.le (Nat.le_succ n))).not_ge hn'
  obtain ⟨f, hf, hnorm⟩ := cutoff_representative Q b a ν hlim (ha.trans_lt one_lt_two)
  have hqf := (hker (f - a)).2 hf
  rw [map_sub, sub_eq_zero] at hqf
  exact ⟨f, fun i ↦ (hnorm i).le, hqf⟩

private theorem normalize_generators [DecidableEq Q.obj.test.carrier]
    (T : Finset Q.obj.test.carrier) (s : Q.obj.test.carrier)
    (h : Ideal.span (insert s (T : Set Q.obj.test.carrier)) = ⊤) :
    ∃ w : Q.obj.test.carrierˣ,
      (∀ a ∈ insert s T, a * (↑w⁻¹ : Q.obj.test.carrier) ∈ Q.obj.test.plus) ∧
      ∃ e : Q.obj.test.carrier → Q.obj.test.carrier, (∀ a, e a ∈ Q.obj.test.plus) ∧
        (∑ a ∈ insert s T, e a * a) = w.val := by
  obtain ⟨δ, g, hδ, hg⟩ := Q.partition T s h
  let U := insert s T
  have hU : (U : Set Q.obj.test.carrier) = insert s (T : Set Q.obj.test.carrier) :=
    Finset.coe_insert _ _
  have hgU (i : ι) : g i ∈ U := (hU.symm ▸ (hg i).1 : g i ∈ (U : Set _))
  choose C hC using Q.bounded
  obtain ⟨a, ha⟩ := exists_tuple Q (fun i ↦ Q.coord i (g i))
    ⟨∑ f ∈ U, max 0 (C f), fun i ↦ ((hC (g i) i).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun f _ ↦ le_max_left 0 (C f)) (hgU i))⟩
  obtain ⟨b, hb⟩ := exists_tuple Q (fun i ↦ (Q.coord i (g i))⁻¹)
    ⟨δ⁻¹, fun i ↦ by
      rw [norm_inv]
      exact (inv_le_inv₀ (hδ.trans_le (hg i).2.1) hδ).2 (hg i).2.1⟩
  have hab : a * b = 1 := by
    refine ext_coord Q fun i ↦ ?_
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ (norm_pos_iff.1 (hδ.trans_le (hg i).2.1))]
  let w : Q.obj.test.carrierˣ := ⟨a, b, hab, (mul_comm b a).trans hab⟩
  refine ⟨w, fun f hf ↦ (Q.plus _).2 fun i ↦ ?_, ?_⟩
  · show ‖Q.coord i (f * b)‖ ≤ 1
    rw [map_mul, hb, norm_mul, norm_inv]
    exact (mul_inv_le_iff₀ (hδ.trans_le (hg i).2.1)).2
      (by simpa only [one_mul] using (hg i).2.2 f (hU ▸ (hf : f ∈ (U : Set _))))
  · choose e he using fun f : Q.obj.test.carrier ↦
      exists_tuple Q (fun i ↦ if g i = f then 1 else 0)
        ⟨1, fun i ↦ by split <;> simp only [norm_one, norm_zero, zero_le_one, le_refl]⟩
    refine ⟨e, fun f ↦ (Q.plus _).2 fun i ↦ ?_, ext_coord Q fun i ↦ ?_⟩
    · show ‖Q.coord i (e f)‖ ≤ 1
      rw [he]
      split <;> simp only [norm_one, norm_zero, zero_le_one, le_refl]
    · show Q.coord i (∑ f ∈ U, e f * f) = Q.coord i a
      simp only [map_sum, map_mul, he, ha]
      rw [Finset.sum_eq_single_of_mem (g i) (hgU i)]
      · rw [ite_eq_left rfl, one_mul]
      · intro f _ hf
        rw [ite_eq_right (Ne.symm hf), zero_mul]

end

section

private theorem map_plus_powerBounded {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (q : Q.obj.test.carrier →+* R) (hq : Continuous q)
    {a : Q.obj.test.carrier} (ha : a ∈ Q.obj.test.plus) : Huber.IsPowerBounded (q a) :=
  (Huber.mem_powerBoundedSubring.1 (Q.obj.test.le_powerBounded ha)).map_of_isPseudoUniformizer
    (tower_isPseudoUniformizer Q) hq.continuousAt

private theorem normalizer_powerBounded {R : Type*} [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] (q : Q.obj.test.carrier →+* R) (hq : Continuous q)
    (U : Finset Q.obj.test.carrier) {a : Q.obj.test.carrier} {e : Q.obj.test.carrier → Q.obj.test.carrier}
    (he : ∀ f, e f ∈ Q.obj.test.plus) (ha : ∑ f ∈ U, e f * f = a) {v : R}
    (hv : ∀ f ∈ U, Huber.IsPowerBounded (q f * v)) : Huber.IsPowerBounded (q a * v) := by
  apply Huber.mem_powerBoundedSubring.1
  rw [← ha, map_sum, Finset.sum_mul]
  refine (Huber.powerBoundedSubring R).sum_mem fun f hf ↦ ?_
  rw [map_mul, mul_assoc]
  exact (Huber.powerBoundedSubring R).mul_mem
    (Huber.mem_powerBoundedSubring.2 (map_plus_powerBounded Q q hq (he f)))
    (Huber.mem_powerBoundedSubring.2 (hv f hf))

end

/-- Paper: Complete IV.1.5.1, p. 389. Stable uniformity, quantified over
actual completed rational localizations with any pair of definition. -/
theorem stably_uniform (P : Huber.PairOfDefinition Q.obj.test.carrier)
    (T : Finset Q.obj.test.carrier) (s : Q.obj.test.carrier)
    (h : IsOpen (Ideal.span (T : Set Q.obj.test.carrier) : Set Q.obj.test.carrier)) :
    let hden := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) h
    letI := P.locUniformSpace T s (Localization.Away s) hden
    letI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
    letI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
    Huber.IsUniform (UniformSpace.Completion (Localization.Away s)) := by
  classical
  let A := Q.obj.test.carrier
  let L := Localization.Away s
  let hden := P.hasDenominatorPower_of_isOpen_span T s L h
  let _ := P.locUniformSpace T s L hden
  have _ := P.isUniformAddGroup_locUniformSpace T s L hden
  have _ := P.isTopologicalRing_locUniformSpace T s L hden
  have _ := P.isHuberRing_locUniformSpace T s L hden
  let qS := P.toCompletionLoc T s L hden
  have hcS := P.continuous_toCompletionLoc T s L hden
  have huS : IsUnit (qS s) := P.isUnit_toCompletionLoc_of_dvd T s L hden dvd_rfl
  let vS : UniformSpace.Completion L := ↑huS.unit⁻¹
  have hvS : qS s * vS = 1 := Units.mul_inv_of_eq huS.unit_spec
  have hspan := Huber.IsTateRing.eq_top_of_isOpen h
  obtain ⟨w, hw, e, he, hsum⟩ := normalize_generators Q T s (by rw [Ideal.span_insert, hspan, sup_top_eq])
  let b : A := s * ↑w⁻¹
  have hb : b ∈ Q.obj.test.plus := hw s (Finset.mem_insert_self _ _)
  have hbs : b * (w : A) = s := Units.inv_mul_cancel_right s w
  let V : Set A := {1}
  let L' := Localization.Away b
  let hden' := P.hasDenominatorPower_of_isOpen_span V b L' (by simp only [V, Ideal.span_singleton_one,
    Submodule.top_coe, isOpen_univ])
  let _ := P.locUniformSpace V b L' hden'
  have _ := P.isUniformAddGroup_locUniformSpace V b L' hden'
  have _ := P.isTopologicalRing_locUniformSpace V b L' hden'
  have _ := P.isHuberRing_locUniformSpace V b L' hden'
  let qB := P.toCompletionLoc V b L' hden'
  have hcB := P.continuous_toCompletionLoc V b L' hden'
  have huB : IsUnit (qB b) := P.isUnit_toCompletionLoc_of_dvd V b L' hden' dvd_rfl
  let vB : UniformSpace.Completion L' := ↑huB.unit⁻¹
  have hvB : qB b * vB = 1 := Units.mul_inv_of_eq huB.unit_spec
  obtain ⟨ν, hν, hl⟩ := Q.localization_norm b hb
  obtain ⟨q, -, hquot, hker, -⟩ := Q.localization_quotient b hb P ν hν hl
  have : Huber.IsUniform (UniformSpace.Completion L') :=
    isUniform_of_localization_model Q b ν hν hl q hquot hker
  have hpbS (a : A) (ha : a ∈ T) : Huber.IsPowerBounded (qS a * vS) := by
    refine P.isPowerBounded_toCompletionLoc_mul_unit_inv T s L hden (mul_one s).symm huS ?_
    rw [mul_one]
    exact Finset.mem_coe.2 ha
  have hpbB : Huber.IsPowerBounded vB := by
    have hpb := P.isPowerBounded_toCompletionLoc_mul_unit_inv V b L' hden'
      (mul_one b).symm huB (show 1 * 1 ∈ V by simp only [V, one_mul, Set.mem_singleton_iff])
    simpa only [map_one, one_mul] using hpb
  have hSU : IsUnit (qS b) := isUnit_iff_exists_inv.2 ⟨qS w.val * vS, by
    rw [← mul_assoc, ← map_mul, hbs, hvS]⟩
  have hBU : IsUnit (qB s) := isUnit_iff_exists_inv.2 ⟨qB (↑w⁻¹ : A) * vB, by
    rw [← mul_assoc, ← map_mul]
    exact hvB⟩
  have hSU' : (↑hSU.unit⁻¹ : UniformSpace.Completion L) = qS w.val * vS :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hSU.unit_spec, ← mul_assoc, ← map_mul, hbs, hvS])
  have hBU' : (↑hBU.unit⁻¹ : UniformSpace.Completion L') = qB (↑w⁻¹ : A) * vB :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hBU.unit_spec, ← mul_assoc, ← map_mul]; exact hvB)
  have hspanB : Huber.IsBounded (Submonoid.closure
      ((fun t ↦ qS t * ↑hSU.unit⁻¹) '' V) : Set (UniformSpace.Completion L)) := by
    refine Huber.isBounded_submonoidClosure ((Set.finite_singleton _).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t = 1 := ht
    rw [ht']
    show Huber.IsPowerBounded (qS 1 * ↑hSU.unit⁻¹)
    rw [map_one, one_mul, hSU']
    refine normalizer_powerBounded Q qS hcS (insert s T) he hsum fun a ha ↦ ?_
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [hvS]
      exact Huber.isPowerBounded_one
    · exact hpbS a ha
  obtain ⟨φ, ⟨hφ, hφe⟩, -⟩ :=
    P.existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
      V b L' hden' hcS.continuousAt hSU hspanB
  obtain ⟨ψ, ⟨hψ, hψe⟩, -⟩ := P.existsUnique_continuous_ringHom_completion_locTopology
    T s L hden hcB.continuousAt hBU (by
      intro a ha
      rw [hBU', ← mul_assoc, ← map_mul]
      exact Huber.mem_powerBoundedSubring.1 ((Huber.powerBoundedSubring _).mul_mem
        (Huber.mem_powerBoundedSubring.2 (map_plus_powerBounded Q qB hcB
          (hw a (Finset.mem_insert_of_mem ha)))) (Huber.mem_powerBoundedSubring.2 hpbB)))
  have hS : φ.comp ψ = RingHom.id (UniformSpace.Completion L) :=
    P.eq_id_of_comp_toCompletionLoc_eq_self T s L hden _ (hφ.comp hψ) (by
      rw [RingHom.comp_assoc, hψe, hφe])
  have hB : ψ.comp φ = RingHom.id (UniformSpace.Completion L') :=
    P.eq_id_of_comp_toCompletionLoc_eq_self V b L' hden' _ (hψ.comp hφ) (by
      rw [RingHom.comp_assoc, hφe, hψe])
  exact Huber.IsUniform.of_ringEquiv (RingEquiv.ofRingHom φ ψ hS hB) hφ hψ

/-! ### Gluing over complementary idempotents

For the bounded product we prove sheafiness directly. Two points lying on
opposite sides of a binary open cover can be separated by the indicator of
a coordinatewise norm comparison (`separates`). Compactness turns these
pointwise separations into one idempotent refining the cover on a rational open.

We adapt the presentation-limit argument of IV.1.3.1 (`FamilyTest`), here
with two complementary idempotents on the same ring. Both pieces are
restrictions of the original diagram. This lets us glue over a compact
open by induction on a finite subcover, then pass to the limit over all
rational presentations. We work after applying `Hom(E, -)` throughout.
-/

namespace ProductGluing

open ValuationSpectrum _root_.TopologicalSpace Huber Huber.PairOfDefinition

section

private def unitLocus {R : Type u} [CommRing R] [TopologicalSpace R] (L : Subring R) (e : R) :
    Opens ↥(spa L) := ⟨_, isOpen_setOf_notMem_supp L e⟩

private theorem mem_unitLocus {R : Type u} [CommRing R] [TopologicalSpace R] {L : Subring R}
    {e : R} {v : ↥(spa L)} : v ∈ unitLocus L e ↔ v.val.valuation e ≠ 0 := by
  change e ∉ v.val.supp ↔ _
  rw [supp_eq_valuation_supp, Valuation.mem_supp_iff]

private theorem mem_complement {R : Type u} [CommRing R] [TopologicalSpace R] {L : Subring R}
    {e : R} (he : IsIdempotentElem e) {v : ↥(spa L)} :
    v ∈ unitLocus L (1 - e) ↔ v ∉ unitLocus L e := by
  rw [mem_unitLocus, mem_unitLocus, not_not]
  constructor
  · intro h
    have h0 : v.val.valuation (1 - e) * v.val.valuation e = 0 := by
      rw [← map_mul, sub_mul, one_mul, he.eq, sub_self, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left h
  · intro h h'
    have := v.val.valuation.map_add (1 - e) e
    rw [sub_add_cancel, map_one] at this
    simp only [h, h', max_self, not_le.mpr zero_lt_one] at this

end

section Gluing

open _root_.TopologicalSpace
variable {X : Type u} [TopologicalSpace X]
    {C : Type (u + 1)} [Category.{u} C] {E : C}
    {L : (Opens X)ᵒᵖ ⥤ C} {κ : Type u} {U : κ → Opens X}

private def res {W V : Opens X} (h : V ≤ W) (s : E ⟶ L.obj (op W)) :
    E ⟶ L.obj (op V) := s ≫ L.map (homOfLE h).op

private theorem res_res {W V Z : Opens X} (h : V ≤ W) (k : Z ≤ V) (s : E ⟶ L.obj (op W)) :
    res k (res h s) = res (k.trans h) s := by
  simp only [res, Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private theorem res_id {W : Opens X} (s : E ⟶ L.obj (op W)) : res le_rfl s = s := by
  simp [res]

private def Agrees (s : ∀ i, E ⟶ L.obj (op (U i))) {W : Opens X} (z : E ⟶ L.obj (op W)) : Prop :=
  ∀ i V (h : V ≤ W) (k : V ≤ U i), res h z = res k (s i)

private theorem Agrees.restrict {s : ∀ i, E ⟶ L.obj (op (U i))} {W V : Opens X}
    {z : E ⟶ L.obj (op W)} (hz : Agrees s z) (h : V ≤ W) : Agrees s (res h z) :=
  fun i Z a b ↦ (res_res h a z).trans (hz i Z (a.trans h) b)

end Gluing

section RationalCompactness
open ValuationSpectrum Filter Topology
variable {E : Type u} [CommRing E]

/-- Taking each comparison along an ultrafilter gives a limit in the valuation spectrum. -/
private theorem spv_ultrafilter_limit (F : Ultrafilter (Spv E)) :
    ∃ v : Spv E, ↑F ≤ 𝓝 v ∧ ∀ a b, v.toValuativeRel.vle a b ↔
      ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b := by
  let v : Spv E := ⟨{
    vle := fun a b ↦ ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b
    vle_total := fun a b ↦ Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_total a b)
    vle_trans := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_trans hw.1 hw.2
    vle_add := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_add hw.1 hw.2
    mul_vle_mul_left := fun h c ↦ h.mono fun w hw ↦ w.toValuativeRel.mul_vle_mul_left hw c
    vle_mul_cancel := fun h k ↦ ((Ultrafilter.eventually_not.mpr h).and k).mono
      fun w hw ↦ w.toValuativeRel.vle_mul_cancel hw.1 hw.2
    not_vle_one_zero := Ultrafilter.eventually_not.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.not_vle_one_zero)
    vle_mul_comm := Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_mul_comm }⟩
  refine ⟨v, ?_, fun _ _ ↦ Iff.rfl⟩
  rw [instTopologicalSpace_eq_generateFrom, TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ ?_
  rintro _ ⟨hv, a, b, rfl⟩
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b v).mp hv
  apply le_principal_iff.mpr
  exact (Eventually.and hle (Ultrafilter.eventually_not.mpr hne)).mono
    fun w hw ↦ (mem_basicOpen_iff a b w).mpr hw

/-- Restricting to an ideal only discards values below every retained nonzero value. -/
private theorem spv_specializes_restrict (v : Spv E) (I : Ideal E)
    (hfg : ∃ J : Ideal E, J.FG ∧ I.radical = J.radical) :
    v ⤳ restrictToIdeal v I hfg := by
  refine specializes_of_forall_mem_basicOpen fun a b h ↦ ?_
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b _).mp h
  have hb : v.valuation.restrictToIdeal I hfg b ≠ 0 :=
    fun hz ↦ hne ((vle_restrictToIdeal v I hfg b 0).mpr (.inl hz))
  refine (mem_basicOpen_iff_valuation a b v).mpr ⟨?_, fun hz ↦
    hb (v.valuation.restrictToIdeal_apply_of_eq_zero I hfg hz)⟩
  rcases (vle_restrictToIdeal v I hfg a b).mp hle with ha | ⟨_, hab⟩
  · exact le_of_not_gt fun hba ↦ v.valuation.restrictToIdeal_ne_zero_of_le I hfg hb hba.le ha
  · exact (valuation_le_iff v a b).mpr hab

/-- Restrict the comparison limit to make it continuous. Openness of the numerator
ideal ensures that restriction preserves the nonzero denominator. -/
private theorem compact_spaBasicOpen [TopologicalSpace E] [IsTopologicalRing E]
    (P : Huber.PairOfDefinition E) (J : Subring E) {T : Finset E} (s : E)
    (hT : IsOpen (Ideal.span (T : Set E) : Set E)) :
    IsCompact (spaBasicOpen J T s : Set ↥(spa J)) := by
  have hset : (spaBasicOpen J T s : Set ↥(spa J)) = Subtype.val ⁻¹' rationalSubset J T s :=
    Set.ext fun _ ↦ mem_spaBasicOpen
  rw [hset]
  refine IsInducing.subtypeVal.isCompact_preimage' ?_ (by
    rw [Subtype.range_coe]; exact rationalSubset_subset_spa _ _ _)
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun F hF ↦ ?_
  have he := (show ∀ᶠ w : Spv E in F, w ∈ rationalSubset J T s from hF).mono
    fun w hw ↦ (mem_rationalSubset_iff J T s w).mp hw
  obtain ⟨v, hv, hcmp⟩ := spv_ultrafilter_limit F
  let I := P.extendedIdealOfDefinition
  have hfg : ∃ K : Ideal E, K.FG ∧ I.radical = K.radical :=
    ⟨I, P.fg_extendedIdealOfDefinition, rfl⟩
  have hs := spv_specializes_restrict v I hfg
  have hle (t : E) (ht : t ∈ T) : v.toValuativeRel.vle t s :=
    (hcmp t s).mpr (he.mono fun _ hw ↦ hw.2.1 t ht)
  have hne : ¬ v.toValuativeRel.vle s 0 :=
    mt (hcmp s 0).mp (Ultrafilter.eventually_not.mp (he.mono fun _ hw ↦ hw.2.2))
  have hden : v.valuation.restrictToIdeal I hfg s ≠ 0 :=
    v.valuation.restrictToIdeal_ne_zero_of_isAdmissible I hfg
      ((P.le_radical_of_isOpen hT).trans (Ideal.radical_mono
        (Ideal.span_mono (Set.subset_insert s (T : Set E)))))
      (fun hz ↦ hne ((valuation_le_iff v s 0).mp (by rw [hz, map_zero])))
      (fun t ht ↦ (valuation_le_iff v t s).mpr (hle t ht))
  refine ⟨restrictToIdeal v I hfg, (mem_rationalSubset_iff _ _ _ _).mpr
    ⟨(mem_spa_iff _ _).mpr ⟨?_, ?_⟩, fun t ht ↦
      (vle_restrictToIdeal v I hfg t s).mpr (.inr ⟨hden, hle t ht⟩), ?_⟩, hv.trans hs⟩
  · refine isContinuous_of_mem_spvOfIdeal_of_forall_vlt_one P
      (restrictToIdeal_mem_spvOfIdeal v I hfg) fun a ha ↦ ?_
    refine vlt_of_specializes hs ?_
      (Or.inr (restrictToIdeal v I hfg).toValuativeRel.not_vle_one_zero)
    intro h
    obtain ⟨w, hw, hw'⟩ := (he.and ((hcmp _ _).mp h)).exists
    exact not_vle_one_of_isContinuous_of_mem_idealOfDefinition P ((mem_spa_iff _ _).mp hw.1).1 ha hw'
  · intro a ha
    refine (vle_restrictToIdeal v I hfg a 1).mpr (Or.inr ⟨by rw [map_one]; exact one_ne_zero, ?_⟩)
    exact (hcmp _ _).mpr (he.mono fun w hw ↦ ((mem_spa_iff _ _).mp hw.1).2 a ha)
  · intro h
    exact ((vle_restrictToIdeal v I hfg s 0).mp h).elim hden fun h' ↦ hne h'.2

end RationalCompactness

section PresentationGluing

open ValuationSpectrum _root_.TopologicalSpace Huber Huber.PairOfDefinition
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {P : Huber.PairOfDefinition R} {J : Subring R} {E : CompleteSeparatedTopCommRingCat.{u}}

private theorem empty_completion (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) (i : PresentationIndex (P := P) J ⊥) :
    Subsingleton i.pres.completionLocObj := by
  let p := i.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isHuberRing_completion_locTopology P p.num p.den _ p.hasDenominatorPower
  have hempty : rationalSubset J p.num p.den = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact i.le_open (show (⟨v, rationalSubset_subset_spa _ _ _ hv⟩ : ↥(spa J)) ∈
      spaBasicOpen J p.num p.den from mem_spaBasicOpen.mpr hv)
  have h := isRingOfIntegralElements_completedPlusSubring P J (fun j _ ↦ hP j.property)
    (fun _ h ↦ mem_powerBoundedSubring.mp (hJ.le_powerBoundedSubring h))
    p.num p.den _ p.hasDenominatorPower
  have := (spa_eq_empty_iff_subsingleton _ h).mp
    (spa_completedPlusSubring_eq_empty_of_rationalSubset_eq_empty P J p.num p.den _
      p.hasDenominatorPower hempty)
  exact Function.Injective.subsingleton (ConcreteCategory.bijective_of_isIso
    p.completionLocObjCommRingCatIso.hom).1

private theorem empty_maps (B : CompleteSeparatedTopCommRingCat.{u}) [Subsingleton B] :
    ∃! _z : E ⟶ B, True := by
  let f : E →+* B := { toFun := fun _ ↦ 0
                       map_zero' := rfl
                       map_one' := Subsingleton.elim _ _
                       map_mul' := fun _ _ ↦ Subsingleton.elim _ _
                       map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨ObjectProperty.homMk (⟨f, continuous_const⟩ : E.obj ⟶ B.obj), trivial, fun z _ ↦ ?_⟩
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _

private theorem empty_section (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) :
    ∃! _z : E ⟶ (presentationLimitPresheaf P J).obj (op ⊥), True := by
  rw [presentationLimitPresheaf_obj]
  let app (i : PresentationIndex (P := P) J ⊥) : E ⟶ i.pres.completionLocObj :=
    have := empty_completion hJ hP i
    (empty_maps _).choose
  have hu (i : PresentationIndex (P := P) J ⊥) (f g : E ⟶ i.pres.completionLocObj) : f = g :=
    have := empty_completion hJ hP i
    (empty_maps _).unique (show True from trivial) (show True from trivial)
  have hn : ∀ {i j : PresentationIndex (P := P) J ⊥} (f : i ⟶ j),
      app i ≫ Presentation.restrictionHom f.le = app j := fun {_ j} _ ↦ hu j _ _
  refine ⟨eqToHom (presentationIndexCone_pt J ⊥ E app hn).symm ≫
    presentationLimitLift J ⊥ (presentationIndexCone J ⊥ E app hn), trivial, fun z _ ↦ ?_⟩
  exact presentationLimit_hom_ext_toPresentation fun i ↦ hu i _ _

private def leg {W : Opens ↥(spa J)} (i : PresentationIndex (P := P) J W) :
    (presentationLimitPresheaf P J).obj (op W) ⟶ i.pres.completionLocObj :=
  eqToHom (presentationLimitPresheaf_obj P J (op W)) ≫ presentationLimitπToPresentation J W i

private theorem leg_res {W V : Opens ↥(spa J)} (h : V ≤ W)
    (i : PresentationIndex (P := P) J V) :
    (presentationLimitPresheaf P J).map (homOfLE h).op ≫ leg i =
      leg (P := P) (J := J) ⟨i.pres, i.isOpen_span, i.le_open.trans h⟩ := by
  simp [leg]
  congr 1
  have he : (presentationIndexRestrict h).obj i =
      (⟨i.pres, i.isOpen_span, i.le_open.trans h⟩ : PresentationIndex (P := P) J W) :=
    PresentationIndex.ext (presentationIndexRestrict_obj_pres h i)
  simpa only [eqToHom_refl, Category.comp_id] using
    (presentationLimitπToPresentation_comp_eqToHom_congr he
      (congrArg Presentation.completionLocObj (presentationIndexRestrict_obj_pres h i)) rfl)

private theorem leg_ext {W : Opens ↥(spa J)} {x y : E ⟶ (presentationLimitPresheaf P J).obj (op W)}
    (h : ∀ i : PresentationIndex (P := P) J W, x ≫ leg i = y ≫ leg i) : x = y := by
  apply (cancel_mono (eqToHom (presentationLimitPresheaf_obj P J (op W)))).mp
  apply presentationLimit_hom_ext_toPresentation
  intro i
  rw [Category.assoc, Category.assoc]
  exact h i

private theorem leg_refine {W : Opens ↥(spa J)} {i j : PresentationIndex (P := P) J W} (h : i ≤ j) :
    leg i ≫ Presentation.restrictionHom h = leg j := by
  rw [leg, Category.assoc, presentationLimitπ_comp_restriction h]
  rfl

private theorem leg_lift {W : Opens ↥(spa J)}
    (t : ∀ i : PresentationIndex (P := P) J W, E ⟶ i.pres.completionLocObj)
    (ht : ∀ {i j : PresentationIndex (P := P) J W} (h : i ≤ j),
      t i ≫ Presentation.restrictionHom h = t j) :
    ∃ z : E ⟶ (presentationLimitPresheaf P J).obj (op W), ∀ i, z ≫ leg i = t i := by
  have hn : ∀ {i j : PresentationIndex (P := P) J W} (f : i ⟶ j),
      t i ≫ Presentation.restrictionHom f.le = t j := fun {_ _} f ↦ ht f.le
  refine ⟨(eqToHom (presentationIndexCone_pt J W E t hn).symm ≫
    presentationLimitLift J W (presentationIndexCone J W E t hn)) ≫
    eqToHom (presentationLimitPresheaf_obj P J (op W)).symm, fun i ↦ ?_⟩
  simp [leg]

/-- Assemble the unique solutions on compact rational opens using the defining limit. -/
private theorem glue_presentations {κ : Type u} {U : κ → Opens ↥(spa J)}
    (s : ∀ i, E ⟶ (presentationLimitPresheaf P J).obj (op (U i))) (W : Opens ↥(spa J))
    (h : ∀ V ≤ W, IsCompact (V : Set ↥(spa J)) →
      ∃! z : E ⟶ (presentationLimitPresheaf P J).obj (op V), Agrees s z) :
    ∃! z : E ⟶ (presentationLimitPresheaf P J).obj (op W), Agrees s z := by
  let V (i : PresentationIndex (P := P) J W) := spaBasicOpen J i.pres.num i.pres.den
  let j (i : PresentationIndex (P := P) J W) : PresentationIndex (P := P) J (V i) :=
    ⟨i.pres, i.isOpen_span, le_rfl⟩
  have hh (i : PresentationIndex (P := P) J W) :=
    h (V i) i.le_open (compact_spaBasicOpen P J i.pres.den i.isOpen_span)
  choose z hz hu using fun i ↦ (show ∃ z, Agrees s z ∧
    ∀ y, Agrees s y → y = z from hh i)
  let t := fun i ↦ z i ≫ leg (j i)
  have ht {i k : PresentationIndex (P := P) J W} (hik : i ≤ k) :
      t i ≫ Presentation.restrictionHom hik = t k := by
    have hl : V k ≤ V i := fun _ hv ↦ mem_spaBasicOpen.mpr
      (rationalSubset_subset_rationalSubset_of_le J (show i.pres ≤ k.pres from hik) (mem_spaBasicOpen.mp hv))
    let m : PresentationIndex (P := P) J (V i) := ⟨k.pres, k.isOpen_span, hl⟩
    have he := hu k _ ((hz i).restrict hl)
    change (z i ≫ leg (j i)) ≫ Presentation.restrictionHom (show j i ≤ m from hik) =
      z k ≫ leg (j k)
    rw [Category.assoc, leg_refine (show j i ≤ m from hik), ← he, res, Category.assoc, leg_res]
  obtain ⟨y, hy⟩ := leg_lift t ht
  refine ⟨y, fun a Z hZ k ↦ leg_ext fun i ↦ ?_, fun w hw ↦ leg_ext fun i ↦ ?_⟩
  · let l : PresentationIndex (P := P) J W := ⟨i.pres, i.isOpen_span, i.le_open.trans hZ⟩
    have he : z l = res (i.le_open.trans k) (s a) :=
      (res_id _).symm.trans (hz l a _ le_rfl (i.le_open.trans k))
    rw [res, Category.assoc, leg_res, hy]
    change z l ≫ leg (j l) = _
    rw [he, res, res, Category.assoc, Category.assoc, leg_res, leg_res]
  · have he := hu i _ (hw.restrict i.le_open)
    rw [hy]
    change w ≫ leg i = z i ≫ leg (j i)
    rw [← he, res, Category.assoc, leg_res]

end PresentationGluing

section LocalizationFactors

open ValuationSpectrum _root_.TopologicalSpace Huber Huber.PairOfDefinition
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    {P : PairOfDefinition R} {J : Subring R}
    {E B C : CompleteSeparatedTopCommRingCat.{u}}

/-- Properties of the structure map needed below, transported to the ring underlying
the object of the presentation diagram. -/
private structure Localizes (p : P.Presentation) (B : TopCommRingCat.{u})
    (a : TopCommRingCat.of R ⟶ B) : Prop where
  hub : IsHuberRing B
  unit : IsUnit (a.val p.den)
  pb : ∀ t ∈ p.num, IsPowerBounded (a.val t * ↑unit.unit⁻¹)
  ext : ∀ {T : Type u} [CommRing T] [TopologicalSpace T] [T2Space T] (f g : B →+* T),
    Continuous f → Continuous g → f.comp a.val = g.comp a.val → f = g
  lift : ∀ {T : Type u} [CommRing T] [UniformSpace T] [IsUniformAddGroup T]
    [NonarchimedeanRing T] [CompleteSpace T] [T0Space T] (f : R →+* T),
    Continuous f → ∀ h : IsUnit (f p.den), (∀ t ∈ p.num, IsPowerBounded (f t * ↑h.unit⁻¹)) →
      ∃ g : B →+* T, Continuous g ∧ g.comp a.val = f

private def locMap (p : P.Presentation) : TopCommRingCat.of R ⟶ p.completionLocObj.obj := by
  letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  exact (⟨_, continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower⟩ :
    TopCommRingCat.of R ⟶ TopCommRingCat.of
      (UniformSpace.Completion (Localization.Away p.den))) ≫
    eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower).symm

private theorem localizes (p : P.Presentation) :
    Localizes p p.completionLocObj.obj (locMap p) := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have transport (X Y : TopCommRingCat.{u}) (e : X = Y) (a : TopCommRingCat.of R ⟶ X)
      (h : Localizes p X a) : Localizes p Y (a ≫ eqToHom e) := by subst Y; exact h
  apply transport
  have hu := isUnit_toCompletionLoc_of_dvd P p.num p.den _ p.hasDenominatorPower dvd_rfl
  refine ⟨isHuberRing_completion_locTopology P p.num p.den _ p.hasDenominatorPower, hu,
    fun t ht ↦ ?_, fun f g ↦ ?_, fun f hf h hpb ↦ ?_⟩
  · exact isPowerBounded_toCompletionLoc_mul_unit_inv P p.num p.den _ p.hasDenominatorPower
      (mul_one _).symm hu (by simpa only [mul_one, Finset.mem_coe] using ht)
  · exact completion_locTopology_ringHom_ext_of_continuous P p.num p.den _ p.hasDenominatorPower f g
  · exact (existsUnique_continuous_ringHom_completion_locTopology P p.num p.den _
      p.hasDenominatorPower hf.continuousAt h hpb).exists

private theorem loc_res {p q : P.Presentation} (h : p ≤ q) :
    (Presentation.restrictionHom h).hom.val.comp (locMap p).val = (locMap q).val := by
  suffices locMap p ≫ (Presentation.restrictionHom h).hom = locMap q from congrArg Subtype.val this
  obtain ⟨r, hr, ht⟩ := Presentation.le_def.mp h
  rw [Presentation.restrictionHom_eq h r hr ht, restrictionObjHom_eq_completionLocObjHom,
    completionLocObjHom_hom]
  unfold locMap
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc]
  congr 1
  exact Subtype.ext (restrictionRingHom_comp_toCompletionLoc P _ _ _ _ _ _ _ _ r hr ht)

/-- Projection to the factor cut out by `e`. The continuous section need not preserve one. -/
private def Factor (f : B ⟶ C) (e : B.obj) : Prop :=
  f.hom.val e = 1 ∧ ∃ g : C.obj → B.obj, Continuous g ∧
    (∀ x, g (f.hom.val x) = e * x) ∧ Function.Surjective f.hom.val

private theorem factor_of_quotient {f : B ⟶ C} {e : B.obj}
    (hf : f.hom.val e = 1) (I : Ideal B.obj) (hi : ∀ x, x ∈ I ↔ e * x = 0)
    (g : C.obj →+* B.obj ⧸ I) (hg : Continuous g)
    (hgf : g.comp f.hom.val = Ideal.Quotient.mk I) (hinj : Function.Injective g) : Factor f e := by
  let q := Ideal.Quotient.mk I
  have hs : Function.Surjective f.hom.val := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g y)
    exact ⟨x, hinj ((DFunLike.congr_fun hgf x).trans hx)⟩
  let j (y : B.obj ⧸ I) := (Ideal.Quotient.mk_surjective y).choose
  let u (y : B.obj ⧸ I) := e * j y
  have hu (x : B.obj) : u (q x) = e * x := by
    have h : q (j (q x) - x) = 0 := by
      rw [map_sub, show q (j (q x)) = q x from (Ideal.Quotient.mk_surjective _).choose_spec, sub_self]
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact (hi _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hc : Continuous u := by
    apply (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr
    rw [show u ∘ q = (e * ·) from funext hu]
    exact continuous_const.mul continuous_id
  exact ⟨hf, u ∘ g, hc.comp hg, fun x ↦
    (congrArg u (DFunLike.congr_fun hgf x)).trans (hu x), hs⟩

/-- Modulo the annihilator of the idempotent the denominator stays the same
and each new numerator becomes zero or an old numerator. -/
private theorem lift_factor {p q : P.Presentation} {e : R}
    (I : Ideal p.completionLocObj.obj)
    (hI : IsClosed (I : Set p.completionLocObj.obj))
    (hm : Ideal.Quotient.mk I ((locMap p).val e) = 1)
    (hd : q.den = p.den * e)
    (hn : ∀ t ∈ q.num, e * t = 0 ∨ ∃ y ∈ p.num, e * t = e * y) :
    ∃ g : q.completionLocObj.obj →+* p.completionLocObj.obj ⧸ I, Continuous g ∧
      g.comp (locMap q).val = (Ideal.Quotient.mk I).comp (locMap p).val := by
  let B := p.completionLocObj.obj
  have : IsHuberRing B := (localizes p).hub
  let _ := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  let _ := IsTopologicalAddGroup.rightUniformSpace (B ⧸ I)
  have : IsUniformAddGroup (B ⧸ I) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (B ⧸ I) := QuotientAddGroup.completeSpace_right _ I.toAddSubgroup
  have : T1Space (B ⧸ I) := (QuotientAddGroup.t1Space_iff (N := I.toAddSubgroup)).mpr hI
  let a := (locMap p).val
  let m := Ideal.Quotient.mk I
  let u := m.comp a
  have huc : Continuous u :=
    (QuotientRing.isOpenQuotientMap_mk I).continuous.comp (locMap p).property
  have hd' : u q.den = m (a p.den) := by
    rw [hd, map_mul, show u e = 1 from hm, mul_one, RingHom.comp_apply]
  have hv : IsUnit (u q.den) := hd'.symm ▸ ((localizes p).unit.map m)
  refine (localizes q).lift u huc hv fun t ht ↦ ?_
  have hx (x : R) : u x = u (e * x) := by rw [map_mul, show u e = 1 from hm, one_mul]
  rcases hn t ht with h | ⟨y, hy, h⟩
  · rw [hx, h, map_zero, zero_mul]
    exact isPowerBounded_zero
  rw [hx, h, ← hx]
  have hv' : hv.unit = Units.map m.toMonoidHom (localizes p).unit.unit := Units.ext hd'
  rw [hv', ← map_inv, Units.coe_map]
  change IsPowerBounded (m (a y) * m ↑(localizes p).unit.unit⁻¹)
  rw [← map_mul]
  exact ((localizes p).pb y hy).quotientMk I

/-- The restriction to the clopen factor is the projection modulo the
annihilator of the image of `e` in the completed localization. -/
private theorem make_factor {p q : P.Presentation} (h : p ≤ q)
    {e : R} (he : IsIdempotentElem e) (he' : (locMap q).val e = 1)
    (hd : q.den = p.den * e)
    (hn : ∀ t ∈ q.num, e * t = 0 ∨ ∃ y ∈ p.num, e * t = e * y) :
    Factor (Presentation.restrictionHom h) ((locMap p).val e) := by
  let f := Presentation.restrictionHom h
  have hf : f.hom.val.comp (locMap p).val = (locMap q).val := loc_res h
  let B := p.completionLocObj.obj
  let a : R →+* B := (locMap p).val
  let c := a e
  have hc : IsIdempotentElem c := he.map a
  have hfc : f.hom.val c = 1 := (DFunLike.congr_fun hf e).trans he'
  let I : Ideal B := (LinearMap.mulLeft B c).ker
  have hi (x : B) : x ∈ I ↔ c * x = 0 := Iff.rfl
  have hI : IsClosed (I : Set B) := isClosed_eq (continuous_const.mul continuous_id) continuous_const
  let m := Ideal.Quotient.mk I
  have hm : m c = 1 := by
    rw [← sub_eq_zero, ← map_one m, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hi,
      mul_sub, hc.eq, mul_one, sub_self]
  obtain ⟨g, hg, hgb⟩ := lift_factor (p := p) (q := q) I hI hm hd hn
  have hgf : g.comp f.hom.val = m := by
    apply (localizes p).ext _ _ (hg.comp f.hom.property) (QuotientRing.isOpenQuotientMap_mk I).continuous
    rw [RingHom.comp_assoc, hf, hgb]
  refine factor_of_quotient hfc I hi g hg hgf ?_
  have hif : I ≤ RingHom.ker f.hom.val := by
    intro x hx
    have h := congrArg f.hom.val ((hi x).mp hx)
    rw [map_mul, hfc, one_mul, map_zero] at h
    exact h
  let k := Ideal.Quotient.lift I f.hom.val hif
  have hkc : Continuous k :=
    (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr f.hom.property
  have hkg : k.comp g = RingHom.id _ := by
    apply (localizes q).ext _ _ (hkc.comp hg) continuous_id
    rw [RingHom.comp_assoc, hgb]
    apply RingHom.ext
    intro x
    exact DFunLike.congr_fun hf x
  exact Function.LeftInverse.injective (g := k) fun x ↦ DFunLike.congr_fun hkg x

private theorem factor_pair {D : CompleteSeparatedTopCommRingCat.{u}} {e : B.obj}
    {f : B ⟶ C} {g : B ⟶ D} (hf : Factor f (1 - e)) (hg : Factor g e) (E : CompleteSeparatedTopCommRingCat.{u}) :
    Function.Bijective (fun z : E ⟶ B ↦ (z ≫ f, z ≫ g)) := by
  obtain ⟨hf, u, hu, uf, sf⟩ := hf
  obtain ⟨hg, v, hv, vg, sg⟩ := hg
  let w := f.hom.val.prod g.hom.val
  let t (p : C.obj × D.obj) := u p.1 + v p.2
  have ht : Continuous t := (hu.comp continuous_fst).add (hv.comp continuous_snd)
  have htw : Function.LeftInverse t w := fun x ↦ by
    change u (f.hom.val x) + v (g.hom.val x) = x
    rw [uf, vg, ← add_mul, sub_add_cancel, one_mul]
  have hwt : Function.RightInverse t w := by
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := sf x
    obtain ⟨y, rfl⟩ := sg y
    have hf' : f.hom.val e = 0 := by simpa using hf
    change w (u (f.hom.val x) + v (g.hom.val y)) = _
    rw [uf, vg]
    apply Prod.ext
    · change f.hom.val _ = f.hom.val x
      rw [map_add, map_mul, hf, one_mul, map_mul, hf', zero_mul, add_zero]
    · change g.hom.val _ = g.hom.val y
      rw [map_add, map_mul, map_sub, map_one, hg, sub_self, zero_mul, zero_add, map_mul, hg, one_mul]
  constructor
  · intro x y h
    apply ConcreteCategory.hom_ext
    intro a
    exact htw.injective (Prod.ext
      (DFunLike.congr_fun (congrArg (fun k ↦ k.hom.val) (congrArg Prod.fst h)) a)
      (DFunLike.congr_fun (congrArg (fun k ↦ k.hom.val) (congrArg Prod.snd h)) a))
  · rintro ⟨x, y⟩
    let i : C.obj × D.obj →+* B.obj := RingHom.inverse w t htw hwt
    let z : E ⟶ B := ObjectProperty.homMk (⟨i.comp (x.hom.val.prod y.hom.val),
      ht.comp (x.hom.property.prodMk y.hom.property)⟩ : E.obj ⟶ B.obj)
    exact ⟨z, Prod.ext (ConcreteCategory.hom_ext _ _ fun a ↦ congrArg Prod.fst
      (hwt (x.hom.val a, y.hom.val a))) (ConcreteCategory.hom_ext _ _ fun a ↦ congrArg Prod.snd
      (hwt (x.hom.val a, y.hom.val a)))⟩

/- The extra numerator `1 - τ 1` gives an open numerator ideal in the ambient ring.
Including zero makes multiplication by a lifted cofactor preserve refinement. -/
open scoped Classical in
private def splitNum (τ : R → R) (T : Finset R) : Finset R :=
  insert 0 (insert (1 - τ 1) (T.image τ))

private theorem mem_splitNum {τ : R → R} {T : Finset R} {x : R} :
    x ∈ splitNum τ T ↔ x = 0 ∨ x = 1 - τ 1 ∨ ∃ y ∈ T, τ y = x := by
  classical
  simp only [splitNum, Finset.mem_insert, Finset.mem_image]

private theorem open_splitNum (τ : R → R) (h0 : τ 0 = 0)
    (hadd : ∀ x y, τ (x + y) = τ x + τ y) (hmul : ∀ x y, τ (x * y) = τ x * τ y)
    (T : Finset R) (hT : IsOpen (Ideal.span (T : Set R) : Set R)) :
    IsOpen (Ideal.span (splitNum τ T : Set R) : Set R) := by
  let I := Ideal.span (splitNum τ T : Set R)
  let L : Ideal R := {
    carrier := {x | τ x ∈ I}
    zero_mem' := by change τ 0 ∈ I; rw [h0]; exact I.zero_mem
    add_mem' := fun {x y} hx hy ↦ by change τ (x + y) ∈ I; rw [hadd]; exact I.add_mem hx hy
    smul_mem' := fun x y hy ↦ by
      change τ (x * y) ∈ I
      rw [hmul]
      exact I.mul_mem_left _ hy }
  have hl : Ideal.span (T : Set R) ≤ L := Ideal.span_le.mpr fun x hx ↦
    Ideal.subset_span (mem_splitNum.mpr (Or.inr (Or.inr ⟨x, hx, rfl⟩)))
  rw [IsTateRing.eq_top_of_isOpen hT] at hl
  have h : τ 1 ∈ I := hl Submodule.mem_top
  have h' : 1 - τ 1 ∈ I := Ideal.subset_span (mem_splitNum.mpr (Or.inr (Or.inl rfl)))
  have htop := (Ideal.eq_top_iff_one I).mpr (by simpa only [sub_add_cancel] using I.add_mem h' h)
  change IsOpen (I : Set R)
  rw [htop, Submodule.top_coe]
  exact isOpen_univ

private theorem split_mono {P' : PairOfDefinition R} {p q : P'.Presentation} (h : p ≤ q)
    (τ : R → R) (hmul : ∀ x y, τ (x * y) = τ x * τ y)
    {s t : P.Presentation} (sn : s.num = splitNum τ p.num) (sd : s.den = τ p.den)
    (tn : t.num = splitNum τ q.num) (td : t.den = τ q.den) : s ≤ t := by
  obtain ⟨r, hr, hn⟩ := Presentation.le_def.mp h
  refine Presentation.le_def.mpr ⟨τ r, by rw [td, hr, hmul, sd], fun x hx ↦ ?_⟩
  rw [sn, mem_splitNum] at hx
  rw [tn, mem_splitNum]
  rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
  · exact Or.inl (zero_mul _)
  · exact Or.inl (by rw [sub_mul, one_mul, ← hmul, one_mul, sub_self])
  · exact Or.inr (Or.inr ⟨_, hn y hy, hmul _ _⟩)

variable {W : Opens ↥(spa J)}
open scoped Classical

variable {e : R}

private theorem den_ne {T : Finset R} {s : R} {v : ↥(spa J)}
    (h : v ∈ spaBasicOpen J T s) : v.val.valuation s ≠ 0 := by
  have h' := ((mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp h)).2.2
  rw [← valuation_le_iff, map_zero, not_le] at h'
  exact h'.ne'

private theorem cut_le (d : R) (i : PresentationIndex (P := P) J W) :
    spaBasicOpen J (splitNum (· * d) i.pres.num) (i.pres.den * d) ≤ W ⊓ unitLocus J d := by
  intro v hv
  have hn := den_ne hv
  rw [map_mul] at hn
  have hdv := right_ne_zero_of_mul hn
  refine ⟨i.le_open ?_, mem_unitLocus.mpr hdv⟩
  have hv' := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hv)
  rw [mem_spaBasicOpen, mem_rationalSubset_iff]
  refine ⟨v.property, fun t ht ↦ ?_, ?_⟩
  · have h := hv'.2.1 (t * d) (mem_splitNum.mpr (.inr (.inr ⟨t, ht, rfl⟩)))
    rw [← valuation_le_iff, map_mul, map_mul, mul_le_mul_iff_left₀ (pos_of_ne_zero hdv)] at h
    exact (valuation_le_iff _ _ _).mp h
  · rw [← valuation_le_iff, map_zero, not_le]
    exact pos_of_ne_zero (left_ne_zero_of_mul hn)

private theorem cut_mul (hd : IsIdempotentElem e) (x y : R) : x * y * e = x * e * (y * e) := by
  rw [mul_mul_mul_comm x e, hd.eq]

/-- Restrict a presentation to the clopen where `d` is invertible. -/
private def away (d : R) (hd : IsIdempotentElem d) (i : PresentationIndex (P := P) J W) :
    PresentationIndex (P := P) J (W ⊓ unitLocus J d) := by
  have ho := open_splitNum (· * d) (zero_mul _) (fun _ _ ↦ add_mul _ _ _)
    (cut_mul hd) _ i.isOpen_span
  exact ⟨⟨_, _, hasDenominatorPower_of_isOpen_span P _ (i.pres.den * d) _ ho⟩, ho,
    cut_le d i⟩

private theorem away_mono {d : R} (hd : IsIdempotentElem d)
    {i j : PresentationIndex (P := P) J W} (h : i ≤ j) : away d hd i ≤ away d hd j :=
  split_mono (show i.pres ≤ j.pres from h) (· * d) (cut_mul hd)
    (s := (away d hd i).pres) (t := (away d hd j).pres) rfl rfl rfl rfl

private theorem le_away {d : R} (hd : IsIdempotentElem d) (i : PresentationIndex (P := P) J W) :
    i.pres ≤ (away d hd i).pres :=
  Presentation.le_def.mpr ⟨d, rfl, fun t ht ↦ mem_splitNum.mpr (.inr (.inr ⟨t, ht, rfl⟩))⟩

private theorem away_factor {d : R} (hd : IsIdempotentElem d) (i : PresentationIndex (P := P) J W) :
    Factor (Presentation.restrictionHom (le_away hd i)) ((locMap i.pres).val d) := by
  let b := (locMap (away d hd i).pres).val
  have hunit : IsUnit (b (i.pres.den * d)) := (localizes _).unit
  rw [map_mul] at hunit
  have hb := (IsIdempotentElem.iff_eq_one_of_isUnit (isUnit_of_mul_isUnit_right hunit)).mp
    (hd.map b)
  refine make_factor (le_away hd i) hd hb rfl ?_
  intro t ht
  rcases mem_splitNum.mp ht with rfl | rfl | ⟨y, hy, rfl⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inl (by rw [one_mul, mul_sub, mul_one, hd.eq, sub_self])
  · exact Or.inr ⟨y, hy, by rw [mul_comm y, ← mul_assoc, hd.eq]⟩

private theorem split_at (he : IsIdempotentElem e) (i : PresentationIndex (P := P) J W)
    (E : CompleteSeparatedTopCommRingCat.{u}) :
    Function.Bijective (fun z : E ⟶ i.pres.completionLocObj ↦
      (z ≫ Presentation.restrictionHom (le_away he.one_sub i),
       z ≫ Presentation.restrictionHom (le_away he i))) := by
  have h := away_factor he.one_sub i
  rw [map_sub, map_one] at h
  exact factor_pair h (away_factor he i) E

private theorem res_away (he : IsIdempotentElem e) (i : PresentationIndex (P := P) J W)
    (x : E ⟶ (presentationLimitPresheaf P J).obj (op W)) :
    (x ≫ leg i) ≫ Presentation.restrictionHom (le_away he i) =
      res inf_le_left x ≫ leg (away _ he i) := by
  let k := away _ he i
  let j : PresentationIndex (P := P) J W := ⟨k.pres, k.isOpen_span, k.le_open.trans inf_le_left⟩
  have h : i ≤ j := le_away he i
  change (x ≫ leg i) ≫ Presentation.restrictionHom h = _
  rw [Category.assoc, leg_refine, res, Category.assoc, leg_res]

private theorem split_inj (he : IsIdempotentElem e)
    {x y : E ⟶ (presentationLimitPresheaf P J).obj (op W)}
    (h₁ : res (inf_le_left (b := unitLocus J (1 - e))) x = res inf_le_left y)
    (h₂ : res (inf_le_left (b := unitLocus J e)) x = res inf_le_left y) : x = y := by
  refine leg_ext fun i ↦ (split_at he i E).1 (Prod.ext ?_ ?_)
  · dsimp only
    rw [res_away, res_away, h₁]
  · dsimp only
    rw [res_away, res_away, h₂]

/-- The unique maps assembled at each presentation commute with restriction,
so they define a map to the presentation limit. -/
private theorem assemble (he : IsIdempotentElem e)
    (y : E ⟶ (presentationLimitPresheaf P J).obj (op (W ⊓ unitLocus J (1 - e))))
    (z : E ⟶ (presentationLimitPresheaf P J).obj (op (W ⊓ unitLocus J e))) :
    ∃ x : E ⟶ (presentationLimitPresheaf P J).obj (op W),
      ∀ i : PresentationIndex (P := P) J W,
        (x ≫ leg i) ≫ Presentation.restrictionHom (le_away he.one_sub i) =
          y ≫ leg (away _ he.one_sub i) ∧
        (x ≫ leg i) ≫ Presentation.restrictionHom (le_away he i) =
          z ≫ leg (away _ he i) := by
  have ht (i : PresentationIndex (P := P) J W) := (split_at he i E).2
    (y ≫ leg (away _ he.one_sub i), z ≫ leg (away _ he i))
  choose t h using ht
  have ht' (i) := congrArg Prod.fst (h i)
  have ht'' (i) := congrArg Prod.snd (h i)
  dsimp only at ht' ht''
  have hn {i j : PresentationIndex (P := P) J W} (k : i ≤ j) :
      t i ≫ Presentation.restrictionHom k = t j := by
    apply (split_at he j E).1
    rw [h]
    apply Prod.ext
    · dsimp only
      have l := away_mono he.one_sub k
      have ha : Presentation.restrictionHom k ≫ Presentation.restrictionHom (le_away he.one_sub j) =
          Presentation.restrictionHom (le_away he.one_sub i) ≫ Presentation.restrictionHom l := by
        rw [Presentation.restrictionHom_comp, Presentation.restrictionHom_comp]
      rw [Category.assoc, ha, ← Category.assoc, ht', Category.assoc, leg_refine]
    · dsimp only
      have l := away_mono he k
      have ha : Presentation.restrictionHom k ≫ Presentation.restrictionHom (le_away he j) =
          Presentation.restrictionHom (le_away he i) ≫ Presentation.restrictionHom l := by
        rw [Presentation.restrictionHom_comp, Presentation.restrictionHom_comp]
      rw [Category.assoc, ha, ← Category.assoc, ht'', Category.assoc, leg_refine]
  obtain ⟨x, hx⟩ := leg_lift t hn
  exact ⟨x, fun i ↦ by rw [hx]; exact ⟨ht' i, ht'' i⟩⟩

variable {κ : Type u} {U : κ → Opens ↥(spa J)}

private theorem glue_split (he : IsIdempotentElem e)
    (s : ∀ i, E ⟶ (presentationLimitPresheaf P J).obj (op (U i)))
    (h₁ : ∃! y : E ⟶ (presentationLimitPresheaf P J).obj (op (W ⊓ unitLocus J (1 - e))), Agrees s y)
    (h₂ : ∃! z : E ⟶ (presentationLimitPresheaf P J).obj (op (W ⊓ unitLocus J e)), Agrees s z) :
    ∃! x : E ⟶ (presentationLimitPresheaf P J).obj (op W), Agrees s x := by
  obtain ⟨y, hy, uy⟩ := h₁
  obtain ⟨z, hz, uz⟩ := h₂
  obtain ⟨x, hx⟩ := assemble he y z
  have h : Agrees s x := by
    intro a V hv hu
    apply leg_ext
    intro j
    let i : PresentationIndex (P := P) J W := ⟨j.pres, j.isOpen_span, j.le_open.trans hv⟩
    apply (split_at he j E).1
    apply Prod.ext
    · dsimp only
      rw [res, Category.assoc x, leg_res]
      have h' := hy a _ (inf_le_inf hv (le_refl (unitLocus J (1 - e)))) (inf_le_left.trans hu)
      have ha := congrArg (· ≫ leg (away _ he.one_sub j)) h'
      rw [res, res, Category.assoc, Category.assoc, leg_res, leg_res] at ha
      exact (hx i).1.trans (ha.trans (by
        rw [res_away, res_res, res, Category.assoc, leg_res]))
    · dsimp only
      rw [res, Category.assoc x, leg_res]
      have h' := hz a _ (inf_le_inf hv (le_refl (unitLocus J e))) (inf_le_left.trans hu)
      have ha := congrArg (· ≫ leg (away _ he j)) h'
      rw [res, res, Category.assoc, Category.assoc, leg_res, leg_res] at ha
      exact (hx i).2.trans (ha.trans (by
        rw [res_away, res_res, res, Category.assoc, leg_res]))
  exact ⟨x, h, fun w hw ↦ split_inj he
    ((uy _ (hw.restrict _)).trans (uy _ (h.restrict _)).symm)
    ((uz _ (hw.restrict _)).trans (uz _ (h.restrict _)).symm)⟩

/-- A compact set can be separated from a fixed set by one idempotent
if each of its points can. Finite unions use the Boolean join of idempotents. -/
private theorem compact_locus {K L : Set ↥(spa J)} (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ e, IsIdempotentElem e ∧ x ∈ unitLocus J e ∧
      ∀ y ∈ L, y ∉ unitLocus J e) :
    ∃ e, IsIdempotentElem e ∧ K ⊆ unitLocus J e ∧ ∀ y ∈ L, y ∉ unitLocus J e := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · refine ⟨0, IsIdempotentElem.zero, Set.empty_subset _, fun y _ ↦ ?_⟩
    rw [mem_unitLocus, map_zero]
    exact not_not.mpr rfl
  · rintro _ _ hsub ⟨e, he, hs, ht⟩
    exact ⟨e, he, hsub.trans hs, ht⟩
  · rintro _ _ ⟨a, ha, h₁, h₂⟩ ⟨b, hb, h₃, h₄⟩
    have hd := ha.one_sub.mul hb.one_sub
    have hm (x : ↥(spa J)) : x ∈ unitLocus J (1 - (1 - a) * (1 - b)) ↔
        x ∈ unitLocus J a ∨ x ∈ unitLocus J b := by
      rw [mem_complement hd, mem_unitLocus, not_not, map_mul, mul_eq_zero,
        ← not_ne_iff, ← mem_unitLocus, mem_complement ha, not_not,
        ← not_ne_iff, ← mem_unitLocus, mem_complement hb, not_not]
    refine ⟨_, hd.one_sub, fun x hx ↦ (hm x).2 (hx.imp (fun h ↦ h₁ h) (fun h ↦ h₃ h)), ?_⟩
    exact fun y hy h' ↦ ((hm y).1 h').elim (h₂ y hy) (h₄ y hy)
  · intro x hx
    obtain ⟨d, hd, hx', h'⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((unitLocus J d).isOpen.mem_nhds hx'),
      d, hd, Set.Subset.rfl, h'⟩

/-- Points incomparable under specialization can be separated by idempotents. -/
private def Separates (J : Subring R) : Prop :=
  ∀ (V Z : Opens ↥(spa J)) (x y : ↥(spa J)), x ∈ V → x ∉ Z → y ∈ Z → y ∉ V →
    ∃ e, IsIdempotentElem e ∧ x ∈ unitLocus J e ∧ y ∉ unitLocus J e

/-- For a binary cover of a compact open, separate the two compact sets
where only one side is available. -/
private theorem refine_cover (hsep : Separates J) (hw : IsCompact (W : Set ↥(spa J)))
    (V Z : Opens ↥(spa J)) (h : ∀ x ∈ W, x ∈ V ∨ x ∈ Z) :
    ∃ e, IsIdempotentElem e ∧ W ⊓ unitLocus J (1 - e) ≤ Z ∧ W ⊓ unitLocus J e ≤ V := by
  have hxy (x : ↥(spa J)) (hx : x ∈ (W : Set _) \ Z) :
      ∃ e, IsIdempotentElem e ∧ x ∈ unitLocus J e ∧
        ∀ y ∈ (W : Set _) \ V, y ∉ unitLocus J e := by
    obtain ⟨d, hd, hy, hx'⟩ := compact_locus (L := {x}) (hw.diff V.isOpen) (by
      intro y hy
      obtain ⟨d, hd, hy', hx'⟩ := hsep Z V y x ((h y hy.1).resolve_left hy.2) hy.2
        ((h x hx.1).resolve_right hx.2) hx.2
      exact ⟨d, hd, hy', by rintro _ rfl; exact hx'⟩)
    exact ⟨_, hd.one_sub, (mem_complement hd).2 (hx' x rfl), fun y h' h'' ↦
      (mem_complement hd).1 h'' (hy h')⟩
  obtain ⟨d, hd, hx, hy⟩ := compact_locus (hw.diff Z.isOpen) hxy
  exact ⟨d, hd, fun x h' ↦ Classical.byContradiction fun hn ↦
    (mem_complement hd).1 h'.2 (hx ⟨h'.1, hn⟩), fun y h' ↦
    Classical.byContradiction fun hn ↦ hy y ⟨h'.1, hn⟩ h'.2⟩

private theorem glue_compact (hsep : Separates J)
    (s : ∀ i, E ⟶ (presentationLimitPresheaf P J).obj (op (U i))) [Nonempty κ]
    (hs : ∀ i j V (h : V ≤ U i) (k : V ≤ U j), res h (s i) = res k (s j))
    (W : Opens ↥(spa J)) (hw : IsCompact (W : Set ↥(spa J))) (hc : ∀ x ∈ W, ∃ i, x ∈ U i) :
    ∃! z : E ⟶ (presentationLimitPresheaf P J).obj (op W), Agrees s z := by
  have single (V : Opens ↥(spa J)) (i : κ) (hi : V ≤ U i) :
      ∃! z : E ⟶ (presentationLimitPresheaf P J).obj (op V), Agrees s z := by
    refine ⟨res hi (s i), fun j Z h k ↦ (res_res hi h _).trans (hs i j Z _ k), fun z hz ↦ ?_⟩
    exact (res_id z).symm.trans (hz i V le_rfl hi)
  obtain ⟨t, ht⟩ := hw.elim_finite_subcover (fun i ↦ (U i : Set ↥(spa J)))
    (fun i ↦ (U i).isOpen) (fun x hx ↦ Set.mem_iUnion.mpr (hc x hx))
  clear hc
  induction t using Finset.induction_on generalizing W with
  | empty =>
    refine single W (Classical.arbitrary κ) fun x hx ↦ ?_
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact (Finset.notMem_empty i hi).elim
  | @insert i t _ ih =>
    let Z := ⨆ j ∈ t, U j
    have hz (x : ↥(spa J)) : x ∈ Z ↔ ∃ j, ∃ _ : j ∈ t, x ∈ U j := by
      simp only [Z, Opens.mem_iSup]
    obtain ⟨d, hd, hl, hr⟩ := refine_cover hsep hw (U i) Z (by
      intro x hx
      obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp (ht hx)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl hj'
      · exact Or.inr ((hz x).2 ⟨j, hj, hj'⟩))
    apply glue_split hd s _ (single _ i hr)
    refine ih _ ?_ (fun x hx ↦ Set.mem_iUnion₂.mpr ((hz x).1 (hl hx)))
    have he : (↑(W ⊓ unitLocus J (1 - d)) : Set ↥(spa J)) = (W : Set _) \ unitLocus J d := by
      ext x
      exact and_congr_right' (mem_complement hd)
    rw [he]
    exact hw.diff (unitLocus J d).isOpen

private theorem sheaf_of_separates (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) (hsep : Separates J) :
    Presheaf.IsSheaf (_root_.Opens.grothendieckTopology ↥(spa J))
      (presentationLimitPresheaf P J) := by
  intro E W S hS
  obtain ⟨ι, U, π, rfl⟩ := S.exists_eq_ofArrows
  have hc (x) (hx : x ∈ W) : ∃ i, x ∈ U i := by
    obtain ⟨V, a, ⟨_, b, _, ⟨i⟩, _⟩, hxV⟩ := hS x hx
    exact ⟨i, b.le hxV⟩
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff]
  intro s hs
  change ∀ i, E ⟶ (presentationLimitPresheaf P J).obj (op (U i)) at s
  have hs' : ∀ i j V (h : V ≤ U i) (k : V ≤ U j), res h (s i) = res k (s j) :=
    fun i j V h k ↦ hs i j V (homOfLE h) (homOfLE k) (Subsingleton.elim _ _)
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hw : W = ⊥ := eq_bot_iff.mpr fun x hx ↦ he.false (hc x hx).choose |>.elim
    subst W
    obtain ⟨z, _, hu⟩ := empty_section (E := E) hJ hP
    exact ⟨z, fun i ↦ he.false i |>.elim, fun y _ ↦ hu y trivial⟩
  | inr he =>
    obtain ⟨z, hz, hu⟩ := glue_presentations s W fun V hV hw ↦
      glue_compact hsep s hs' V hw (fun x hx ↦ hc x (hV hx))
    have ha (i) : π i = homOfLE (π i).le := Subsingleton.elim _ _
    refine ⟨z, fun i ↦ ?_, fun y hy ↦ hu y fun i V h k ↦ ?_⟩
    · change z ≫ (presentationLimitPresheaf P J).map (π i).op = _
      rw [ha i]
      exact (hz i _ (π i).le le_rfl).trans (res_id (s i))
    · have hres : res (π i).le y = s i := by
        unfold res
        rw [← ha i]
        exact hy i
      rw [← hres, res_res]

end LocalizationFactors

end ProductGluing

section

open ValuationSpectrum _root_.TopologicalSpace ProductGluing

/-- On any coordinate factor where the first tuple is dominated by the second,
the pointwise quotient, extended by zero, belongs to the unit ball. -/
private theorem valuation_le_on_factor (a b e : Q.obj.test.carrier)
    (h : ∀ i, ‖Q.coord i (e * a)‖ ≤ ‖Q.coord i (e * b)‖)
    (x : ↥(spa Q.obj.test.plus)) (hx : x ∈ unitLocus Q.obj.test.plus e) :
    x.val.valuation a ≤ x.val.valuation b := by
  have hle (i : ι) : ‖Q.coord i (e * a) / Q.coord i (e * b)‖ ≤ 1 := by
    by_cases hb : Q.coord i (e * b) = 0
    · rw [hb, div_zero, norm_zero]
      exact zero_le_one
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hb), one_mul]
    exact h i
  obtain ⟨c, hc⟩ := exists_tuple Q (fun i ↦ Q.coord i (e * a) / Q.coord i (e * b)) ⟨1, hle⟩
  have hc' : c ∈ Q.obj.test.plus := (Q.plus _).2 fun i ↦ by
    show ‖Q.coord i c‖ ≤ 1
    rw [hc]
    exact hle i
  have he : c * (e * b) = e * a := by
    refine ext_coord Q fun i ↦ ?_
    rw [map_mul, hc]
    by_cases hb : Q.coord i (e * b) = 0
    · have hh := h i
      rw [hb, norm_zero, norm_le_zero_iff] at hh
      rw [hb, mul_zero, hh]
    exact div_mul_cancel₀ _ hb
  have hv := valuation_le_one_of_mem_spa x.property hc'
  have h' : x.val.valuation (e * a) ≤ x.val.valuation (e * b) := by
    rw [← he, map_mul]
    exact mul_le_of_le_one_left zero_le hv
  rwa [map_mul, map_mul, mul_le_mul_iff_right₀ (pos_of_ne_zero (mem_unitLocus.mp hx))] at h'

/-- A basic open distinguishing two points gives a strict inequality at the
excluded point. If the denominator vanishes there, use a power of the Tate unit. -/
private theorem crossing {x y : ↥(spa Q.obj.test.plus)}
    (U : Opens ↥(spa Q.obj.test.plus)) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ a b, x.val.valuation a ≤ x.val.valuation b ∧ 0 < x.val.valuation b ∧
      y.val.valuation b < y.val.valuation a := by
  by_contra! hn
  have hs : y ⤳ x := by
    apply (subtype_specializes_iff y x).mpr
    refine specializes_of_forall_mem_basicOpen fun a b hab ↦ ?_
    obtain ⟨hle, hne⟩ := (mem_basicOpen_iff_valuation a b x.val).mp hab
    have hb := pos_iff_ne_zero.mpr hne
    refine (mem_basicOpen_iff_valuation a b y.val).mpr ⟨hn a b hle hb, fun hz ↦ ?_⟩
    have ht := tower_isPseudoUniformizer Q
    have hc := (isContinuous_def _).mp ((mem_spa_iff _ _).mp x.property).1
    obtain ⟨n, hn'⟩ := (ht.isTopologicallyNilpotent.eventually
      ((Valuation.isContinuous_def.mp hc b).mem_nhds
        (by rw [Set.mem_ofPred_eq, map_zero]; exact hb))).exists
    have h := hn (Q.obj.pt.coord 1 ^ n) b (le_of_lt hn') hb
    rw [hz] at h
    exact ((ht.isUnit.pow n).map y.val.valuation).ne_zero (le_antisymm h zero_le)
  exact hy (hs.mem_open U.isOpen hx)

/-- Cross-multiplying the distinguishing inequalities gives a pair of tuples
ordered strictly in opposite directions at the two points. The coordinatewise
comparison of their norms defines the separating idempotent. -/
private theorem separates : Separates Q.obj.test.plus := by
  intro U V x y hx hx' hy hy'
  obtain ⟨a, b, ha, hb, ha'⟩ := crossing Q U hx hy'
  obtain ⟨c, d, hc, hd, hc'⟩ := crossing Q V hy hx'
  let f := a * d
  let g := b * c
  obtain ⟨e, he⟩ := exists_tuple Q (fun i ↦ if ‖Q.coord i f‖ ≤ ‖Q.coord i g‖ then 1 else 0)
    ⟨1, fun i ↦ by split <;> simp only [norm_one, norm_zero, le_refl, zero_le_one]⟩
  have hi : IsIdempotentElem e := by
    refine ext_coord Q fun i ↦ ?_
    rw [map_mul, he]
    split <;> simp only [one_mul, zero_mul]
  refine ⟨e, hi, ?_, ?_⟩
  · by_contra h
    have h' := valuation_le_on_factor Q g f (1 - e) (fun i ↦ by
      rw [map_mul _ (1 - e) g, map_mul _ (1 - e) f, map_sub, map_one, he]
      split
      · rw [sub_self, zero_mul, zero_mul]
      · rw [sub_zero, one_mul, one_mul]
        exact le_of_not_ge (by assumption)) x ((mem_complement hi).2 h)
    simp only [f, g, map_mul] at h'
    exact (mul_lt_mul_of_pos_left hc' hb).not_ge (h'.trans (mul_le_mul_of_nonneg_right ha zero_le))
  · intro h
    have h' := valuation_le_on_factor Q f g e (fun i ↦ by
      rw [map_mul _ e f, map_mul _ e g, he]
      split
      · rwa [one_mul, one_mul]
      · rw [zero_mul, zero_mul]) y h
    simp only [f, g, map_mul] at h'
    exact (mul_lt_mul_of_pos_right ha' hd).not_ge (h'.trans (mul_le_mul_of_nonneg_left hc zero_le))

end

/-- Paper: Complete IV.1.5.1, p. 389. Sheafiness of Q with its unit ball.
The paper applies Buzzard–Verberkmoes [BV, Theorem 7] in the generality of
Kedlaya–Liu [KL, Theorem 2.8.10] to the preceding stable uniformity. -/
theorem sheafy : IsSheafyWithIntegralElements Q.obj.test.plus := by
  have hJ : Huber.IsRingOfIntegralElements Q.obj.test.plus :=
    ⟨Q.obj.test.isOpen_plus, Q.obj.test.isIntegrallyClosedIn_plus, Q.obj.test.le_powerBounded⟩
  exact ⟨hJ, fun _ hP ↦ ProductGluing.sheaf_of_separates hJ hP (separates Q)⟩

/-- Paper: Complete IV.1.5.1, p. 389. For an arbitrary horizontal family
the actual tower on Q factors through (IV.1.1.4.1). -/
theorem horizontal (h : ∀ i, IsHorizontal (z i)) :
    Nonempty (horizontalTestObj M ⟶ Q.obj) := by
  let X := horizontalTestObj M
  have hS : Huber.IsPseudoUniformizer (S.pt.coord 1) :=
    Huber.isPseudoUniformizer_iff.2 ⟨Q.unit, S.pt.isTopologicallyNilpotent 1⟩
  choose τ hτ using fun i ↦
    (horizontal_factors_through_horizontalTest M S hS Q.pos Q.lt (z i) (h i)).2.exists
  let r (i : ι) : X.test.carrier →+* (z i).CompletedResidueField := (τ i).toRingHom
  have hr (i : ι) (n : ℕ+) : r i (X.pt.coord n) = Q.coord i (Q.obj.pt.coord n) := by
    rw [← eval_tower_coord Q, Q.coord_eval]
    exact (congrArg (fun p ↦ p.coord n) (hτ i)).trans
      (RingHom.congr_fun ((z i).residueFieldTestHom_toRingHom Q.pos Q.lt) _)
  have hrnorm (i : ι) : ‖r i (X.pt.coord 1)‖ = ρ := (congrArg norm (hr i 1)).trans
    (norm_coord_h Q i)
  have hunit : IsUnit (X.pt.coord 1) := by
    show IsUnit ((horizontalPoint M).coord 1)
    rw [horizontalPoint_coord, horizontalCoordSeries_one]
    refine isUnit_iff_ne_zero.2 ((map_ne_zero_iff (HorizontalField.ofPowerSeries H) ?_).2
      PowerSeries.X_ne_zero)
    exact (HorizontalField.toLaurentSeries H).symm.injective.comp HahnSeries.ofPowerSeries_injective
  have hrplus (i : ι) (a : X.test.carrier) (ha : a ∈ X.test.plus) : ‖r i a‖ ≤ 1 :=
    (τ i).map_mem_plus a ha
  have hbound (a : X.test.carrier) : ∃ D : ℝ, ∀ i, ‖r i a‖ ≤ D := by
    obtain ⟨n, hn⟩ := evaluation_bound hunit a
    refine ⟨(ρ ^ n)⁻¹, fun i ↦ ?_⟩
    have hle := hrplus i _ hn
    rw [map_mul, map_pow, norm_mul, norm_pow, hrnorm] at hle
    rwa [← one_div, le_div_iff₀ (pow_pos Q.pos n), mul_comm]
  choose f hf using fun a ↦ exists_tuple Q (fun i ↦ r i a) (hbound a)
  let φ : X.test.carrier →+* Q.obj.test.carrier :=
    { toFun := f
      map_zero' := ext_coord Q fun i ↦ by rw [hf, map_zero, map_zero]
      map_one' := ext_coord Q fun i ↦ by rw [hf, map_one, map_one]
      map_add' := fun a b ↦ ext_coord Q fun i ↦ by simp only [hf, map_add]
      map_mul' := fun a b ↦ ext_coord Q fun i ↦ by simp only [hf, map_mul] }
  have hφ (i : ι) (a : X.test.carrier) : Q.coord i (φ a) = r i a := hf a i
  let ψ : X.test ⟶ Q.obj.test :=
    { toRingHom := φ
      continuous_toRingHom := continuous_of_pow_mul_basis X.test.isOpen_plus hunit φ (by
        intro U hU
        obtain ⟨ε, hε, hsub⟩ := (Q.topology U).1 hU
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε Q.lt
        refine ⟨n, fun a ha ↦ hsub fun i ↦ ?_⟩
        show ‖Q.coord i (φ (X.pt.coord 1 ^ n * a))‖ < ε
        rw [hφ, map_mul, map_pow, norm_mul, norm_pow, hrnorm]
        exact (mul_le_of_le_one_right (pow_nonneg Q.pos.le n) (hrplus i a ha)).trans_lt hn)
      map_mem_plus := fun a ha ↦ (Q.plus _).2 fun i ↦ by
        show ‖Q.coord i (φ a)‖ ≤ 1
        rw [hφ]
        exact hrplus i a ha
      commutes := RingHom.ext fun a ↦ ext_coord Q fun i ↦ by
        rw [RingHom.comp_apply, hφ]
        exact (RingHom.congr_fun (τ i).commutes a).trans
          (RingHom.congr_fun (Q.proj i).hom.commutes a).symm }
  exact ⟨⟨ψ, PuncturedTowerPoint.ext (funext fun n ↦ ext_coord Q fun i ↦
    (hφ i (X.pt.coord n)).trans (hr i n))⟩⟩

end PointProduct

end Masullo.PartIV.Chapter1
