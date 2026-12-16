module

public import TauCeti.Topology.Algebra.Group.Profinite.Completion
import Masullo.PartIV.Chapter1.ScalarGlobalCFTCompletion_Imports

/-! Continuous finite quotients in Complete §IV.1.9.1.
For discrete groups we retain Mathlib's `ProfiniteGrp.ProfiniteCompletion.completion`
as in §IV.1.2. The groups with their own topologies use `Hat`. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.ScalarGlobalCFT

universe u v

variable (M : Type u) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

local notation "Index" => { N : OpenNormalSubgroup M // N.toSubgroup.FiniteIndex }

/-- Paper: Complete IV.1.9.1, p. 402. Simultaneous reduction into all continuous
finite quotients of a topological group. -/
@[expose] def reductions : M →* (∀ N : Index, M ⧸ N.val.toSubgroup) :=
  MonoidHom.pi fun N ↦ QuotientGroup.mk' N.val.toSubgroup

/-- Paper: Complete IV.1.9.1, p. 402. The profinite completion, realized as the
closure of the diagonal in the product of the discrete finite quotients.
Compatibility under refinement characterizes this closed subgroup below. -/
@[expose] def Hat : Type u := ↥(reductions M).range.topologicalClosure

instance instGroupHat : Group (Hat M) :=
  inferInstanceAs (Group ↥(reductions M).range.topologicalClosure)

instance instTopologyHat : TopologicalSpace (Hat M) :=
  inferInstanceAs (TopologicalSpace ↥(reductions M).range.topologicalClosure)

instance instTopologicalGroupHat : IsTopologicalGroup (Hat M) :=
  inferInstanceAs (IsTopologicalGroup ↥(reductions M).range.topologicalClosure)

section

private theorem quotient_discrete (N : Index) : DiscreteTopology (M ⧸ N.val.toSubgroup) :=
  QuotientGroup.discreteTopology N.val.toOpenSubgroup.isOpen'

private theorem exists_refinement (s : Finset Index) :
    ∃ L : Index, ∀ N ∈ s, L.val.toSubgroup ≤ N.val.toSubgroup := by
  let A : s → Subgroup M := fun N ↦ N.val.val.toSubgroup
  have hnormal : (⨅ N, A N).Normal := Subgroup.normal_iInf_normal fun N ↦ N.val.val.isNormal'
  have hopen : IsOpen ((⨅ N, A N : Subgroup M) : Set M) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun N ↦ N.val.val.toOpenSubgroup.isOpen'
  have hfinite : (⨅ N, A N).FiniteIndex := Subgroup.finiteIndex_iInf fun N ↦ N.val.property
  let L : OpenNormalSubgroup M := {
    toSubgroup := ⨅ N, A N
    isOpen' := hopen
    isNormal' := hnormal
  }
  exact ⟨⟨L, hfinite⟩, fun N hN ↦ iInf_le A ⟨N, hN⟩⟩

end

/-- The closure model is exactly the inverse limit under maps of finite quotients. -/
theorem mem_hat_iff (x : ∀ N : Index, M ⧸ N.val.toSubgroup) :
    x ∈ (reductions M).range.topologicalClosure ↔
      ∀ (N L : Index) (h : N.val.toSubgroup ≤ L.val.toSubgroup),
        QuotientGroup.map N.val.toSubgroup L.val.toSubgroup (MonoidHom.id M) h (x N) = x L := by
  constructor
  · intro hx N L h
    let := quotient_discrete M N
    let := quotient_discrete M L
    let q := QuotientGroup.map N.val.toSubgroup L.val.toSubgroup (MonoidHom.id M) h
    have hclosed : IsClosed {y : ∀ K : Index, M ⧸ K.val.toSubgroup | q (y N) = y L} :=
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply N))
        (continuous_apply L)
    refine closure_minimal ?_ hclosed hx
    rintro _ ⟨m, rfl⟩
    rfl
  · intro hx
    refine mem_closure_iff.mpr fun U hU hxU ↦ ?_
    obtain ⟨s, V, hxV, hVU⟩ := isOpen_pi_iff.mp hU x hxU
    obtain ⟨L, hL⟩ := exists_refinement M s
    obtain ⟨m, hm⟩ := QuotientGroup.mk'_surjective L.val.toSubgroup (x L)
    refine ⟨reductions M m, hVU (Set.mem_pi.mpr fun N hN ↦ ?_), ⟨m, rfl⟩⟩
    let q := QuotientGroup.map L.val.toSubgroup N.val.toSubgroup (MonoidHom.id M) (hL N hN)
    have heq : reductions M m N = x N := (congrArg q hm).trans (hx L N (hL N hN))
    exact heq.symm ▸ (hxV N hN).2

/-- The inverse limit is compact. -/
theorem hat_compact : CompactSpace (Hat M) := by
  have (N : Index) : CompactSpace (M ⧸ N.val.toSubgroup) :=
    let : N.val.toSubgroup.FiniteIndex := N.property
    Finite.compactSpace
  exact isCompact_iff_compactSpace.mp (reductions M).range.isClosed_topologicalClosure.isCompact

/-- The inverse limit is Hausdorff. -/
theorem hat_t2 : T2Space (Hat M) := by
  let (N : Index) := quotient_discrete M N
  exact inferInstanceAs (T2Space ↥(reductions M).range.topologicalClosure)

/-- The inverse limit is totally disconnected. -/
theorem hat_totallyDisconnected : TotallyDisconnectedSpace (Hat M) := by
  let (N : Index) := quotient_discrete M N
  exact inferInstanceAs (TotallyDisconnectedSpace ↥(reductions M).range.topologicalClosure)

attribute [instance] hat_compact hat_t2 hat_totallyDisconnected

/-- The canonical homomorphism to the completion. -/
@[expose] def eta : M →* Hat M :=
  (reductions M).codRestrict (reductions M).range.topologicalClosure
    (fun x ↦ subset_closure ⟨x, rfl⟩)

/-- Reduction to every finite continuous quotient is continuous. -/
theorem continuous_eta : Continuous (eta M) := by
  have h : Continuous (reductions M) := continuous_pi fun _ ↦ QuotientGroup.continuous_mk
  exact h.subtype_mk _

/-- The canonical homomorphism has dense range. -/
theorem denseRange_eta : DenseRange (eta M) := by
  refine Subtype.dense_iff.mpr (closure_mono ?_)
  rintro _ ⟨m, rfl⟩
  exact ⟨eta M m, ⟨m, rfl⟩, rfl⟩

variable {M} {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]

section

private def pullbackIndex (f : M →ₜ* P) (U : OpenNormalSubgroup P) : Index :=
  ⟨U.comap f.toMonoidHom f.continuous_toFun, by
    let : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    rw [OpenNormalSubgroup.toSubgroup_comap]
    infer_instance⟩

private def liftCoordinate (f : M →ₜ* P) (U : OpenNormalSubgroup (ProfiniteGrp.of P)) :
    Hat M →ₜ* (ProfiniteGrp.diagram (ProfiniteGrp.of P)).obj U := by
  let N := pullbackIndex f U
  let q : (M ⧸ N.val.toSubgroup) →* (ProfiniteGrp.diagram (ProfiniteGrp.of P)).obj U :=
    QuotientGroup.map _ U.toSubgroup f.toMonoidHom fun _ h ↦ h
  refine { toFun := fun x ↦ q (x.val N)
           map_one' := q.map_one
           map_mul' := fun x y ↦ q.map_mul (x.val N) (y.val N)
           continuous_toFun := ?_ }
  let := quotient_discrete M N
  exact (continuous_of_discreteTopology (f := q)).comp
    ((continuous_apply N).comp continuous_subtypeVal)

end

/-- Extension property for continuous maps into profinite groups. -/
theorem existsUnique_lift (f : M →ₜ* P) :
    ∃! g : Hat M →ₜ* P, ∀ x, g (eta M x) = f x := by
  let D := ProfiniteGrp.diagram (ProfiniteGrp.of P)
  -- Compatibility on the dense image of `eta` gives compatibility on all of `Hat M`.
  have compatible (x : Hat M) : (fun U ↦ liftCoordinate f U x) ∈ ProfiniteGrp.limitConePtAux D := by
    intro U V h
    have hc := (D.map h).hom.continuous_toFun.comp (liftCoordinate f U).continuous_toFun
    exact congrFun ((denseRange_eta M).equalizer hc (liftCoordinate f V).continuous_toFun
      (funext fun _ ↦ rfl)) x
  let toLimit : Hat M →ₜ* ProfiniteGrp.limit D := {
    toFun x := ⟨fun U ↦ liftCoordinate f U x, compatible x⟩
    map_one' := ProfiniteGrp.limit_ext D _ _ fun U ↦ map_one (liftCoordinate f U)
    map_mul' x y := ProfiniteGrp.limit_ext D _ _ fun U ↦ map_mul (liftCoordinate f U) x y
    continuous_toFun :=
      (continuous_pi fun U ↦ (liftCoordinate f U).continuous_toFun).subtype_mk compatible
  }
  let e := ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor (ProfiniteGrp.of P)
  let g : Hat M →ₜ* P := e.symm.toContinuousMonoidHom.comp toLimit
  have hg (x : M) : g (eta M x) = f x := e.symm_apply_apply (f x)
  refine ⟨g, hg, fun k hk ↦ ContinuousMonoidHom.ext fun x ↦ ?_⟩
  exact congrFun ((denseRange_eta M).equalizer k.continuous_toFun g.continuous_toFun
    (funext fun m ↦ (hk m).trans (hg m).symm)) x

/-- The extension of a continuous homomorphism into a profinite group. -/
def lift (f : M →ₜ* P) : Hat M →ₜ* P := (existsUnique_lift f).exists.choose

/-- Evaluation of the extended homomorphism on the original group. -/
theorem lift_eta (f : M →ₜ* P) (x : M) : lift f (eta M x) = f x :=
  (existsUnique_lift f).exists.choose_spec x

/-- Sanity witness for the simultaneous reductions, completion, and universal
property. The sign of minus one survives completion and extension. -/
theorem completion_nonvacuous :
    reductions ℤˣ (-1) ≠ 1 ∧ eta ℤˣ (-1) ≠ 1 ∧
      lift (ContinuousMonoidHom.id ℤˣ) (eta ℤˣ (-1)) = -1 := by
  let N : {N : OpenNormalSubgroup ℤˣ // N.toSubgroup.FiniteIndex} :=
    ⟨⊥, by
      rw [OpenNormalSubgroup.toSubgroup_bot, Subgroup.finiteIndex_bot_iff]
      infer_instance⟩
  have hred : reductions ℤˣ (-1) ≠ 1 := by
    intro h
    have hN : ((-1 : ℤˣ) : ℤˣ ⧸ N.val.toSubgroup) = 1 := congrFun h N
    have hm : (-1 : ℤˣ) ∈ N.val.toSubgroup := (QuotientGroup.eq_one_iff _).mp hN
    have heq : (-1 : ℤˣ) = 1 := OpenNormalSubgroup.mem_bot.mp hm
    exact (by decide : (-1 : ℤ) ≠ 1) (congrArg Units.val heq)
  refine ⟨hred, ?_, lift_eta (ContinuousMonoidHom.id ℤˣ) (-1)⟩
  intro h
  exact hred (congrArg (fun x : Hat ℤˣ ↦ x.val) h)

end Masullo.PartIV.Chapter1.ScalarGlobalCFT
