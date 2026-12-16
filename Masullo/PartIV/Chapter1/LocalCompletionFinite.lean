module

public import Masullo.PartIV.Chapter1.LocalCompletionComparison
import Masullo.PartIV.Chapter1.LocalCompletionFinite_Imports

/-! Complete IV.1.6 (2026-12-13), finite changes of the coefficient field (p. 394). -/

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
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)

namespace FiniteChange

variable (A : ClosureData D)
variable (L : IntermediateField (D.w.w.adicCompletion H) (AlgebraicClosure (D.w.w.adicCompletion H)))
variable (l : IntermediateField (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H))
    (AlgebraicClosure (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H))))

/-- Paper: Complete IV.1.6.4, p. 394. Identify the residue subfield of
an embedded extension K′ inside the chosen algebraic closure of k. -/
@[expose] def ResidueOf : Prop :=
  ∀ y : AlgebraicClosure k, y ∈ l ↔
    ∃ (x : L) (z : normedFieldPlus A.C), A.emb x.val = z ∧ A.red z = y

section

private theorem embedding_algebraMap (t : K) :
    A.emb ((algebraMap K L t : L) : AlgebraicClosure K) = A.inc t := by
  rw [IntermediateField.coe_algebraMap_apply]
  exact RingHom.congr_fun A.extendsK t

private theorem integers_coe (t : V) : (A.integers t : A.C) = A.inc (t : K) :=
  RingHom.congr_fun A.over t

private theorem residueLifts_independent {ι : Type*} [Fintype ι]
    (x : ι → L) (z : ι → normedFieldPlus A.C)
    (hx : ∀ i, A.emb (x i : AlgebraicClosure K) = z i)
    (hz : LinearIndependent k (fun i ↦ A.red (z i))) : LinearIndependent K x := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun b hsum i ↦ ?_
  by_contra hi
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖A.inc (b j)‖)
    ⟨i, Finset.mem_univ i⟩
  have hpos : 0 < ‖A.inc (b m)‖ :=
    (norm_pos_iff.mpr (fun h ↦ hi (A.inc.injective (h.trans A.inc.map_zero.symm)))).trans_le
      (hm i (Finset.mem_univ i))
  have hm0 : b m ≠ 0 := fun h ↦ by
    rw [h, map_zero, norm_zero] at hpos
    exact (lt_irrefl 0) hpos
  let a (j : ι) : V := ⟨b j / b m, (A.bounded _).mp (by
    rw [map_div₀, norm_div]
    exact (div_le_one hpos).mpr (hm j (Finset.mem_univ j)))⟩
  have hnormalized : ∑ j, (b j / b m) • x j = 0 := by
    simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hsum, smul_zero]
  have hlift : ∑ j, A.integers (a j) * z j = 0 := by
    apply (normedFieldPlus A.C).subtype_injective
    have h := congrArg (A.emb.comp L.val.toRingHom) hnormalized
    simp only [map_sum, map_mul, map_zero, Algebra.smul_def, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, IntermediateField.coe_val,
      embedding_algebraMap, hx] at h
    simpa only [map_sum, map_mul, map_zero, Subring.subtype_apply, integers_coe] using h
  have ha : ∀ t : V, A.red (A.integers t) = algebraMap k (AlgebraicClosure k)
      (IsLocalRing.residue V t) := RingHom.congr_fun A.residue
  have hred : ∑ j, (IsLocalRing.residue V (a j)) • A.red (z j) = 0 := by
    simpa only [map_sum, map_mul, map_zero, ha, Algebra.smul_def] using
      congrArg A.red hlift
  have ham : a m = 1 := Subtype.ext (div_self hm0)
  have hzero := Fintype.linearIndependent_iff.mp hz _ hred m
  rw [ham, map_one] at hzero
  exact one_ne_zero hzero

private theorem residueCandidate : ∃ l : IntermediateField k (AlgebraicClosure k),
    ResidueOf A L l := by
  let j := A.emb.comp L.val.toRingHom
  let s := (normedFieldPlus A.C).comap j
  let lift := (j.comp s.subtype).codRestrict (normedFieldPlus A.C) (fun x ↦ x.property)
  let r := A.red.comp lift
  have hr (y : AlgebraicClosure k) : y ∈ r.range ↔
      ∃ (x : L) (z : normedFieldPlus A.C), A.emb x.val = z ∧ A.red z = y := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, lift x, rfl, hx⟩
    · rintro ⟨x, z, hx, hy⟩
      have hx' : j x ∈ normedFieldPlus A.C := hx.symm ▸ z.property
      exact ⟨⟨x, hx'⟩, (congrArg A.red (Subtype.ext hx)).trans hy⟩
  refine ⟨{ toSubsemiring := r.range.toSubsemiring
            algebraMap_mem' := ?_
            inv_mem' := ?_ }, hr⟩
  · intro y
    obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective (R := V) y
    exact (hr _).mpr ⟨algebraMap K L (t : K), A.integers t,
      (embedding_algebraMap A L _).trans (integers_coe A t).symm,
      (RingHom.congr_fun A.residue t).trans (congrArg (algebraMap k (AlgebraicClosure k)) ht)⟩
  · intro y hy
    by_cases hy0 : y = 0
    · rw [hy0, inv_zero]
      exact r.range.zero_mem
    obtain ⟨x, z, hx, hz⟩ := (hr y).mp hy
    have hnorm : ‖(z : A.C)‖ = 1 :=
      le_antisymm z.property (le_of_not_gt (fun h ↦ hy0 (hz.symm.trans ((A.kernel z).mpr h))))
    have hw_norm : ‖(z : A.C)⁻¹‖ ≤ 1 := by rw [norm_inv, hnorm, inv_one]
    let w : normedFieldPlus A.C := ⟨(z : A.C)⁻¹, hw_norm⟩
    have hzw : z * w = 1 := Subtype.ext <|
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero))
    have hw : A.red w = y⁻¹ := by
      apply (mul_eq_one_iff_eq_inv₀ hy0).mp
      rw [← hz, ← map_mul, mul_comm w z, hzw, map_one]
    exact (hr _).mpr ⟨x⁻¹, w, by rw [IntermediateField.coe_inv, map_inv₀, hx], hw⟩

end

/-- A finite embedded extension has a unique finite residue subfield under reduction. -/
theorem residue_exists [FiniteDimensional K L] :
    ∃! l : IntermediateField k (AlgebraicClosure k), FiniteDimensional k l ∧
      ResidueOf A L l := by
  classical
  obtain ⟨l, hl⟩ := residueCandidate A L
  refine ⟨l, ⟨?_, hl⟩, fun l' hl' ↦ IntermediateField.ext fun y ↦
    (hl'.2 y).trans (hl y).symm⟩
  have : Module.Free k l := Module.Free.of_divisionRing k l
  apply Module.finite_of_rank_lt_nat (n := Module.finrank K L + 1)
  by_contra! h
  obtain ⟨y, hy⟩ := exists_linearIndependent_of_le_rank h
  have hy' : LinearIndependent k (fun i ↦ (y i : AlgebraicClosure k)) :=
    hy.map' l.val.toLinearMap (LinearMap.ker_eq_bot.mpr l.val.injective)
  have lifts (i) := (hl (y i)).mp (y i).property
  choose x z hx hz using lifts
  have hz' : LinearIndependent k (fun i ↦ A.red (z i)) := by
    simpa only [hz] using hy'
  have hcard := (residueLifts_independent A L x z hx hz').fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

/-- Paper: Complete IV.1.6.4, p. 394. The generic puncture for K′,
using the induced valuation and its full ring of integers. E stays fixed. -/
@[expose] def upstairs : Presentation D :=
  let j := A.emb.comp L.val.toRingHom
  ⟨{ R := L, topology := TopologicalSpace.induced j inferInstance,
     plus := (normedFieldPlus A.C).comap j,
     ι := (algebraMap K L).comp (generic D).ι }, ⊤⟩

/-- Paper: Complete IV.1.6.4, p. 394. The special puncture for k′. -/
@[expose] def residueUpstairs : Presentation D :=
  ⟨{ R := l, topology := ⊥, plus := ⊤, ι := (algebraMap k l).comp (special D).ι }, ⊤⟩

/-- The generic inclusion and its lift to the chosen geometric point. -/
theorem generic_maps :
    ∃ (i : Map (upstairs A L) (Zη D)) (j : Map (ZC A) (upstairs A L)),
      i.coeff.hom = algebraMap K L ∧ j.coeff.hom = A.emb.comp L.val.toRingHom := by
  have hbounded (t : K) (ht : Valued.v t ≤ 1) :
      ‖A.emb ((algebraMap K L t : L) : AlgebraicClosure K)‖ ≤ 1 :=
    (embedding_algebraMap A L t).symm ▸ (A.bounded t).mpr ht
  refine ⟨⟨⟨algebraMap K L, ?_, hbounded, rfl⟩, le_rfl⟩,
    ⟨⟨A.emb.comp L.val.toRingHom, continuous_induced_dom, fun _ h ↦ h, ?_⟩, le_rfl⟩,
    rfl, rfl⟩
  · exact continuous_induced_rng.mpr
      (A.topology.continuous.congr fun t ↦ (embedding_algebraMap A L t).symm)
  · exact RingHom.ext fun t ↦ embedding_algebraMap A L (t : K)

/-- The special inclusion and its lift to the chosen geometric point. -/
theorem special_maps :
    ∃ (i : Map (residueUpstairs l) (Zs D)) (j : Map (Zbar D) (residueUpstairs l)),
      i.coeff.hom = algebraMap k l ∧ j.coeff.hom = l.val.toRingHom := by
  exact ⟨⟨⟨algebraMap k l, continuous_bot, fun _ _ ↦ trivial, rfl⟩, le_rfl⟩,
    ⟨⟨l.val.toRingHom, continuous_bot, fun _ _ ↦ trivial, rfl⟩, le_rfl⟩, rfl, rfl⟩

variable {A L l} {p : Points M A}

section

variable {P Q R : Presentation D}

private theorem map_eq_of_hom_eq {i j : Map P Q} (h : i.coeff.hom = j.coeff.hom) : i = j := by
  rcases i with ⟨⟨fi, _, _, _⟩, _⟩
  rcases j with ⟨⟨fj, _, _, _⟩, _⟩
  cases h
  rfl

private theorem restrict_comp (i : Map Q P) (j : Map R Q) (ji : Map R P)
    (h : j.coeff.hom.comp i.coeff.hom = ji.coeff.hom) :
    ji.restrict M = i.restrict M ⋙ j.restrict M := by
  let composed : Map R P :=
    ⟨⟨j.coeff.hom.comp i.coeff.hom, j.coeff.cont.comp i.coeff.cont,
      fun t ht ↦ j.coeff.bounded _ (i.coeff.bounded t ht),
      (congrArg j.coeff.hom.comp i.coeff.comm).trans j.coeff.comm⟩, j.le.trans i.le⟩
  have hc : composed = ji := map_eq_of_hom_eq h
  rw [← hc]
  rfl

end

/-- Paper: Complete IV.1.6.4, p. 394. The two successive restrictions give
the chosen geometric fibre functor on the original generic quotient. -/
theorem generic_path (p : Points M A)
    (i : Map (upstairs A L) (Zη D)) (j : Map (ZC A) (upstairs A L))
    (hi : i.coeff.hom = algebraMap K L) (hj : j.coeff.hom = A.emb.comp L.val.toRingHom) :
    p.η = i.restrict M ⋙ j.restrict M ⋙ p.pc.fiber := by
  have h : j.coeff.hom.comp i.coeff.hom = (cToη A).coeff.hom := by
    rw [hj, hi]
    exact RingHom.ext (embedding_algebraMap A L)
  rw [Points.η, restrict_comp i j (cToη A) h, Functor.assoc]

/-- Paper: Complete IV.1.6.4, p. 394. Compatibility of the points on
the special fibres. -/
theorem special_path (p : Points M A)
    (i : Map (residueUpstairs l) (Zs D)) (j : Map (Zbar D) (residueUpstairs l))
    (hi : i.coeff.hom = algebraMap k l) (hj : j.coeff.hom = l.val.toRingHom) :
    p.s = i.restrict M ⋙ j.restrict M ⋙ p.pb.fiber := by
  have h : j.coeff.hom.comp i.coeff.hom = (barToS D).coeff.hom := by
    rw [hj, hi]
    exact RingHom.ext (IntermediateField.coe_algebraMap_apply l)
  rw [Points.s, restrict_comp i j (barToS D) h, Functor.assoc]

/-- Paper: Complete IV.1.6.4, p. 394. The map on generic groups is
injective with index [K′ : K] and fixes K′ in the coefficient factor. -/
theorem generic_image (e : Coordinates p) [FiniteDimensional K L]
    (i : Map (upstairs A L) (Zη D)) (j : Map (ZC A) (upstairs A L))
    (hi : i.coeff.hom = algebraMap K L) (hj : j.coeff.hom = A.emb.comp L.val.toRingHom) :
    let f := induced (i.restrict M) (eqToIso (generic_path p i j hi hj))
    Function.Injective f ∧ f.toMonoidHom.range.index = Module.finrank K L ∧
      f.toMonoidHom.range.map e.overK.toMulEquiv.toMonoidHom =
        (⊤ : Subgroup GE).prod L.fixingSubgroup := by sorry

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G]

-- Powers of a topological generator surject onto the discrete quotient.
-- Its period there detects exactly which powers lie in the open subgroup.
private theorem normalSubgroup_eq_pow_range (B : Subgroup G) [B.Normal]
    (hB : IsOpen (B : Set G)) (a : G) (ha : DenseRange (fun n : ℤ ↦ a ^ n)) :
    (B : Set G) = Set.range (fun σ : G ↦ σ ^ B.index) := by
  let q := QuotientGroup.mk' B
  have : DiscreteTopology (G ⧸ B) := QuotientGroup.discreteTopology hB
  have hq : DenseRange (fun n : ℤ ↦ (q a) ^ n) := by
    have hq_pow : (q ∘ fun n : ℤ ↦ a ^ n) = (fun n : ℤ ↦ (q a) ^ n) :=
      funext (map_zpow q a)
    rw [← hq_pow]
    exact (QuotientGroup.mk'_surjective B).denseRange.comp ha QuotientGroup.continuous_mk
  have hgen : Subgroup.zpowers (q a) = ⊤ := by
    apply SetLike.coe_injective
    rw [Subgroup.coe_zpowers, Subgroup.coe_top]
    exact (isClosed_discrete _).closure_eq.symm.trans hq.closure_range
  have hord : orderOf (q a) = B.index := by
    rw [← Nat.card_zpowers, hgen, Subgroup.card_top]
    rfl
  have hmem (n : ℤ) : a ^ n ∈ B ↔ (B.index : ℤ) ∣ n := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_zpow,
      zpow_eq_one_iff_modEq, Int.modEq_zero_iff_dvd, hord]
  let p := fun σ : G ↦ σ ^ B.index
  have hp : Continuous p := continuous_pow _
  have hmul (n : ℤ) : p (a ^ n) = a ^ ((B.index : ℤ) * n) := by
    rw [zpow_mul', zpow_natCast]
  have himage : p '' Set.range (fun n : ℤ ↦ a ^ n) =
      Set.range (fun n : ℤ ↦ a ^ n) ∩ (B : Set G) := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [hmul]
      exact ⟨⟨_, rfl⟩, (hmem _).mpr (dvd_mul_right _ _)⟩
    · rintro ⟨⟨n, rfl⟩, hn⟩
      obtain ⟨m, rfl⟩ := (hmem _).mp hn
      exact ⟨a ^ m, ⟨m, rfl⟩, hmul m⟩
  -- Openness gives density in B, and compactness makes the power image closed.
  have hclosure : closure (Set.range (fun n : ℤ ↦ a ^ n) ∩ (B : Set G)) = B := by
    apply Set.Subset.antisymm
    · exact closure_minimal Set.inter_subset_right (B.isClosed_of_isOpen hB)
    · rw [Set.inter_comm]
      exact ha.open_subset_closure_inter hB
  rw [← hclosure, ← himage, hp.isClosedMap.closure_image_eq_of_continuous hp, ha.closure_range,
    Set.image_univ]

end

section

open ProfiniteGrp.ProfiniteCompletion

private theorem completion_dense_powers {G : Type*} [Group G] [TopologicalSpace G]
    (e : completion (GrpCat.of (Multiplicative ℤ)) ≃ₜ* G) :
    DenseRange (fun n : ℤ ↦ e (etaFn (GrpCat.of (Multiplicative ℤ))
      (Multiplicative.ofAdd (1 : ℤ))) ^ n) := by
  let f := e.toMulEquiv.toMonoidHom.comp (eta (GrpCat.of (Multiplicative ℤ))).hom
  have hd : DenseRange f := e.surjective.denseRange.comp
    (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of (Multiplicative ℤ))) e.continuous
  apply Dense.mono _ hd
  rintro _ ⟨z, rfl⟩
  let y : Multiplicative ℤ := z
  have hy : (Multiplicative.ofAdd (1 : ℤ)) ^ y.toAdd = y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul, mul_one]
  exact ⟨y.toAdd, (map_zpow f (Multiplicative.ofAdd (1 : ℤ)) y.toAdd).symm.trans
    (congrArg f hy)⟩

-- The coefficient subgroup in the last conjunct of special_image.
private theorem residue_power_range (l : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k l] :
    (l.fixingSubgroup : Set Gk) = Set.range (fun σ : Gk ↦ σ ^ Module.finrank k l) := by
  let _ : Finite l := Module.finite_of_finite k
  have : T2Space Gk := krullTopology_t2
  obtain ⟨e, _⟩ := residue_procyclic D
  rw [l.finrank_eq_fixingSubgroup_index]
  exact normalSubgroup_eq_pow_range l.fixingSubgroup l.fixingSubgroup_isOpen _
    (completion_dense_powers e)

end

/-- Paper: Complete IV.1.6.4, pp. 393–394. Every finite residue extension
gives an inclusion with image G_E × mℤ̂ in arithmetic Frobenius coordinates,
where m is the residue degree. -/
theorem special_image (e : Coordinates p) [FiniteDimensional k l]
    (i : Map (residueUpstairs l) (Zs D)) (j : Map (Zbar D) (residueUpstairs l))
    (hi : i.coeff.hom = algebraMap k l) (hj : j.coeff.hom = l.val.toRingHom) :
    let f := induced (i.restrict M) (eqToIso (special_path p i j hi hj))
    Function.Injective f ∧ f.toMonoidHom.range.index = Module.finrank k l ∧
      f.toMonoidHom.range.map e.overSpecial.toMulEquiv.toMonoidHom =
        (⊤ : Subgroup GE).prod l.fixingSubgroup ∧
      (l.fixingSubgroup : Set Gk) = Set.range (fun σ : Gk ↦ σ ^ Module.finrank k l) := by sorry

end FiniteChange

end Masullo.PartIV.Chapter1.LocalCompletion
