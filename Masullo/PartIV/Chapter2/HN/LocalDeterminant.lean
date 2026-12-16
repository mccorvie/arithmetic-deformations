module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.Algebra.Module.Lattice
import TauCeti.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.Finiteness

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.HN

open Module Submodule
open scoped TensorProduct

/-!
# Local degrees at a division divisor

Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.

We transport the source lattice into the target vector space. Computing the negative
determinant valuation by two lengths lets us work with subspaces in that same ambient
space, including the unsaturated sum. Only the local calculation is treated here.
-/

section Length

variable {O V W : Type*} [CommRing O] [AddCommGroup V] [Module O V]
  [AddCommGroup W] [Module O W]

/-- Length of the image of `A` modulo `B`, i.e. of `A / (A ∩ B)`. -/
def colength (A B : Submodule O V) : ℕ∞ :=
  length O (A ⧸ B.comap A.subtype)

theorem colength_eq (A B : Submodule O V) :
    colength A B = length O (A ⧸ B.comap A.subtype) := by rw [colength]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Signed degree of the identity from lattice `A` to lattice `B` in their common span.
The two lengths are finite for lattices with equal fraction-field span. -/
def relativeDegree (A B : Submodule O V) : ℤ :=
  ((colength A B).toNat : ℤ) - (colength B A).toNat

theorem relativeDegree_eq (A B : Submodule O V) :
    relativeDegree A B = ((colength A B).toNat : ℤ) - (colength B A).toNat := by rw [relativeDegree]

theorem relativeDegree_self (A : Submodule O V) : relativeDegree A A = 0 :=
  sub_self _

theorem relativeDegree_swap (A B : Submodule O V) :
    relativeDegree B A = -relativeDegree A B := (neg_sub _ _).symm

theorem relativeDegree_map {g : V →ₗ[O] W} (hg : Function.Injective g) (A B : Submodule O V) :
    relativeDegree (A.map g) (B.map g) = relativeDegree A B := by
  simp only [relativeDegree_eq, colength_eq, TauCeti.length_quotient_comap_subtype_map hg]

section Aux

private theorem colength_image (A B : Submodule O V) :
    colength A B = length O (A.map B.mkQ) := (TauCeti.length_map_mkQ A B).symm

private theorem colength_sup (A B : Submodule O V) :
    colength (A ⊔ B) B = colength A B := by
  have hb : B.map B.mkQ = ⊥ := by
    rw [eq_bot_iff, map_le_iff_le_comap, comap_bot, ker_mkQ]
  rw [colength_image, colength_image, Submodule.map_sup, hb, sup_bot_eq]

private theorem colength_inf (A B : Submodule O V) :
    colength A (A ⊓ B) = colength A B := by
  rw [colength_eq, colength_eq, comap_inf, comap_subtype_self, top_inf_eq]

private theorem colength_chain {A B C : Submodule O V} (h : C ≤ B) (h' : B ≤ A) :
    colength A C = colength B C + colength A B :=
  TauCeti.length_quotient_comap_subtype_eq_add h h'

private theorem colength_map (g : V →ₗ[O] W) (A B : Submodule O V) :
    colength (A.map g) (B.map g) = colength A (B ⊔ LinearMap.ker g) := by
  have h := (((B.map g).mkQ ∘ₗ g) ∘ₗ A.subtype).quotKerEquivRange.length_eq
  rw [LinearMap.ker_comp, LinearMap.ker_comp, ker_mkQ, comap_map_eq,
    LinearMap.range_comp, range_subtype, map_comp] at h
  rw [colength_image, colength_eq, h]

private theorem colength_project {A B : Submodule O V} (h : B ≤ A) (g : V →ₗ[O] W) :
    colength A B = colength (A ⊓ LinearMap.ker g) (B ⊓ LinearMap.ker g) +
      colength (A.map g) (B.map g) := by
  have h' := colength_chain (show B ≤ (A ⊓ LinearMap.ker g) ⊔ B from le_sup_right)
    (sup_le inf_le_left h)
  have he : A ⊓ LinearMap.ker g ⊓ B = B ⊓ LinearMap.ker g := by
    rw [inf_right_comm, inf_eq_right.mpr h]
  rw [colength_sup, inf_sup_assoc_of_le _ h, colength_inf A, sup_comm, ← colength_map] at h'
  rw [h', ← he, colength_inf]

private theorem finite_add {a b : ℕ∞} : a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ :=
  WithTop.add_ne_top (x := (a : WithTop ℕ)) (y := b)

private theorem colength_split {A B C : Submodule O V} (ha : A ≤ C) (hb : B ≤ C)
    (fa : colength C A ≠ ⊤) (fb : colength C B ≠ ⊤) :
    relativeDegree A B = ((colength C B).toNat : ℤ) - (colength C A).toNat := by
  have da := colength_chain (le_sup_left : A ≤ A ⊔ B) (sup_le ha hb)
  have db := colength_chain (le_sup_right : B ≤ A ⊔ B) (sup_le ha hb)
  rw [sup_comm A B, colength_sup, sup_comm B A] at da
  rw [colength_sup] at db
  rw [da, finite_add] at fa
  rw [db, finite_add] at fb
  rw [relativeDegree_eq, db, da, ENat.toNat_add fb.1 fb.2, ENat.toNat_add fa.1 fa.2]
  omega

private theorem project_toNat {A B : Submodule O V} (h : B ≤ A) (g : V →ₗ[O] W)
    (hf : colength A B ≠ ⊤) :
    (colength A B).toNat = (colength (A ⊓ LinearMap.ker g) (B ⊓ LinearMap.ker g)).toNat +
      (colength (A.map g) (B.map g)).toNat := by
  rw [colength_project h g, finite_add] at hf
  rw [colength_project h g, ENat.toNat_add hf.1 hf.2]

end Aux

/-- The degree splits into the degree on a kernel and the degree on the image.
This form allows a projection on any subspace of the ambient space. -/
theorem relativeDegree_project {A B : Submodule O V}
    (ha : colength A B ≠ ⊤) (hb : colength B A ≠ ⊤) (g : V →ₗ[O] W) :
    relativeDegree A B = relativeDegree (A ⊓ LinearMap.ker g) (B ⊓ LinearMap.ker g) +
      relativeDegree (A.map g) (B.map g) := by
  have a : A ≤ A ⊔ B := le_sup_left
  have b : B ≤ A ⊔ B := le_sup_right
  have fa : colength (A ⊔ B) A ≠ ⊤ := by rwa [sup_comm, colength_sup]
  have fb : colength (A ⊔ B) B ≠ ⊤ := by rwa [colength_sup]
  rw [colength_split a b fa fb, project_toNat a g fa, project_toNat b g fb]
  rw [colength_project a g, finite_add] at fa
  rw [colength_project b g, finite_add] at fb
  rw [colength_split (inf_le_inf_right _ a) (inf_le_inf_right _ b) fa.1 fb.1,
    colength_split (map_mono a) (map_mono b) fa.2 fb.2]
  omega

end Length

section Lattices

variable {O K V W : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
  [AddCommGroup W] [Module O W] [Module K W] [IsScalarTower O K W]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
The saturated lattice on a subspace, represented in the original ambient module. -/
def saturated (L : Submodule O V) (U : Submodule K V) : Submodule O V :=
  L ⊓ U.restrictScalars O

theorem saturated_eq (L : Submodule O V) (U : Submodule K V) :
    saturated L U = L ⊓ U.restrictScalars O := by rw [saturated]

theorem saturated_inf (L : Submodule O V) (U U' : Submodule K V) :
    saturated L (U ⊓ U') = saturated L U ⊓ saturated L U' := by
  rw [saturated_eq, saturated_eq, saturated_eq, restrictScalars_inf]
  exact inf_inf_distrib_left L _ _

theorem saturated_mono (L : Submodule O V) {U U' : Submodule K V} (h : U ≤ U') :
    saturated L U ≤ saturated L U' := inf_le_inf_left _ (show U.restrictScalars O ≤ _ from h)

theorem saturated_fg (L : Submodule O V) [L.IsFullLattice K] (U : Submodule K V) :
    (saturated L U).FG := (IsLattice.fg K L).of_le inf_le_left

theorem saturated_span (L : Submodule O V) [L.IsFullLattice K] (U : Submodule K V) :
    span K (saturated L U : Set V) = U := by
  refine le_antisymm (span_le.mpr fun x hx ↦ hx.2) fun x hx ↦ ?_
  obtain ⟨a, ha, hax⟩ := IsLattice.exists_ne_zero_smul_mem K L
    (IsFullLattice.span_eq_top (A := K)) x
  have ha' := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr ha
  apply (smul_mem_iff _ ha').mp
  rw [algebraMap_smul]
  exact subset_span (show a • x ∈ saturated L U from ⟨hax, U.smul_of_tower_mem a hx⟩)

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
The saturated lattice has a free integral basis of the generic subspace dimension. -/
theorem saturated_free_rank (L : Submodule O V) [L.IsFullLattice K] (U : Submodule K V) :
    Module.Free O (saturated L U) ∧ finrank O (saturated L U) = finrank K U := by
  have := IsLattice.of_fg K (saturated_fg L U)
  exact ⟨IsLattice.free K _, by rw [← IsLattice.finrank_span_eq_finrank K, saturated_span]⟩

/-- Realizing the intersection inside the generic subspace gives a full lattice. -/
theorem saturated_full (L : Submodule O V) [L.IsFullLattice K] (U : Submodule K V) :
    (L.comap (U.subtype.restrictScalars O)).IsFullLattice K :=
  isFullLattice_comap L U.subtype U.subtype_injective

theorem saturated_map_subtype (L : Submodule O V) (U : Submodule K V) :
    (L.comap (U.subtype.restrictScalars O)).map (U.subtype.restrictScalars O) = saturated L U := by
  rw [map_comap_eq, LinearMap.range_restrictScalars, range_subtype, inf_comm, saturated_eq]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Exactness of the lattice sequence for a flag `U ≤ T`, with the last term represented
as the quotient of the two intersections. -/
theorem saturated_short_exact (L : Submodule O V) {U T : Submodule K V} (h : U ≤ T) :
    let i := inclusion (saturated_mono L h)
    let p := ((saturated L U).comap (saturated L T).subtype).mkQ
    Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  refine ⟨inclusion_injective _, LinearMap.exact_iff.mpr ?_, mkQ_surjective _⟩
  rw [ker_mkQ, range_inclusion]

/-- The quotient lattice is canonically the projection of the ambient lattice. -/
def quotientProjection (L : Submodule O V) (U : Submodule K V) :
    (L ⧸ (saturated L U).comap L.subtype) ≃ₗ[O] L.map (U.mkQ.restrictScalars O) := by
  let g := U.mkQ.restrictScalars O ∘ₗ L.subtype
  have h : LinearMap.ker g = (saturated L U).comap L.subtype := by
    rw [LinearMap.ker_comp, LinearMap.ker_restrictScalars, ker_mkQ, saturated_eq,
      comap_inf, comap_subtype_self, top_inf_eq]
  have hr : LinearMap.range g = L.map (U.mkQ.restrictScalars O) := by
    rw [LinearMap.range_comp, range_subtype]
  exact ((quotEquivOfEq _ _ h.symm).trans g.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hr)

theorem quotientProjection_mk (L : Submodule O V) (U : Submodule K V) (x : L) :
    (quotientProjection L U (Submodule.Quotient.mk x) : V ⧸ U) = U.mkQ x := by
  simp only [quotientProjection, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk, LinearMap.comp_apply,
    subtype_apply, LinearMap.restrictScalars_apply]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
The quotient by a saturated sublattice is free of the generic quotient dimension. -/
theorem quotient_free_rank (L : Submodule O V) [L.IsFullLattice K] (U : Submodule K V) :
    Module.Free O (L ⧸ (saturated L U).comap L.subtype) ∧
      finrank O (L ⧸ (saturated L U).comap L.subtype) = finrank K (V ⧸ U) := by
  have := isFullLattice_map L U.mkQ U.mkQ_surjective
  have := IsLattice.free K (L.map (U.mkQ.restrictScalars O))
  exact ⟨Module.Free.of_equiv (quotientProjection L U).symm,
    (quotientProjection L U).finrank_eq.trans (IsFullLattice.finrank_eq K _)⟩

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Saturating a flag in the quotient gives the projection of the saturation upstairs. -/
theorem saturated_flag (L : Submodule O V) {U T : Submodule K V} (h : U ≤ T) :
    saturated (L.map (U.mkQ.restrictScalars O)) (T.map U.mkQ) =
      (saturated L T).map (U.mkQ.restrictScalars O) := by
  rw [saturated_eq, saturated_eq, restrictScalars_map, map_inf_eq_map_inf_comap, comap_map_eq,
    LinearMap.ker_restrictScalars, ker_mkQ, ← restrictScalars_sup, sup_eq_left.mpr h]

theorem colength_finite (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    [Module K V] [IsScalarTower O K V] {A B : Submodule O V} (ha : A.FG)
    (h : span K (A : Set V) ≤ span K (B : Set V)) : colength A B ≠ ⊤ := by
  have : Module.Finite O A := Module.Finite.iff_fg.mpr ha
  apply Module.length_ne_top_iff.mpr
  apply Module.IsTorsion.isFiniteLength
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨a, ha⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors O) K
    (B : Set V) x (h (subset_span hx))
  rw [Submodule.span_eq] at ha
  exact ⟨a, (Submodule.Quotient.mk_eq_zero _).mpr ha⟩

theorem colength_full (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    [Module K V] [IsScalarTower O K V] (X Y : Submodule O V) [X.IsFullLattice K]
    [Y.IsFullLattice K] : colength X Y ≠ ⊤ := by
  apply colength_finite K (IsLattice.fg K X)
  rw [IsFullLattice.span_eq_top (A := K) (M := Y)]
  exact le_top

section Aux

private theorem span_join (A B : Submodule O V) :
    span K (↑(A ⊔ B) : Set V) = span K (A : Set V) ⊔ span K (B : Set V) := by
  rw [← span_union, ← span_span_of_tower O K ((A : Set V) ∪ (B : Set V)),
    span_union, Submodule.span_eq, Submodule.span_eq]

end Aux

/-- Shrinking the source subtracts its colength. Shrinking the target adds its colength. -/
theorem relativeDegree_shrink {A B A' B' : Submodule O V} (ha : A' ≤ A) (hb : B' ≤ B)
    (fab : colength A B ≠ ⊤) (fba : colength B A ≠ ⊤)
    (fa : colength A A' ≠ ⊤) (fb : colength B B' ≠ ⊤) :
    relativeDegree A' B' = relativeDegree A B - (colength A A').toNat +
      (colength B B').toNat := by
  have a : A ≤ A ⊔ B := le_sup_left
  have b : B ≤ A ⊔ B := le_sup_right
  have xa : colength (A ⊔ B) A ≠ ⊤ := by rwa [sup_comm, colength_sup]
  have xb : colength (A ⊔ B) B ≠ ⊤ := by rwa [colength_sup]
  have ya : colength (A ⊔ B) A' ≠ ⊤ := by rw [colength_chain ha a, finite_add]; exact ⟨fa, xa⟩
  have yb : colength (A ⊔ B) B' ≠ ⊤ := by rw [colength_chain hb b, finite_add]; exact ⟨fb, xb⟩
  rw [colength_split (ha.trans a) (hb.trans b) ya yb, colength_split a b xa xb,
    colength_chain ha a, colength_chain hb b, ENat.toNat_add fa xa, ENat.toNat_add fb xb]
  omega

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
The antidiagonal inclusion and addition form the short exact sequence before saturation.
Apply to `A = saturated L U` and `B = saturated L U'` using `saturated_inf`. -/
theorem sum_short_exact (A B : Submodule O V) :
    let i : ↥(A ⊓ B) →ₗ[O] A × B :=
      (inclusion inf_le_left).prod (-inclusion inf_le_right)
    let p : A × B →ₗ[O] ↥(A ⊔ B) :=
      (inclusion le_sup_left).coprod (inclusion le_sup_right)
    Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  intro i p
  refine ⟨fun x y h ↦ Subtype.ext (congrArg (fun t : A × B ↦ (t.1 : V)) h), ?_, ?_⟩
  · rintro ⟨x, y⟩
    constructor
    · intro h
      have he : (x : V) + y = 0 := congrArg Subtype.val h
      have hy : (y : V) = -(x : V) := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
      have hx : (x : V) ∈ B := by rw [← neg_neg (x : V), ← hy]; exact B.neg_mem y.property
      exact ⟨⟨x, x.property, hx⟩, Prod.ext rfl (Subtype.ext hy.symm)⟩
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact Subtype.ext (add_neg_cancel (z : V))
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
The correction at one divisor, also defined at the origin. -/
def correction (L : Submodule O V) (U U' : Submodule K V) : ℕ :=
  (colength (saturated L (U ⊔ U')) (saturated L U ⊔ saturated L U')).toNat

theorem correction_eq (L : Submodule O V) (U U' : Submodule K V) :
    correction L U U' = (length O (saturated L (U ⊔ U') ⧸
      (saturated L U ⊔ saturated L U').comap (saturated L (U ⊔ U')).subtype)).toNat := by
  rw [correction, colength_eq]

theorem correction_finite (L : Submodule O V) [L.IsFullLattice K] (U U' : Submodule K V) :
    colength (saturated L (U ⊔ U')) (saturated L U ⊔ saturated L U') ≠ ⊤ := by
  apply colength_finite K (saturated_fg L _)
  rw [span_join, saturated_span, saturated_span, saturated_span]

/-- The natural-number correction recovers the full module length on casting. -/
theorem correction_length (L : Submodule O V) [L.IsFullLattice K] (U U' : Submodule K V) :
    (correction L U U' : ℕ∞) = length O (saturated L (U ⊔ U') ⧸
      (saturated L U ⊔ saturated L U').comap (saturated L (U ⊔ U')).subtype) := by
  rw [correction, ENat.natCast_toNat (correction_finite L U U'), colength_eq]

section Aux

private theorem sat_finite (A B : Submodule O V) [A.IsFullLattice K] [B.IsFullLattice K]
    (U : Submodule K V) : colength (saturated A U) (saturated B U) ≠ ⊤ := by
  apply colength_finite K (saturated_fg A U)
  rw [saturated_span, saturated_span]

private theorem join_finite (A B : Submodule O V) [A.IsFullLattice K] [B.IsFullLattice K]
    (U U' : Submodule K V) :
    colength (saturated A U ⊔ saturated A U') (saturated B U ⊔ saturated B U') ≠ ⊤ := by
  apply colength_finite K ((saturated_fg A U).sup (saturated_fg A U'))
  simp only [span_join, saturated_span, le_refl]

private theorem join_project (A : Submodule O V) (U U' : Submodule K V) :
    let g := U.mkQ.restrictScalars O
    (saturated A U ⊔ saturated A U') ⊓ LinearMap.ker g = saturated A U ∧
    (saturated A U' ⊓ LinearMap.ker g) = saturated A (U ⊓ U') ∧
    (saturated A U ⊔ saturated A U').map g = (saturated A U').map g := by
  intro g
  have hk : LinearMap.ker g = U.restrictScalars O := by
    rw [LinearMap.ker_restrictScalars, ker_mkQ]
  have h : saturated A U ≤ LinearMap.ker g := by rw [hk, saturated_eq]; exact inf_le_right
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm _ (le_inf le_sup_left h)
    rw [hk, saturated_eq, saturated_eq]
    exact le_inf (inf_le_left.trans (sup_le inf_le_left inf_le_left)) inf_le_right
  · rw [hk, saturated_eq, saturated_eq, restrictScalars_inf, inf_assoc, inf_comm (U'.restrictScalars O)]
  · have hz : (saturated A U).map g = ⊥ := by
      rw [eq_bot_iff, map_le_iff_le_comap, comap_bot]
      exact h
    rw [Submodule.map_sup, hz, bot_sup_eq]

private theorem unsaturated_add (A B : Submodule O V) [A.IsFullLattice K] [B.IsFullLattice K]
    (U U' : Submodule K V) :
    relativeDegree (saturated A U ⊔ saturated A U') (saturated B U ⊔ saturated B U') +
      relativeDegree (saturated A (U ⊓ U')) (saturated B (U ⊓ U')) =
      relativeDegree (saturated A U) (saturated B U) +
        relativeDegree (saturated A U') (saturated B U') := by
  obtain ⟨a, a', ma⟩ := join_project A U U'
  obtain ⟨b, b', mb⟩ := join_project B U U'
  rw [relativeDegree_project (join_finite A B U U') (join_finite B A U U') (U.mkQ.restrictScalars O),
    relativeDegree_project (sat_finite A B U') (sat_finite B A U') (U.mkQ.restrictScalars O),
    a, b, a', b', ma, mb]
  omega

end Aux

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Cancellation after transporting the source to the target vector space. -/
theorem relativeDegree_cancellation (A B : Submodule O V) [A.IsFullLattice K] [B.IsFullLattice K]
    (U U' : Submodule K V) :
    let d := fun X : Submodule K V ↦ relativeDegree (saturated A X) (saturated B X)
    d (U ⊔ U') + d (U ⊓ U') - d U - d U' = (correction A U U' : ℤ) - correction B U U' := by
  have inc (L : Submodule O V) : saturated L U ⊔ saturated L U' ≤ saturated L (U ⊔ U') :=
    sup_le (saturated_mono L le_sup_left) (saturated_mono L le_sup_right)
  have h := unsaturated_add A B U U'
  rw [relativeDegree_shrink (inc A) (inc B) (sat_finite A B _) (sat_finite B A _)
    (correction_finite A U U') (correction_finite B U U')] at h
  dsimp only [correction]
  omega

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
The local degree of a comparison. Its determinant formula is `localDegree_eq_neg_ord_det`. -/
def localDegree (α : V ≃ₗ[K] W) (L : Submodule O V) (M : Submodule O W) : ℤ :=
  relativeDegree (L.map (α.toLinearMap.restrictScalars O)) M

theorem localDegree_eq (α : V ≃ₗ[K] W) (L : Submodule O V) (M : Submodule O W) :
    localDegree α L M = relativeDegree (L.map (α.toLinearMap.restrictScalars O)) M := by
  rw [localDegree]

theorem localDegree_of_map_eq (α : V ≃ₗ[K] W) {L : Submodule O V} {M : Submodule O W}
    (h : L.map (α.toLinearMap.restrictScalars O) = M) : localDegree α L M = 0 := by
  rw [localDegree_eq, h, relativeDegree_self]

theorem localDegree_bot (α : V ≃ₗ[K] W) :
    localDegree α (⊥ : Submodule O V) ⊥ = 0 := localDegree_of_map_eq α (map_bot _)

theorem localDegree_shrink_target (α : V ≃ₗ[K] W) (L : Submodule O V) [L.IsFullLattice K]
    {M M' : Submodule O W} [M.IsFullLattice K] (h : M' ≤ M) (hf : colength M M' ≠ ⊤) :
    localDegree α L M' = localDegree α L M + (colength M M').toNat := by
  let A := L.map (α.toLinearMap.restrictScalars O)
  have : A.IsFullLattice K := isFullLattice_map L α.toLinearMap α.surjective
  have hz : colength A A = 0 := by
    rw [colength_eq, comap_subtype_self, Module.length_eq_zero]
  simpa only [localDegree_eq, hz, ENat.toNat_zero, Nat.cast_zero, sub_zero] using
    relativeDegree_shrink (le_refl A) h (colength_full K A M) (colength_full K M A)
      (colength_full K A A) hf

theorem map_saturated (α : V ≃ₗ[K] W) (L : Submodule O V) (U : Submodule K V) :
    (saturated L U).map (α.toLinearMap.restrictScalars O) =
      saturated (L.map (α.toLinearMap.restrictScalars O)) (U.map α.toLinearMap) := by
  rw [saturated_eq, saturated_eq, Submodule.map_inf _ (show Function.Injective
    (α.toLinearMap.restrictScalars O) from α.injective), restrictScalars_map]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Additivity for the saturated subspace and quotient. The quotient map on the source
is written as projection after transport by the comparison. -/
theorem localDegree_additive (α : V ≃ₗ[K] W) (L : Submodule O V) (M : Submodule O W)
    [L.IsFullLattice K] [M.IsFullLattice K] {U : Submodule K V} {T : Submodule K W}
    (h : U.map α.toLinearMap = T) :
    localDegree α L M = localDegree α (saturated L U) (saturated M T) +
      relativeDegree (L.map ((T.mkQ ∘ₗ α.toLinearMap).restrictScalars O))
        (M.map (T.mkQ.restrictScalars O)) := by
  let A := L.map (α.toLinearMap.restrictScalars O)
  have : A.IsFullLattice K := isFullLattice_map L α.toLinearMap α.surjective
  rw [localDegree_eq, localDegree_eq, map_saturated, h, relativeDegree_project
    (colength_full K A M) (colength_full K M A) (T.mkQ.restrictScalars O),
    LinearMap.ker_restrictScalars, ker_mkQ, saturated_eq, saturated_eq,
    LinearMap.restrictScalars_comp, map_comp]

/-- Computing degree inside the ambient space agrees with using the actual restricted
isomorphism between the two subspaces, with full lattices as in `saturated_full`. -/
theorem localDegree_restrict (α : V ≃ₗ[K] W) (L : Submodule O V) (M : Submodule O W)
    {U : Submodule K V} {T : Submodule K W} (h : U.map α.toLinearMap = T) :
    localDegree α (saturated L U) (saturated M T) =
      localDegree (α.ofSubmodules U T h) (L.comap (U.subtype.restrictScalars O))
        (M.comap (T.subtype.restrictScalars O)) := by
  have he : T.subtype.restrictScalars O ∘ₗ
      (α.ofSubmodules U T h).toLinearMap.restrictScalars O =
      α.toLinearMap.restrictScalars O ∘ₗ U.subtype.restrictScalars O := by
    ext x
    exact α.ofSubmodules_apply h x
  rw [localDegree_eq, localDegree_eq, ← relativeDegree_map (show Function.Injective
    (T.subtype.restrictScalars O) from T.subtype_injective)
    ((L.comap (U.subtype.restrictScalars O)).map
      ((α.ofSubmodules U T h).toLinearMap.restrictScalars O)),
    ← map_comp, he, map_comp, saturated_map_subtype, saturated_map_subtype]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Additivity expressed with the two induced isomorphisms of generic fibres. -/
theorem localDegree_exact (α : V ≃ₗ[K] W) (L : Submodule O V) (M : Submodule O W)
    [L.IsFullLattice K] [M.IsFullLattice K] {U : Submodule K V} {T : Submodule K W}
    (h : U.map α.toLinearMap = T) :
    localDegree α L M =
      localDegree (α.ofSubmodules U T h) (L.comap (U.subtype.restrictScalars O))
        (M.comap (T.subtype.restrictScalars O)) +
      localDegree (Submodule.Quotient.equiv U T α h) (L.map (U.mkQ.restrictScalars O))
        (M.map (T.mkQ.restrictScalars O)) := by
  have he : (Submodule.Quotient.equiv U T α h).toLinearMap ∘ₗ U.mkQ =
      T.mkQ ∘ₗ α.toLinearMap := by
    ext x
    rfl
  rw [localDegree_additive α L M h, localDegree_restrict α L M h, ← he,
    LinearMap.restrictScalars_comp, map_comp, localDegree_eq (Submodule.Quotient.equiv U T α h)]

section Determinant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Aux

private theorem matrix_length {E : Type*} [AddCommGroup E] [Module O E]
    (b : Basis ι O E) (v : ι → E) :
    length O (E ⧸ span O (Set.range v)) = IsDiscreteValuationRing.addVal O (b.toMatrix v).det := by
  have h : (span O (Set.range v)).map b.equivFun.toLinearMap =
      span O (Set.range (b.toMatrix v).transpose.row) := by
    rw [map_span, ← Set.range_comp, Matrix.row_transpose]
    rfl
  rw [(Submodule.Quotient.equiv _ _ b.equivFun h).length_eq,
    Matrix.length_quotient_span_range_eq_addVal_det, Matrix.det_transpose]

private theorem integral_order {x : O} (hx : x ≠ 0) :
    WithZero.log (Ring.ordFrac O (algebraMap O K x)) =
      ((IsDiscreteValuationRing.addVal O x).toNat : ℤ) := by
  have h := mem_nonZeroDivisors_of_ne_zero hx
  rw [Ring.ordFrac_eq_ord, ← Ring.ord_eq_addVal,
    Ring.ordMonoidWithZeroHom_eq_coe O h (ENat.natCast_toNat (Ring.ord_ne_top h)).symm]
  exact WithZero.log_exp _

private theorem determinant_colength {C : Submodule O V} [C.IsFullLattice K]
    (c : Basis ι O C) (b : Basis ι K V) (h : span O (Set.range b) ≤ C) :
    ((colength C (span O (Set.range b))).toNat : ℤ) =
      WithZero.log (Ring.ordFrac O ((c.extendOfIsFullLattice K).det b)) := by
  let v : ι → C := fun i ↦ ⟨b i, h (subset_span (Set.mem_range_self _))⟩
  have hs : (span O (Set.range b)).comap C.subtype = span O (Set.range v) := by
    have he : (span O (Set.range v)).map C.subtype = span O (Set.range b) := by
      rw [map_span, ← Set.range_comp]
      rfl
    rw [← he, comap_map_eq_of_injective C.subtype_injective]
  have he : (c.extendOfIsFullLattice K).det b = algebraMap O K (c.toMatrix v).det := by
    rw [Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    exact Basis.extendOfIsFullLattice_repr_coe K c (v j) i
  have hn : (c.toMatrix v).det ≠ 0 := fun hz ↦
    ((c.extendOfIsFullLattice K).isUnit_det b).ne_zero (by rw [he, hz, map_zero])
  rw [colength_eq, hs, matrix_length c, he, integral_order hn]

private theorem degree_bases (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra O K] [IsFractionRing O K] [Module O V] [IsScalarTower O K V]
    (a b : Basis ι K V) :
    relativeDegree (span O (Set.range a)) (span O (Set.range b)) =
      -WithZero.log (Ring.ordFrac O (b.det a)) := by
  let A := span O (Set.range a)
  let B := span O (Set.range b)
  let C := A ⊔ B
  have := IsLattice.finite K C
  have := IsLattice.free K C
  have hr : finrank O C = Fintype.card ι :=
    (IsFullLattice.finrank_eq K C).trans (finrank_eq_card_basis a)
  let c := (finBasisOfFinrankEq O C hr).reindex (Fintype.equivFin ι).symm
  have fa := colength_full K C A
  have fb := colength_full K C B
  have hn (x y : Basis ι K V) : Ring.ordFrac O (x.det y) ≠ 0 :=
    ((x.isUnit_det y).map (Ring.ordFrac O)).ne_zero
  have he := congrArg (fun x ↦ WithZero.log (Ring.ordFrac O x))
    ((c.extendOfIsFullLattice K).det_mul_det b a)
  rw [map_mul, WithZero.log_mul (hn _ _) (hn _ _)] at he
  rw [colength_split le_sup_left le_sup_right fa fb, determinant_colength c b le_sup_right,
    determinant_colength c a le_sup_left]
  omega

end Aux

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Formula (IV.2.3.1.1) in any two integral bases. In particular the negative valuation is
independent of both bases. `Ring.ordFrac` uses multiplicative notation for the integer order. -/
theorem localDegree_eq_neg_ord_det (α : V ≃ₗ[K] W) {L : Submodule O V} {M : Submodule O W}
    [L.IsFullLattice K] [M.IsFullLattice K] (a : Basis ι O L) (b : Basis ι O M) :
    localDegree α L M = -WithZero.log (Ring.ordFrac O
      (LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K)
        α.toLinearMap).det) := by
  have h := degree_bases O ((a.extendOfIsFullLattice K).map α) (b.extendOfIsFullLattice K)
  rw [Basis.coe_map, Set.range_comp] at h
  erw [← Submodule.map_span (α.toLinearMap.restrictScalars O),
    Basis.span_range_extendOfIsFullLattice, Basis.span_range_extendOfIsFullLattice,
    Basis.det_apply] at h
  have hm : (b.extendOfIsFullLattice K).toMatrix (α ∘ (a.extendOfIsFullLattice K)) =
      LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K) α.toLinearMap := by
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [localDegree_eq, h, hm]

end Determinant

/-- A zero-dimensional generic fibre has degree zero with any two lattices. -/
theorem localDegree_rank_zero (α : V ≃ₗ[K] W) (L : Submodule O V) (M : Submodule O W)
    [L.IsFullLattice K] (hd : finrank K V = 0) : localDegree α L M = 0 := by
  have := IsFullLattice.finiteDimensional K L
  have := Module.finrank_zero_iff.mp hd
  have := α.surjective.subsingleton
  exact localDegree_of_map_eq α (Subsingleton.elim _ _)

/-- The rank-zero convention also holds for subspaces presented by a dimension equality. -/
theorem localDegree_zero_of_finrank_zero (α : V ≃ₗ[K] W) (L : Submodule O V)
    (M : Submodule O W) [L.IsFullLattice K] {U : Submodule K V} {T : Submodule K W}
    (h : U.map α.toLinearMap = T) (hd : finrank K U = 0) :
    localDegree α (saturated L U) (saturated M T) = 0 := by
  have := IsFullLattice.finiteDimensional K L
  rw [← h, Submodule.finrank_eq_zero.mp hd, Submodule.map_bot, saturated_eq, saturated_eq,
    restrictScalars_bot, restrictScalars_bot, inf_bot_eq, inf_bot_eq, localDegree_bot]

section Bounds

section Aux

private theorem upper_of_pole {A B : Submodule O V} [Module.Finite O A] [Module.Free O A]
    {z : O} (hz : Irreducible z) {k : ℕ} (h : ∀ x ∈ A, z ^ k • x ∈ B) :
    relativeDegree A B ≤ (finrank O A : ℤ) * k := by
  classical
  let b := finBasis O A
  let v := fun i ↦ z ^ k • b i
  have hle : span O (Set.range v) ≤ B.comap A.subtype := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h _ (b i).property
  have hm : b.toMatrix v = z ^ k • (1 : Matrix (Fin (finrank O A)) _ O) := by
    rw [← b.toMatrix_self]
    ext i j
    simp only [Basis.toMatrix_apply, v, map_smul, Finsupp.smul_apply, Matrix.smul_apply]
  have ht : colength A B ≤ ((finrank O A * k : ℕ) : ℕ∞) := by
    refine (TauCeti.length_quotient_anti hle).trans ?_
    rw [matrix_length b, hm, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hz, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, Nat.cast_mul]
  have hn := ENat.toNat_le_toNat ht (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at hn
  rw [relativeDegree_eq, ← Nat.cast_mul]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Int.ofNat_le.mpr hn)

end Aux

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Uniform pole estimate used on p. 417. The inclusions are written after multiplying
by the powers of the uniformizer, so each pole order is a natural number. -/
theorem localDegree_pole_bounds (α : V ≃ₗ[K] W) (L : Submodule O V) (M : Submodule O W)
    [L.IsFullLattice K] [M.IsFullLattice K] {z : O} (hz : Irreducible z) {k m : ℕ}
    (hk : ∀ x ∈ L, z ^ k • α x ∈ M) (hm : ∀ y ∈ M, z ^ m • α.symm y ∈ L)
    {U : Submodule K V} {T : Submodule K W} (h : U.map α.toLinearMap = T) :
    -(finrank K T : ℤ) * m ≤ localDegree α (saturated L U) (saturated M T) ∧
      localDegree α (saturated L U) (saturated M T) ≤ (finrank K T : ℤ) * k := by
  let A := L.map (α.toLinearMap.restrictScalars O)
  have : A.IsFullLattice K := isFullLattice_map L α.toLinearMap α.surjective
  obtain ⟨fa, ra⟩ := saturated_free_rank A T
  obtain ⟨fb, rb⟩ := saturated_free_rank M T
  have := Module.Finite.iff_fg.mpr (saturated_fg A T)
  have := Module.Finite.iff_fg.mpr (saturated_fg M T)
  have hp : relativeDegree (saturated A T) (saturated M T) ≤ (finrank O (saturated A T) : ℤ) * k := by
    apply upper_of_pole hz
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨hk x hx, T.smul_of_tower_mem _ hy⟩
  have hq : relativeDegree (saturated M T) (saturated A T) ≤ (finrank O (saturated M T) : ℤ) * m := by
    apply upper_of_pole hz
    rintro y ⟨hy, ht⟩
    refine ⟨⟨_, hm y hy, ?_⟩, T.smul_of_tower_mem _ ht⟩
    rw [map_smul, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, α.apply_symm_apply]
  rw [localDegree_eq, map_saturated, h, neg_mul]
  rw [ra] at hp
  rw [rb, relativeDegree_swap] at hq
  exact ⟨neg_le.mp hq, hp⟩

end Bounds

end Lattices

section BaseChange

variable {O S K F V : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra O S]
  [Field K] [Algebra O K] [IsFractionRing O K]
  [Field F] [Algebra S F] [IsFractionRing S F] [Algebra K F] [Algebra O F]
  [IsScalarTower O K F] [IsScalarTower O S F]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]

/-- A uniformizer remains nonzero, so the map of DVRs is injective and flat. -/
theorem flat_of_uniformizer {z : O} (hz : Irreducible z)
    (hf : Irreducible (algebraMap O S z)) : Module.Flat O S := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot,
    Module.isTorsionFree_iff_algebraMap_injective, injective_iff_map_eq_zero]
  intro a ha
  by_contra hn
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hz
  rw [map_mul, map_pow] at ha
  exact mul_ne_zero (u.isUnit.map (algebraMap O S)).ne_zero (pow_ne_zero n hf.ne_zero) ha

section Aux

private theorem baseChange_inf {R D E : Type*} [CommRing R] [CommRing D] [Algebra R D]
    [Module.Flat R D] [AddCommGroup E] [Module R E] (A B : Submodule R E) :
    (A ⊓ B).baseChange D = A.baseChange D ⊓ B.baseChange D := by
  rw [← map_comap_subtype, baseChange_map, baseChange_comap,
    map_comap_eq, LinearMap.range_baseChange, range_subtype]

end Aux

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
A homomorphism of DVRs carrying a uniformizer to a uniformizer preserves length.
This holds for extended natural lengths without a finiteness assumption. -/
theorem length_baseChange_of_uniformizer (S : Type*) [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra O S] {z : O} (hz : Irreducible z)
    (hf : Irreducible (algebraMap O S z)) (E : Type*) [AddCommGroup E] [Module O E] :
    length S (S ⊗[O] E) = length O E := by
  have := flat_of_uniformizer hz hf
  have hm : (IsLocalRing.maximalIdeal O).map (algebraMap O S) = IsLocalRing.maximalIdeal S := by
    rw [hz.maximalIdeal_eq, hf.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have : IsLocalHom (algebraMap O S) :=
    ((IsLocalRing.local_hom_tfae (algebraMap O S)).out 1 3).mpr hm.le
  rw [IsLocalRing.length_baseChange, hm, hf.maximalIdeal_eq,
    IsDiscreteValuationRing.length_quotient_span_singleton_eq_addVal,
    IsDiscreteValuationRing.addVal_uniformizer hf, mul_one]

theorem colength_baseChange_of_uniformizer (S : Type*) [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra O S] {z : O} (hz : Irreducible z)
    (hf : Irreducible (algebraMap O S z)) (A B : Submodule O V) :
    colength (A.baseChange S) (B.baseChange S) = colength A B := by
  have := flat_of_uniformizer hz hf
  have h := ((B.mkQ.baseChange S) ∘ₗ (A.baseChange S).subtype).quotKerEquivRange.length_eq
  rw [LinearMap.ker_comp, LinearMap.ker_baseChange, ker_mkQ, LinearMap.range_comp, range_subtype,
    ← baseChange_map] at h
  rw [colength_eq, h, ← (toBaseChange.toLinearEquiv S (A.map B.mkQ)).length_eq,
    length_baseChange_of_uniformizer S hz hf, colength_image]

variable (S K F) in
/-- Extension of the integral lattice inside the extended generic vector space. -/
def latticeBaseChange (L : Submodule O V) : Submodule S (F ⊗[K] V) :=
  span S ((TensorProduct.mk K F V 1) '' (L : Set V))

theorem latticeBaseChange_eq (L : Submodule O V) :
    latticeBaseChange S K F L = span S ((TensorProduct.mk K F V 1) '' (L : Set V)) := by
  rw [latticeBaseChange]

section Aux

variable (O S K F V) in
private def tensorMap : S ⊗[O] V →ₗ[S] F ⊗[K] V :=
  LinearMap.liftBaseChange S ((TensorProduct.mk K F V 1).restrictScalars O)

private theorem tensorMap_tmul (s : S) (x : V) :
    tensorMap O S K F V (s ⊗ₜ[O] x) = (algebraMap S F s) ⊗ₜ[K] x := by
  rw [tensorMap, LinearMap.liftBaseChange_tmul, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

private theorem tensorMap_injective :
    Function.Injective (tensorMap O S K F V) := by
  have := isLocalizedModule_id (nonZeroDivisors O) V K
  have hid := IsLocalizedModule.isBaseChange (nonZeroDivisors O) K (LinearMap.id : V →ₗ[O] V)
  have hmk : IsBaseChange F (TensorProduct.mk K F V 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl F _) fun _ ↦ rfl
  let e := (hid.comp hmk).equiv
  let g := (Algebra.linearMap S F).restrictScalars O
  have hg : Function.Injective g := IsFractionRing.injective S F
  have : Module.Flat O V := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact Module.IsTorsionFree.trans_faithfulSMul O K V
  have he : ∀ t : S ⊗[O] V, tensorMap O S K F V t = e (g.rTensor V t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
    | tmul s x =>
      rw [tensorMap_tmul, LinearMap.rTensor_tmul, IsBaseChange.equiv_tmul]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.restrictScalars_apply,
        TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
  intro x y h
  rw [he x, he y] at h
  exact Module.Flat.rTensor_preserves_injective_linearMap g hg (e.injective h)

private theorem latticeBaseChange_map (L : Submodule O V) :
    latticeBaseChange S K F L = (L.baseChange S).map (tensorMap O S K F V) := by
  rw [latticeBaseChange_eq, baseChange_eq_span, map_span, Submodule.map_coe, Set.image_image]
  have he : (fun x : V ↦ tensorMap O S K F V (TensorProduct.mk O S V 1 x)) =
      (TensorProduct.mk K F V 1) := by
    funext x
    rw [TensorProduct.mk_apply, tensorMap_tmul, map_one, TensorProduct.mk_apply]
  rw [he]

end Aux

/-- The lattice in the extended generic fibre realizes the tensor product of lattices. -/
def latticeBaseChangeEquiv [Module.Flat O S] (L : Submodule O V) :
    (S ⊗[O] L) ≃ₗ[S] latticeBaseChange S K F L :=
  ((toBaseChange.toLinearEquiv S L).trans
    (equivMapOfInjective (tensorMap O S K F V) tensorMap_injective _)).trans
    (LinearEquiv.ofEq _ _ (latticeBaseChange_map L).symm)

theorem latticeBaseChangeEquiv_tmul [Module.Flat O S] (L : Submodule O V) (s : S) (x : L) :
    (latticeBaseChangeEquiv (K := K) (F := F) L (s ⊗ₜ[O] x) : F ⊗[K] V) =
      algebraMap S F s ⊗ₜ[K] (x : V) := by
  rw [latticeBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact tensorMap_tmul s (x : V)

theorem latticeBaseChange_full (L : Submodule O V) [L.IsFullLattice K] :
    (latticeBaseChange S K F L).IsFullLattice F where
  toIsLattice := by
    apply IsLattice.of_fg F
    rw [latticeBaseChange_map]
    apply Submodule.FG.map
    obtain ⟨s, he⟩ := IsLattice.fg K L
    rw [← he, baseChange_span]
    exact fg_span (s.finite_toSet.image _)
  span_eq_top := by
    rw [latticeBaseChange_eq, span_span_of_tower, ← baseChange_span,
      IsFullLattice.span_eq_top (A := K), baseChange_top]

section Aux

private theorem tensorMap_projection (U : Submodule K V) :
    (U.mkQ.baseChange F).restrictScalars S ∘ₗ tensorMap O S K F V =
      tensorMap O S K F (V ⧸ U) ∘ₗ (U.mkQ.restrictScalars O).baseChange S := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorMap_tmul, LinearMap.restrictScalars_apply,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, tensorMap_tmul,
    LinearMap.restrictScalars_apply]

private theorem tensorMap_preimage (U : Submodule K V) [Module.Flat O S] :
    ((U.baseChange F).restrictScalars S).comap (tensorMap O S K F V) =
      (U.restrictScalars O).baseChange S := by
  have he := congrArg LinearMap.ker (tensorMap_projection (O := O) (S := S) (F := F) U)
  rw [LinearMap.ker_comp, LinearMap.ker_restrictScalars, LinearMap.ker_baseChange, ker_mkQ,
    LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr tensorMap_injective, comap_bot,
    LinearMap.ker_baseChange, LinearMap.ker_restrictScalars, ker_mkQ] at he
  exact he

end Aux

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Saturation commutes with flat scalar extension. We compute the preimage by projecting
to the extended generic quotient, which also handles flags. -/
theorem latticeBaseChange_saturated [Module.Flat O S] (L : Submodule O V) (U : Submodule K V) :
    latticeBaseChange S K F (saturated L U) =
      saturated (latticeBaseChange S K F L) (U.baseChange F) := by
  rw [saturated_eq, saturated_eq, latticeBaseChange_map, latticeBaseChange_map,
    map_inf_eq_map_inf_comap, tensorMap_preimage, baseChange_inf]

theorem latticeBaseChange_sup (A B : Submodule O V) :
    latticeBaseChange S K F (A ⊔ B) = latticeBaseChange S K F A ⊔ latticeBaseChange S K F B := by
  rw [latticeBaseChange_map, latticeBaseChange_map, latticeBaseChange_map, baseChange_sup,
    Submodule.map_sup]

theorem colength_latticeBaseChange {z : O} (hz : Irreducible z) (hf : Irreducible (algebraMap O S z))
    (A B : Submodule O V) :
    colength (latticeBaseChange S K F A) (latticeBaseChange S K F B) = colength A B := by
  rw [latticeBaseChange_map, latticeBaseChange_map, colength_eq,
    TauCeti.length_quotient_comap_subtype_map tensorMap_injective]
  exact colength_baseChange_of_uniformizer S hz hf A B

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Ramification index one preserves the saturation defect at the source divisor. -/
theorem correction_baseChange {z : O} (hz : Irreducible z) (hf : Irreducible (algebraMap O S z))
    (L : Submodule O V) (U U' : Submodule K V) :
    correction (latticeBaseChange S K F L) (U.baseChange F) (U'.baseChange F) =
      correction L U U' := by
  have := flat_of_uniformizer hz hf
  rw [correction, correction, ← baseChange_sup, ← latticeBaseChange_saturated,
    ← latticeBaseChange_saturated, ← latticeBaseChange_saturated, ← latticeBaseChange_sup,
    colength_latticeBaseChange hz hf]

variable {W : Type*} [AddCommGroup W] [Module S W] [Module F W] [IsScalarTower S F W]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Degree on the stable pair of subspaces at successive divisors. The source is saturated
at the preceding divisor before extension of scalars. -/
def divisorDegree (α : (F ⊗[K] V) ≃ₗ[F] W) (L : Submodule O V) (M : Submodule S W)
    (U : Submodule K V) (T : Submodule F W) : ℤ :=
  localDegree α (latticeBaseChange S K F (saturated L U)) (saturated M T)

theorem divisorDegree_eq [Module.Flat O S] (α : (F ⊗[K] V) ≃ₗ[F] W)
    (L : Submodule O V) (M : Submodule S W) (U : Submodule K V) (T : Submodule F W) :
    divisorDegree α L M U T =
      localDegree α (saturated (latticeBaseChange S K F L) (U.baseChange F)) (saturated M T) := by
  rw [divisorDegree, latticeBaseChange_saturated]

section Aux

private theorem divisorDegree_transport [Module.Flat O S] (α : (F ⊗[K] V) ≃ₗ[F] W)
    (L : Submodule O V) (M : Submodule S W) {U : Submodule K V} {T : Submodule F W}
    (h : (U.baseChange F).map α.toLinearMap = T) :
    divisorDegree α L M U T =
      relativeDegree (saturated ((latticeBaseChange S K F L).map
        (α.toLinearMap.restrictScalars S)) T) (saturated M T) := by
  rw [divisorDegree_eq, localDegree_eq, map_saturated, h]

private theorem correction_transport (α : (F ⊗[K] V) ≃ₗ[F] W) (N : Submodule S (F ⊗[K] V))
    (T T' : Submodule F (F ⊗[K] V)) :
    correction (N.map (α.toLinearMap.restrictScalars S)) (T.map α.toLinearMap)
      (T'.map α.toLinearMap) = correction N T T' := by
  rw [correction, correction, ← Submodule.map_sup, ← map_saturated, ← map_saturated,
    ← map_saturated, ← Submodule.map_sup, colength_eq, colength_eq,
    TauCeti.length_quotient_comap_subtype_map (show Function.Injective
      (α.toLinearMap.restrictScalars S) from α.injective)]

end Aux

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Equation (IV.2.3.2.2) for one comparison. The map of DVRs is `algebraMap O S`,
compatible with `algebraMap K F`. The two stability equalities are on generic fibres.
No integrality of the comparison is required. -/
theorem localDeterminant_cancellation {z : O} (hz : Irreducible z)
    (hf : Irreducible (algebraMap O S z)) (α : (F ⊗[K] V) ≃ₗ[F] W)
    (L : Submodule O V) (M : Submodule S W) [L.IsFullLattice K] [M.IsFullLattice F]
    {U U' : Submodule K V} {T T' : Submodule F W}
    (h : (U.baseChange F).map α.toLinearMap = T)
    (h' : (U'.baseChange F).map α.toLinearMap = T') :
    divisorDegree α L M (U ⊔ U') (T ⊔ T') + divisorDegree α L M (U ⊓ U') (T ⊓ T') -
      divisorDegree α L M U T - divisorDegree α L M U' T' =
      (correction L U U' : ℤ) - correction M T T' := by
  have := flat_of_uniformizer hz hf
  have := latticeBaseChange_full (K := K) (S := S) (F := F) L
  have := isFullLattice_map (latticeBaseChange S K F L) α.toLinearMap α.surjective
  have hs : ((U ⊔ U').baseChange F).map α.toLinearMap = T ⊔ T' := by
    rw [baseChange_sup, Submodule.map_sup, h, h']
  have hi : ((U ⊓ U').baseChange F).map α.toLinearMap = T ⊓ T' := by
    rw [baseChange_inf, Submodule.map_inf _ α.injective, h, h']
  have hc := relativeDegree_cancellation
    ((latticeBaseChange S K F L).map (α.toLinearMap.restrictScalars S)) M T T'
  have he : correction ((latticeBaseChange S K F L).map (α.toLinearMap.restrictScalars S)) T T' =
      correction L U U' := by
    rw [← h, ← h', correction_transport, correction_baseChange hz hf]
  rw [he] at hc
  rw [divisorDegree_transport α L M hs, divisorDegree_transport α L M hi,
    divisorDegree_transport α L M h, divisorDegree_transport α L M h']
  exact hc

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
An integral isomorphism gives degree zero on each stable pair. -/
theorem divisorDegree_of_map_eq [Module.Flat O S] (α : (F ⊗[K] V) ≃ₗ[F] W)
    {L : Submodule O V} {M : Submodule S W}
    (he : (latticeBaseChange S K F L).map (α.toLinearMap.restrictScalars S) = M)
    {U : Submodule K V} {T : Submodule F W} (h : (U.baseChange F).map α.toLinearMap = T) :
    divisorDegree α L M U T = 0 := by
  rw [divisorDegree_transport α L M h, he, relativeDegree_self]

/-- The two dimensions in the pole estimate agree by stability. -/
theorem stable_finrank (α : (F ⊗[K] V) ≃ₗ[F] W) {U : Submodule K V} {T : Submodule F W}
    (h : (U.baseChange F).map α.toLinearMap = T) : finrank F T = finrank K U := by
  rw [← (α.ofSubmodules _ _ h).finrank_eq, ← (toBaseChange.toLinearEquiv F U).finrank_eq,
    Module.finrank_baseChange]

/-- Paper: Complete Lemma IV.2.3.2.1 (local determinant identity), pp. 416-417.
Uniform degree bounds for all stable pairs of subspaces at a fixed comparison. -/
theorem divisorDegree_pole_bounds {z : O} (hz : Irreducible z)
    (hf : Irreducible (algebraMap O S z)) (α : (F ⊗[K] V) ≃ₗ[F] W)
    (L : Submodule O V) (M : Submodule S W) [L.IsFullLattice K] [M.IsFullLattice F]
    {π : S} (hπ : Irreducible π) {k m : ℕ}
    (hk : ∀ x ∈ latticeBaseChange S K F L, π ^ k • α x ∈ M)
    (hm : ∀ y ∈ M, π ^ m • α.symm y ∈ latticeBaseChange S K F L)
    {U : Submodule K V} {T : Submodule F W} (h : (U.baseChange F).map α.toLinearMap = T) :
    -(finrank F T : ℤ) * m ≤ divisorDegree α L M U T ∧
      divisorDegree α L M U T ≤ (finrank F T : ℤ) * k := by
  have := flat_of_uniformizer hz hf
  have := latticeBaseChange_full (K := K) (S := S) (F := F) L
  rw [divisorDegree_eq]
  exact localDegree_pole_bounds α _ M hπ hk hm h

end BaseChange

end Masullo.PartIV.Shtukas.HN
