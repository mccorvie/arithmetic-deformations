module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Labels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Complete, Part I, Chapter 3.

ADII v1, Corollary 9.3.2, pp. 27–28. Base classes in degree zero
and a check that the connection on cohomology is nonzero. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory AlgebraicTopology RelNormalization Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

section

variable {B : Type} [CommRing B] (Y : CosimplicialObject (ModuleCat.{0} B))

private theorem inclusion_inj (n : ℕ) : Function.Injective ((RelNormalization.inclusion Y).f n) := by
  intro x y he
  apply Subtype.ext
  exact ((inclusion_apply Y n x).symm.trans he).trans (inclusion_apply Y n y)

private theorem closed_zero (x : term Y 0) (hx : Y.δ 0 x.val = Y.δ 1 x.val) :
    x ∈ ((complex Y).sc 0).g.hom.ker := by
  change (complex Y).d 0 ((ComplexShape.up ℕ).next 0) x = 0
  rw [CochainComplex.next]
  apply inclusion_inj Y 1
  rw [map_zero]
  refine (ConcreteCategory.congr_hom ((RelNormalization.inclusion Y).comm 0 1) x).symm.trans ?_
  erw [ModuleCat.comp_apply, inclusion_apply]
  change (CochainComplex.of.d _ (AlternatingCofaceMapComplex.objD Y) 0 (0 + 1)).hom x.val = 0
  rw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.mpr hx)

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "Y" => taylorModules F E
local notation "K" => Functor.obj (normalized F) E
local notation "A" => (Functor.obj (nerve F E) ⦋0⦌ : CommAlgCat Habiro)
local notation "Ht" => AdicCompletion (taylorIdeal A) A

/-- Evaluation of a degree-zero class in the zeroth Taylor term. -/
def evaluateZero : (K).homology 0 ⟶ (Y).obj ⦋0⦌ :=
  (K).isoHomologyπ₀.inv ≫ (K).iCycles 0 ≫ (RelNormalization.inclusion Y).f 0

/-- Evaluation is injective, since the complex is nonnegative. -/
theorem evaluateZero_injective : Function.Injective (evaluateZero F E) := by
  intro x y he
  apply (ModuleCat.mono_iff_injective ((K).isoHomologyπ₀.inv ≫ (K).iCycles 0)).mp inferInstance
  exact inclusion_inj Y 0 he

/-- Degree-zero evaluation forgets the cocycle condition. -/
theorem evaluateZero_π (z : (K).cycles 0) :
    evaluateZero F E ((K).homologyπ 0 z) = (RelNormalization.inclusion Y).f 0 ((K).iCycles 0 z) :=
  ConcreteCategory.congr_hom
    ((K).isoHomologyπ₀.hom_inv_id_assoc ((K).iCycles 0 ≫ (RelNormalization.inclusion Y).f 0)) z

/-- On the equalizer the derivative is the original common derivative. -/
theorem evaluateZero_D (i : Fin d) (x : (K).homology 0) :
    evaluateZero F E ((affineConnection F E 0).D i x) =
      adicPartial (nervePartial F E ⦋0⦌ i) (evaluateZero F E x) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((K).homologyπ 0)).mp inferInstance x
  erw [affineConnection_D, evaluateZero_π, evaluateZero_π,
    ComplexQConnection.iCycles_D]
  exact (normalizedConnection_D F E 0 i ((K).iCycles 0 z)).trans
    (congrArg (adicPartial (nervePartial F E ⦋0⦌ i)) (inclusion_apply Y 0 _).symm)

private def scalarZero (r : Ah(R)) : term Y 0 := ⟨scalar F E ⦋0⦌ r, Submodule.mem_top⟩

private theorem scalarZero_closed (r : Ah(R)) :
    scalarZero F E r ∈ ((K).sc 0).g.hom.ker :=
  closed_zero Y _ (by
    have h (i : Fin 2) : (Y).δ i (scalarZero F E r).val = scalar F E ⦋1⦌ r :=
      (taylorModules_map F E (SimplexCategory.δ i) _).trans
        (simplex_scalar F E (SimplexCategory.δ i) r)
    exact (h 0).trans (h 1).symm)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The elements
of the étale lift define actual degree-zero classes in the affine model. -/
def scalarClass (r : Ah(R)) : (K).homology 0 :=
  (K).homologyπ 0 (((K).sc 0).moduleCatCyclesIso.inv ⟨_, scalarZero_closed F E r⟩)

/-- The class of a scalar is represented by its common image. -/
theorem evaluateZero_scalarClass (r : Ah(R)) :
    evaluateZero F E (scalarClass F E r) = scalar F E ⦋0⦌ r := by
  rw [scalarClass, evaluateZero_π]
  exact (congrArg ((RelNormalization.inclusion Y).f 0) (ConcreteCategory.congr_hom
    ((K).sc 0).moduleCatCyclesIso_inv_iCycles ⟨_, scalarZero_closed F E r⟩)).trans
    (inclusion_apply Y 0 (scalarZero F E r))

/-- The connection on cohomology extends the étale Jackson operator on scalar classes. -/
theorem scalarClass_D (i : Fin d) (r : Ah(R)) :
    (affineConnection F E 0).D i (scalarClass F E r) =
      scalarClass F E (F.lift.partialOp i r) := by
  apply evaluateZero_injective F E
  erw [evaluateZero_D, evaluateZero_scalarClass, evaluateZero_scalarClass, scalar_partial]

/-- On every nonzero smooth algebra each common derivative on degree-zero
cohomology is nonzero, as witnessed by the corresponding framed coordinate. -/
theorem affineConnection_nonzero [Nontrivial E.obj] (i : Fin d) :
    (affineConnection F E 0).D i (scalarClass F E (F.lift.t i)) ≠ 0 := by
  have : Nontrivial Ht := taylorTerm_nontrivial F E ⦋0⦌
  intro he
  have hv := congrArg (evaluateZero F E) he
  erw [evaluateZero_D, evaluateZero_scalarClass, taylorPartial_t, map_zero] at hv
  exact (one_ne_zero : (1 : Ht) ≠ 0) hv

end Masullo.ADII.Scholze.RelativeNerve
