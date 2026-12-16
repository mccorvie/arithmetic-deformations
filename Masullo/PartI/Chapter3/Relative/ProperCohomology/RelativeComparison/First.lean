module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Ordinary
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Surjection
import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.FirstRing
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Relative comparison at finite precision

ADII, Theorem 9.3.1 and Corollary 9.3.2. Complete, Theorem I.3.5.5.1,
pp. 107–108, especially (I.3.5.5.2). At precision one the Taylor map
agrees on the whole special nerve with the scalar extension of ordered
evaluation on the PD diagonal. The latter reads just the factorial
residue of level `2^n` in degree `n` at every finite presentation.
This allows the polynomial calculation to pass to the completion.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory
open scoped TensorProduct Simplicial

section Comparison

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

namespace Precision

open Hab RelativeNerve
open RelFrame.Precision (gen gen_smul)

variable (E : (smoothAlgebras R).FullSubcategory)
local notation "SN" => Functor.obj (specialModules F) E
local notation "SX[" n "]" => Functor.obj (SN) ⦋n⦌
local notation "DX[" n "]" => HomologicalComplex.X (Functor.obj (relDeRham R) E) n
local notation "f₁" => ratPrecMap R 1
local notation "g₁" => RingHom.comp (f₁) (constIncl R)
local notation "extC(" u ")" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

section Evaluation

local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "H" => algebraMap S Habiro h
local notation "T[" n "]" => (Functor.obj (Functor.obj (expandedNerve F) E) ⦋n⦌ : CommAlgCat Habiro)

private def specialForms (n : ℕ) : T[n] →+ ↥(DX[n]) :=
  (SpecialComparison.onLabels F E n).toAddMonoidHom.comp
    (specializeAt F E ⦋n⦌).toAddMonoidHom

private theorem specialForms_stage (n : ℕ) (V : generators F E)
    (x : (toric F V ⦋n⦌).habiroEnvelope) :
    specialForms F E n (insertStage F V ⦋n⦌ x) =
      SpecialComparison.forms F E n
        (SpecialComparison.evaluate F V ⦋n⦌ (stageSpecialize F V ⦋n⦌ x)) := by
  apply congrArg (SpecialComparison.forms F E n)
  have he : specializeAt F E ⦋n⦌ (insertStage F V ⦋n⦌ x) =
      SpecialComparison.stageι F ⦋n⦌ V (stageSpecialize F V ⦋n⦌ x) :=
    (specializeAt_expand F E ⦋n⦌ ((RelativeNerve.inclusion F V).app ⦋n⦌ x)).trans
      (SpecialComparison.stageι_specialize F ⦋n⦌ V x).symm
  exact (congrArg (SpecialComparison.fibreEvaluation F E ⦋n⦌) he).trans
    (SpecialComparison.fibreEvaluation_stage F ⦋n⦌ V _)

private theorem specialForms_bounded (n : ℕ) : Bounded F E ⦋n⦌ (specialForms F E n) := by
  refine ⟨⟨1, fun x => ?_⟩, fun V => ⟨2^n, fun x y e => ?_⟩⟩
  · rw [pow_one]
    refine (congrArg (SpecialComparison.onLabels F E n) ?_).trans
      (map_zero (SpecialComparison.onLabels F E n))
    apply (specializeAt_eq_zero F E ⦋n⦌ _).mpr
    exact ⟨x, (relativeNerve_h_smul F E ⦋n⦌ x).trans (Algebra.smul_def H x)⟩
  · dsimp only
    rw [specialForms_stage, specialForms_stage]
    apply SpecialComparison.forms_level
    apply SpecialComparison.readLevel_map (SpecialComparison.evaluatePD F V ⦋n⦌)
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val (2^n))
    exact (stageSpecialize_residue F V ⦋n⦌ x _ z hz.symm).trans
      (stageSpecialize_residue F V ⦋n⦌ y _ z (e.symm.trans hz.symm)).symm

private theorem comparison_slot (n : ℕ) (i : Fin (n+1)) (xs : List E.obj) :
    (((SpecialComparison.comparison F).app E).app ⦋n⦌).hom
        (specializeAt F E ⦋n⦌ (slot F E n i xs)) =
      SpecialComparison.vertex F E ⦋n⦌ i xs.prod := by
  have hl (x : E.obj) : specializeAt F E ⦋n⦌ (label F E n i x) =
      SpecialComparison.label F E n i x :=
    specializeAt_expand F E ⦋n⦌ (nerveY F E ⦋n⦌ i x)
  let u : T[n] →+* ((SpecialComparison.diagonalAlgebras F).obj E).obj ⦋n⦌ :=
    (((SpecialComparison.comparison F).app E).app ⦋n⦌).hom.toRingHom.comp
      (specializeAt F E ⦋n⦌)
  have hu (x : E.obj) : u (label F E n i x) = SpecialComparison.vertex F E ⦋n⦌ i x :=
    (congrArg (((SpecialComparison.comparison F).app E).app ⦋n⦌) (hl x)).trans
      (SpecialComparison.comparison_label F E i x)
  change u (slot F E n i xs) = _
  simp only [slot, map_list_prod, List.map_map, Function.comp_def, hu]

private theorem specialForms_word {n : ℕ} (r : A) (x : Fin (n+1) → List E.obj) :
    specialForms F E n (word F E r x) =
      constAug R r • (show ↥(DX[n]) from wedge E (fun i => (x i).prod)) := by
  have hs : specializeAt F E ⦋n⦌ (word F E r x) =
      constAug R r • specializeAt F E ⦋n⦌ (∏ i, slot F E n i (x i)) := by
    erw [word, map_mul, specializeAt_scalars]
    rfl
  have hw : (((SpecialComparison.comparison F).app E).app ⦋n⦌).hom
      (specializeAt F E ⦋n⦌ (∏ i, slot F E n i (x i))) =
      SpecialComparison.word F E (fun i => (x i).prod) := by
    erw [map_prod, map_prod]
    exact Finset.prod_congr rfl (fun i _ => comparison_slot F E n i (x i))
  change SpecialComparison.onLabels F E n (specializeAt F E ⦋n⦌ _) = _
  rw [hs, map_smul]
  exact congrArg (constAug R r • ·) ((congrArg (SpecialComparison.forms F E n) hw).trans
    (SpecialComparison.forms_word F E (fun i => (x i).prod)))

end Evaluation

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. At precision one, evaluation
of every special cochain is the rational image of its ordered PD form. -/
theorem ordered_eq_onLabels (n : ℕ) (z : ↥(SX[n])) :
    ordered F E n z = gen g₁ DX[n] (SpecialComparison.onLabels F E n z) := by
  obtain ⟨y, rfl⟩ := specializeAt_surjective F E ⦋n⦌ z
  let : Module ℚ ((ModuleCat.extendScalars g₁).obj DX[n]) := Module.compHom _ (rational R 1)
  erw [ordered_specialize]
  refine word_ext F (forms F E f₁ (rational R 1) (parameter_nilpotent R 1) n)
    ((gen g₁ DX[n]).comp (specialForms F E n))
    (forms_bounded F E f₁ (rational R 1) (parameter_nilpotent R 1) n)
    (bounded_comp F (specialForms_bounded F E n) (gen g₁ DX[n])) ?_ y
  intro r x
  rw [forms_word, AddMonoidHom.comp_apply, specialForms_word, gen_smul]
  exact congrArg (fun a => a • gen g₁ DX[n] (wedge E (fun i => (x i).prod)))
    (RingHom.congr_fun (first_factors R) r).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. After restricting to the
normalized complex, the precision-one comparison is the scalar extension
of the special comparison, as an equality of cochain maps. -/
theorem inclusion_ordinary :
    (extC(g₁)).map ((inclusion R).app (SN)) ≫ (ordinary F).app E =
      (extC(g₁)).map ((SpecialComparison.specialToForms F).app E) := by
  ext n : 1
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  change ordinaryDegree F E n (gen g₁ _ (((inclusion R).app (SN)).f n z)) =
    gen g₁ DX[n] (((SpecialComparison.specialToForms F).app E).f n z)
  erw [inclusion_val, ordinaryDegree_gen, ordered_eq_onLabels,
    SpecialComparison.specialToForms_apply]

section Flat

private theorem extend_quasiIso {P Q : Type} [CommRing P] [CommRing Q]
    (a : P →+* Q) (ha : a.Flat) {X Y : CochainComplex (ModuleCat.{0} P) ℕ}
    (u : X ⟶ Y) (hu : QuasiIso u) : QuasiIso ((extC(a)).map u) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat ha
  have : (ModuleCat.extendScalars.{0,0,0} a).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).isLeftAdjoint
  exact HomologicalComplex.quasiIso_map_of_preservesHomology u (ModuleCat.extendScalars a)

end Flat

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The ordered comparison on
alternating special cochains is a quasi-isomorphism after rationalization. -/
theorem ordinary_quasiIso : QuasiIso ((ordinary F).app E) := by
  have := extend_quasiIso g₁ (first_flat R) _ (inclusion_quasiIso (SN))
  rw [← quasiIso_iff_comp_left ((extC(g₁)).map ((inclusion R).app (SN))), inclusion_ordinary]
  exact extend_quasiIso g₁ (first_flat R) _ (SpecialComparison.specialToForms_quasiIso F E)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The Taylor comparison in
(I.3.5.5.2) at precision one is a quasi-isomorphism. -/
theorem first_quasiIso : QuasiIso ((finiteComparison F 1).app E) :=
  (ordinary_iff F E).mpr (ordinary_quasiIso F E)

end Precision

end Comparison

end Masullo.ADII.Scholze.RelativeTotal
