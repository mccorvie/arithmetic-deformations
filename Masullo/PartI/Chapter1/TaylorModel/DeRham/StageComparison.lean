module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageHomotopy
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageReduction

/-! Proposition I.1.7.2.1, p. 50. The two descriptions of the
special fibre have identical simplex operators. The section and its
homotopy thus apply to the actual reduced stage evaluation. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory AlgebraicTopology Limits
open scoped Simplicial

variable (A : smoothRings.FullSubcategory) (V : generatingSets A.obj)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat ℤ)

private def blocksComparison : specialBlocks (stage A V) ≅ completedStage A V :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b u
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨z, rfl⟩ := (specialize_exact ((stage A V).blocks a.len)).1 x
    exact (specialBlocks_map (stage A V) u z).trans
      (completedStage_map_specialize A V u z).symm)

private def intMap (M N : ModuleCat.{0} ℤ) (f : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n x => by
        simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul f ℤ ℤ n x }

private def intIso (M N : ModuleCat.{0} ℤ) (e : M ≃+ N) : M ≅ N :=
  { hom := intMap M N e
    inv := intMap N M e.symm
    hom_inv_id := ModuleCat.hom_ext (LinearMap.ext e.symm_apply_apply)
    inv_hom_id := ModuleCat.hom_ext (LinearMap.ext e.apply_symm_apply) }

private def nerveComparison : completedNerve A ≅ integralNerve A :=
  NatIso.ofComponents (fun a => intIso _ _ (AddEquiv.refl _)) (by
    intro a b u
    exact ModuleCat.hom_ext (LinearMap.ext (completedNerve_map A u)))

/-- Paper: Proposition I.1.7.2.1, p. 50. The normalized specialization at
any finite set of generators computes the classical diagonal nerve. -/
theorem quasiIso_stage_classical :
    QuasiIso (descend (stageEvaluation A V)) := by
  let f := (blocksComparison A V).hom ≫ completedStageEvaluation A V ≫ (nerveComparison A).hom
  apply quasiIso_descend_stageEvaluation A V ((Alt).map f)
  · exact fun n x => completedStageEvaluation_app A V ⦋n⦌ x
  · have := quasiIso_completedStageEvaluation A V (vertex_eq_tensorInclusion A)
    unfold f
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance

/-- Paper: Proposition I.1.7.2.1, p. 50. A common stage for the affine
and normalized special-fibre quasi-isomorphisms. -/
theorem stage_comparisons :
    ∃ V : generatingSets A.obj, QuasiIso (normalizeMap (colimit.ι (stages A) V)) ∧
      QuasiIso (descend (stageEvaluation A V)) := by
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  exact ⟨V, quasiIso_stage A V, quasiIso_stage_classical A V⟩

end Masullo.ADII.Affine.ClassicalCech
