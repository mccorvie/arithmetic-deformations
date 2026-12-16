module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcExtra

/-! Complete II.3.8.4.1. Evaluation of the free resolution on
lifting tests and comparison of augmentation maps under additive functors. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

open HomologicalComplex

/-- One can take the augmented complex either before or after
applying an additive functor when testing for a quasi-isomorphism. -/
public theorem map_iff {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [Abelian D] (F : B ⥤ D) [F.Additive] (X : SimplicialObject.Augmented B) :
    QuasiIso ((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X)) ↔
      QuasiIso (AlternatingFaceMapComplex.ε.app
        (((SimplicialObject.Augmented.whiskering _ _).obj F).obj X)) := by
  let u := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.left
  let v := (singleMapHomologicalComplex F (.down ℕ) 0).app X.right
  let Y := ((SimplicialObject.Augmented.whiskering _ _).obj F).obj X
  have h : (F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫ v.hom =
      u.hom ≫ AlternatingFaceMapComplex.ε.app Y := by
    apply to_single_hom_ext
    erw [comp_f, comp_f, AlternatingFaceMapComplex.ε_app_f_zero]
    change F.map ((AlternatingFaceMapComplex.ε.app X).f 0) ≫ _ = 𝟙 _ ≫ _
    erw [AlternatingFaceMapComplex.ε_app_f_zero, Category.id_comp]
    have hv : v.hom.f 0 = 𝟙 (F.obj X.right) := by
      change ((singleMapHomologicalComplex F (.down ℕ) 0).hom.app X.right).f 0 = _
      rw [singleMapHomologicalComplex_hom_app_self]
      simp [singleObjXSelf, singleObjXIsoOfEq]
    erw [hv, Category.comp_id]
    exact (Category.comp_id _).symm
  rw [← quasiIso_iff_comp_right _ v.hom, h]
  exact quasiIso_iff_comp_left u.hom (AlternatingFaceMapComplex.ε.app Y)

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)

/-- Evaluate the augmented complex of free presheaves at a lifting test. -/
public theorem evaluated {Y : C} (s : Lifts f Y) :
    QuasiIso ((((evaluation _ _).obj (op (op Y))).mapHomologicalComplex _).map
      (AlternatingFaceMapComplex.ε.app (free f))) := by
  apply (map_iff _ _).mpr
  exact ((extra f s).map Global.linearize).homotopyEquiv.quasiIso_hom

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
