module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestTuples
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Functor

/-! Complete II.3.8.4.1. The augmented complex on free abelian groups
of vertex tuples resolves the constant free abelian group on a point. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial
universe u

/-- Lift the index set to the coefficient universe before applying free. -/
@[expose] public def linearize : Type u ⥤ AddCommGrpCat.{u+1} :=
  uliftFunctor.{u+1,u} ⋙ AddCommGrpCat.free

variable {C : Type (u+1)} [Category.{u} C] (V : C ⥤ Type u)

/-- The functor of tuples in degree a. -/
@[expose] public def row (a : SimplexCategory) : C ⥤ Type u where
  obj X := Fin (a.len+1) → V.obj X
  map f := ↾(fun v i ↦ V.map f (v i))
  map_id X := by rw [V.map_id]; rfl
  map_comp f g := by rw [V.map_comp]; rfl

/-- All tuple functors as one augmented simplicial object. -/
@[expose] public def rows : SimplicialObject.Augmented (C ⥤ Type u) where
  left :=
    { obj := fun a ↦ row V a.unop
      map := fun θ ↦
        { app := fun _ ↦ ↾(fun v ↦ v ∘ θ.unop.toOrderHom)
          naturality := fun _ _ _ ↦ rfl }
      map_id := fun _ ↦ NatTrans.ext rfl
      map_comp := fun _ _ ↦ NatTrans.ext rfl }
  right := (Functor.const C).obj PUnit
  hom :=
    { app := fun _ ↦
        { app := fun _ ↦ ↾(fun _ ↦ PUnit.unit)
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ NatTrans.ext rfl }

/-- The linearized augmented simplicial presheaf. -/
@[expose] public def freeRows :
    SimplicialObject.Augmented (C ⥤ AddCommGrpCat.{u+1}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight _ _ _).obj linearize)).obj (rows V)

private theorem quasiIso_map_augmentation {B D : Type*} [Category* B] [Category* D]
    [Abelian B] [Abelian D] (X : SimplicialObject.Augmented B)
    (F : B ⥤ D) [F.Additive]
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering _ _).obj F).obj X)) :
    QuasiIso ((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X)) := by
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
  apply (quasiIso_iff_comp_right _ v.hom).mp
  rw [h]
  exact (quasiIso_iff_comp_left u.hom (AlternatingFaceMapComplex.ε.app Y)).mpr
    ed.homotopyEquiv.quasiIso_hom

/-- Contractibility on every object gives a quasi-isomorphism of
presheaf complexes. There is no natural choice of a vertex in the proof. -/
public theorem freeRows_quasiIso (h : ∀ X, Nonempty (V.obj X)) :
    QuasiIso (AlternatingFaceMapComplex.ε.app (freeRows V)) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro X
  obtain ⟨i⟩ := h X
  exact quasiIso_map_augmentation (freeRows V) ((evaluation C _).obj X)
    ((extra i).map linearize)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
