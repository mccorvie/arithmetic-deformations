module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDual

/-! Complete II.3.8.4.1. Exactness of augmented cochains for
injective coefficients, transported along evaluation isomorphisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

open HomologicalComplex
variable {B : Type*} [Category.{u} B] [Abelian B] (J : B)

/-- Applying an injective object to the alternating face complex gives
the alternating coface complex of the Hom groups. -/
public def dualIso (X : SimplicialObject B) :
    dual J (AlternatingFaceMapComplex.obj X) ≅
      (alternatingCofaceMapComplex _).obj (X.rightOp ⋙ preadditiveYoneda.obj J) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro i _ rfl
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    symm
    have h := CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD
      (X.rightOp ⋙ preadditiveYoneda.obj J)) i
    refine Eq.trans ?_ h.symm
    change (preadditiveYoneda.obj J).map ((AlternatingFaceMapComplex.obj X).d (i+1) i).op = _
    rw [AlternatingFaceMapComplex.obj_d_eq, op_sum, Functor.map_sum]
    simp only [AlternatingCofaceMapComplex.objD, op_zsmul, Functor.map_zsmul]
    rfl)

/-- Exactness for an augmented cochain complex, using an identification
of coefficients in each degree and compatibility with the augmentation. -/
public theorem cochains [Injective J] (X : SimplicialObject.Augmented B)
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app X))
    {A : AddCommGrpCat.{u}} {D : CosimplicialObject AddCommGrpCat.{u}}
    (e : A ≅ (preadditiveYoneda.obj J).obj (op X.right))
    (a : X.left.rightOp ⋙ preadditiveYoneda.obj J ≅ D)
    (f : (CochainComplex.single₀ _).obj A ⟶ (alternatingCofaceMapComplex _).obj D)
    (hf : f.f 0 = e.hom ≫ (preadditiveYoneda.obj J).map (X.hom.app (op ⦋0⦌)).op ≫
      a.hom.app ⦋0⦌) : QuasiIso f := by
  have eq : f = (dualSingle J e).hom ≫ dualMap J (AlternatingFaceMapComplex.ε.app X) ≫
      (dualIso J X.left).hom ≫ (alternatingCofaceMapComplex _).map a.hom := by
    apply from_single_hom_ext
    erw [hf, comp_f, comp_f, comp_f, dualSingle_zero]
    change _ = e.hom ≫ (preadditiveYoneda.obj J).map
      ((AlternatingFaceMapComplex.ε.app X).f 0).op ≫ 𝟙 _ ≫ a.hom.app ⦋0⦌
    erw [AlternatingFaceMapComplex.ε_app_f_zero, Category.id_comp]
  rw [eq]
  have := dual_quasiIso J (AlternatingFaceMapComplex.ε.app X)
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
