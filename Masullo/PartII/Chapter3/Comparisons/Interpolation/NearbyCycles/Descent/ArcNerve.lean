module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestAugmentation
public import Mathlib.AlgebraicTopology.CechNerve

/-! Complete II.3.8.4.1. Linearizing the augmented Čech conerve
as a complex of presheaves on the opposite site. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)

/-- The presheaf of points on the affine site. -/
@[expose] public def represented (B : C) : Cᵒᵖᵒᵖ ⥤ Type u :=
  unopUnop C ⋙ coyoneda.obj (op B)

/-- Maps to the representing rings act by precomposition. -/
@[expose] public def pre {B D : C} (g : B ⟶ D) : represented D ⟶ represented B :=
  Functor.whiskerLeft _ (coyoneda.map g.op)

/-- The augmented simplicial presheaf represented by the conerve. -/
@[expose] public def nerve : SimplicialObject.Augmented (Cᵒᵖᵒᵖ ⥤ Type u) where
  left := f.cechConerve.op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (unopUnop C)
  right := represented f.left
  hom :=
    { app := fun a ↦ pre (f.augmentedCechConerve.hom.app a.unop)
      naturality := by
        intro a b θ
        apply NatTrans.ext
        funext U
        ext x
        change f.augmentedCechConerve.hom.app b.unop ≫ f.cechConerve.map θ.unop ≫ x =
          f.augmentedCechConerve.hom.app a.unop ≫ x
        have h := f.augmentedCechConerve.hom.naturality θ.unop
        change 𝟙 _ ≫ _ = _ at h
        rw [Category.id_comp] at h
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) h.symm) }

/-- Free abelian presheaves on all simplices, including the augmentation. -/
@[expose] public def free :
    SimplicialObject.Augmented (Cᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight _ _ _).obj Global.linearize)).obj (nerve f)

/-- The simplicial set of points over a fixed test. -/
@[expose] public def values (Y : C) : SimplicialObject.Augmented (Type u) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((evaluation _ _).obj (op (op Y)))).obj (nerve f)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
