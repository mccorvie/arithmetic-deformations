module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLegs

/-! Complete II.3.8.4.1. Before sheafification the Čech simplices resolve
the subpresheaf of points which admit a lift. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.Liftable
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)

/-- Only the base points in the image have a nonempty fibre. -/
@[expose] public def points : Cᵒᵖᵒᵖ ⥤ Type u where
  obj U := { x : f.left ⟶ U.unop.unop // ∃ y : f.right ⟶ U.unop.unop, f.hom ≫ y = x }
  map g := ↾fun x ↦ ⟨x.val ≫ g.unop.unop, x.property.elim fun y h ↦
    ⟨y ≫ g.unop.unop, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.unop.unop) h)⟩⟩
  map_id _ := by ext x; exact Category.comp_id _
  map_comp _ _ := by ext x; exact (Category.assoc _ _ _).symm

/-- Inclusion of the points admitting lifts. -/
@[expose] public def incl : points f ⟶ represented f.left where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

variable {Y : C}

/-- All simplices lie over points which admit lifts. -/
@[expose] public def foot {a : SimplexCategory} (x : f.cechConerve.obj a ⟶ Y) :
    (points f).obj (op (op Y)) :=
  ⟨base f x, leg f a 0 ≫ x, (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x) (leg_base f a 0))⟩

/-- Changing the simplex leaves the foot fixed. -/
public theorem foot_map {a b : SimplexCategory} (θ : a ⟶ b) (x : f.cechConerve.obj b ⟶ Y) :
    foot f (f.cechConerve.map θ ≫ x) = foot f x :=
  Subtype.ext (base_map f θ x)

/-- The same Čech simplices with their augmentation restricted to the image. -/
@[expose] public def reduced : SimplicialObject.Augmented (Cᵒᵖᵒᵖ ⥤ Type u) where
  left := (nerve f).left
  right := points f
  hom :=
    { app := fun a ↦
        { app := fun U ↦ ↾(foot f (a := a.unop) (Y := U.unop.unop))
          naturality := by
            intro U V g
            ext x
            exact Subtype.ext (Category.assoc (f.augmentedCechConerve.hom.app a.unop) x g.unop.unop).symm }
      naturality := by
        intro a b θ
        apply NatTrans.ext
        funext U
        exact ConcreteCategory.hom_ext _ _ (fun x ↦ foot_map f θ.unop x) }

/-- Evaluation of the restricted augmentation on a test. -/
@[expose] public def atTest (Y : C) : SimplicialObject.Augmented (Type u) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((evaluation _ _).obj (op (op Y)))).obj (reduced f)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.Liftable
