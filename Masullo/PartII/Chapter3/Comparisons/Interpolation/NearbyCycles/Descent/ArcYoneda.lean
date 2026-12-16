module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcNerve

/-! Complete II.3.8.4.1. Free abelian Yoneda for the presheaf
represented by a ring, in the chosen coefficient universe. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C]

/-- The free abelian presheaf of affine points. -/
@[expose] public def ab (B : C) : Cᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  represented B ⋙ Global.linearize

/-- The induced map from precomposition. -/
@[expose] public def abMap {B D : C} (g : B ⟶ D) : ab D ⟶ ab B :=
  Functor.whiskerRight (pre g) _

private def basis (B : C) (U : Cᵒᵖᵒᵖ) (x : B ⟶ U.unop.unop) : (ab B).obj U :=
  FreeAddCommGroup.of (ULift.up x)

private theorem on_basis (B : C) (U : Cᵒᵖᵒᵖ) {Z : AddCommGrpCat.{u+1}}
    {f g : (ab B).obj U ⟶ Z} (h : ∀ x, f (basis B U x) = g (basis B U x)) : f = g :=
  AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext f.hom g.hom (fun x ↦ h x.down))

variable (B : C) (A : Cᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1})

private def component (x : A.obj (op (op B))) (U : Cᵒᵖᵒᵖ) : (ab B).obj U ⟶ A.obj U :=
  AddCommGrpCat.ofHom (FreeAddCommGroup.lift (fun v ↦ A.map v.down.op.op x))

private theorem value (x : A.obj (op (op B))) (U : Cᵒᵖᵒᵖ) (v : B ⟶ U.unop.unop) :
    component B A x U (basis B U v) = A.map v.op.op x :=
  FreeAddCommGroup.lift_apply_of (fun w : ULift.{u+1} (B ⟶ U.unop.unop) ↦
    A.map w.down.op.op x) (ULift.up v)

private def extend (x : A.obj (op (op B))) : ab B ⟶ A where
  app U := component B A x U
  naturality U V g := by
    apply on_basis B U
    intro v
    change component B A x V (basis B V (v ≫ g.unop.unop)) =
      A.map g (component B A x U (basis B U v))
    rw [value, value, op_comp, op_comp, A.map_comp]
    rfl

/-- A natural transformation is given by its value at the identity. -/
public def evaluationEquiv : (ab B ⟶ A) ≃+ A.obj (op (op B)) where
  toFun f := f.app _ (basis B _ (𝟙 B))
  invFun x := extend B A x
  left_inv f := by
    apply NatTrans.ext
    funext U
    apply on_basis B U
    intro v
    refine (value B A _ U v).trans ?_
    have eq := ConcreteCategory.congr_hom (f.naturality v.op.op) (basis B _ (𝟙 B))
    have h : (ab B).map v.op.op (basis B _ (𝟙 B)) = basis B U v :=
      congrArg (basis B U) (Category.id_comp v)
    rw [ConcreteCategory.comp_apply, h] at eq
    exact eq.symm
  right_inv x := by
    refine (value B A x (op (op B)) (𝟙 B)).trans ?_
    rw [op_id, op_id, A.map_id]
    rfl
  map_add' _ _ := rfl

/-- Naturality in the representing ring. -/
public theorem evaluation_pre {D : C} (g : B ⟶ D) (f : ab B ⟶ A) :
    evaluationEquiv D A (abMap g ≫ f) = A.map g.op.op (evaluationEquiv B A f) := by
  have eq := ConcreteCategory.congr_hom (f.naturality g.op.op) (basis B _ (𝟙 B))
  refine Eq.trans ?_ eq
  exact congrArg (fun v ↦ f.app _ (basis B (op (op D)) v))
    ((Category.comp_id g).trans (Category.id_comp g).symm)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
