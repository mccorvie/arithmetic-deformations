module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDual
public import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Complete II.3.8.4.1. Global sections on marked tests via Hom
out of the constant free presheaf. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite
universe u

variable {C : Type (u+1)} [Category.{u} C]

/-- An injective sheaf gives an injective functor on the category of
tests, since sheafification is exact. -/
public theorem injective {J : GrothendieckTopology Cᵒᵖ} [HasSheafify J AddCommGrpCat.{u+1}]
    (I : Sheaf J AddCommGrpCat.{u+1}) [Injective I] :
    Injective (opOp C ⋙ I.obj) := by
  have hi := (sheafificationAdjunction J AddCommGrpCat.{u+1}).map_injective I (by infer_instance)
  let a := (opOpEquivalence C).symm.toAdjunction.whiskerLeft AddCommGrpCat.{u+1}
  let F := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (unopUnop C)
  have : F.PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    rw [NatTrans.mono_iff_mono_app]
    exact fun Z ↦ (NatTrans.mono_iff_mono_app f).mp hf _
  exact a.map_injective _ hi

variable (A : Cᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1})

private def pt : AddCommGrpCat.{u+1} := Global.linearize.obj PUnit.{u+1}

private def one : pt.{u} := FreeAddCommGroup.of (ULift.up PUnit.unit)

private def component (x : limit (C := AddCommGrpCat.{u+1}) A) (X : C) :
    pt ⟶ A.obj (op (op X)) :=
  AddCommGrpCat.ofHom (FreeAddCommGroup.lift (fun _ ↦ limit.π A (op (op X)) x))

private theorem value (x : limit (C := AddCommGrpCat.{u+1}) A) (X : C) :
    component A x X one = limit.π A (op (op X)) x :=
  FreeAddCommGroup.lift_apply_of (fun _ : ULift.{u+1} PUnit.{u+1} ↦
    limit.π A (op (op X)) x) (ULift.up PUnit.unit)

private def fromSection (x : limit (C := AddCommGrpCat.{u+1}) A) : Global.oneGenerator C ⟶ opOp C ⋙ A where
  app X := component A x X
  naturality X Y f := by
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift_ext
    rintro ⟨⟨⟩⟩
    have eq : (Global.oneGenerator C).map f = 𝟙 (pt.{u}) := Global.linearize.map_id _
    change component A x Y ((Global.oneGenerator C).map f one) = A.map f.op.op (component A x X one)
    erw [eq, ConcreteCategory.id_apply, value, value, limit.w_apply]

private def sectionCone (f : Global.oneGenerator C ⟶ opOp C ⋙ A) : Cone A where
  pt := pt
  π :=
    { app := fun X ↦ f.app X.unop.unop
      naturality := fun X Y g ↦ by
        have he := f.naturality g.unop.unop
        have eq : (Global.oneGenerator C).map g.unop.unop = 𝟙 (pt.{u}) :=
          Global.linearize.map_id _
        rw [eq] at he
        exact he }

/-- Evaluation on the unique generator identifies Hom with the
limit, including its additive structure. -/
public def globalEquiv : limit (C := AddCommGrpCat.{u+1}) A ≃+ (Global.oneGenerator C ⟶ opOp C ⋙ A) where
  toFun := fromSection A
  invFun f := limit.lift A (sectionCone A f) one
  left_inv x := by
    apply Concrete.limit_ext A
    intro X
    exact (limit.lift_π_apply (sectionCone A (fromSection A x)) X one).trans
      (value A x X.unop.unop)
  right_inv f := by
    apply NatTrans.ext
    funext X
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift_ext
    rintro ⟨⟨⟩⟩
    exact (value A _ X).trans (limit.lift_π_apply (sectionCone A f) (op (op X)) one)
  map_add' x y := by
    apply NatTrans.ext
    funext X
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift_ext
    rintro ⟨⟨⟩⟩
    change component A (x+y) X one = component A x X one + component A y X one
    rw [value, value, value]
    exact map_add (limit.π A (op (op X))).hom x y

/-- The limit projection is precisely evaluation on a basis element. -/
public theorem globalEquiv_apply (x : limit (C := AddCommGrpCat.{u+1}) A) (X : C) :
    (globalEquiv A x).app X (FreeAddCommGroup.of (ULift.up PUnit.unit)) =
      limit.π A (op (op X)) x := value A x X

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
