module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechContraction

/-! Complete II.3.8.4.1. Embedding any additive presheaf into the
product of its coinduced presheaves of sections. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (A : C ⥤ AddCommGrpCat.{u+1})

/-- The presheaf of all families indexed by arrows out of the test.
There is no compatibility imposed on the family. -/
@[expose] public def families : C ⥤ AddCommGrpCat.{u+1} where
  obj Z := AddCommGrpCat.of (∀ T : C, (Z ⟶ T) → A.obj T)
  map g := AddCommGrpCat.ofHom
    { toFun := fun t T h ↦ t T (g ≫ h)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_id Z := by
    apply ConcreteCategory.hom_ext
    intro t
    funext T h
    exact congrArg (t T) (Category.id_comp h)
  map_comp g k := by
    apply ConcreteCategory.hom_ext
    intro t
    funext T h
    exact congrArg (t T) (Category.assoc g k h)

/-- Take all images of a section. -/
@[expose] public def intoFamilies : A ⟶ families A where
  app Z := AddCommGrpCat.ofHom
    { toFun := fun x T h ↦ A.map h x
      map_zero' := by funext T h; exact map_zero (A.map h).hom
      map_add' := by intro x y; funext T h; exact map_add (A.map h).hom x y }
  naturality Z W g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext T h
    exact (ConcreteCategory.congr_hom (A.map_comp g h) x).symm

/-- Evaluation at the identity detects a section. -/
public theorem intoFamilies_mono : Mono (intoFamilies A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro Z
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  intro x y e
  have h : A.map (𝟙 Z) x = A.map (𝟙 Z) y := congrFun (congrFun e Z) (𝟙 Z)
  rwa [A.map_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
