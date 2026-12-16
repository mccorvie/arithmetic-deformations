module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentDiagram

/-! Complete II.3.8.4.1. The augmented diagram on all refinements
is natural in the tests and respects endomorphisms of the coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open CategoryTheory
universe u

variable {C : Type (u+1)} [Category.{u} C] (V : C ⥤ Type u) (A : C ⥤ CommRingCat.{u})

/-- Insert functions independent of the vertices. -/
@[expose] public def includeAt (X : C) (a : SimplexCategory) :
    ULift.{u+1} (A.obj X) →+* compatible V A X a :=
  assemble V A X a (fun _ f _ ↦ (A.map f).hom.comp ULift.ringEquiv.toRingHom) (by
    intro Y Z f g v x
    rw [A.map_comp]
    rfl)

/-- The augmentation of the resolution on all refinements. -/
@[expose] public def augmentation :
    (A ⋙ upper) ⋙ Functor.const SimplexCategory ⟶ diagram V A where
  app X :=
    { app := fun a ↦ CommRingCat.ofHom (includeAt V A X a)
      naturality := fun _ _ _ ↦ rfl }
  naturality X Y f := by
    apply NatTrans.ext
    funext a
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply ext
    intro Z g v
    change (A.map g).hom ((A.map f).hom x.down) = (A.map (f ≫ g)).hom x.down
    rw [A.map_comp]
    rfl

/-- Evaluation at a vertex of the original test. -/
@[expose] public def project (X : C) (i : V.obj X) :
    resolution V A X ⟶ (Functor.const SimplexCategory).obj (upper.obj (A.obj X)) where
  app a := CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp (value V A a (𝟙 X) (fun _ ↦ i)))
  naturality _ _ _ := rfl

/-- The evaluation splits the augmentation at each test. -/
public theorem augmentation_project (X : C) (i : V.obj X) :
    (augmentation V A).app X ≫ project V A X i = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change ULift.up ((A.map (𝟙 X)).hom x.down) = x
  rw [A.map_id]
  rfl

/-- Apply the coefficient endomorphism on every refinement. -/
@[expose] public def operate (F : A ⟶ A) : diagram V A ⟶ diagram V A where
  app X :=
    { app := fun a ↦ CommRingCat.ofHom
        (assemble V A X a (fun Y f v ↦ (F.app Y).hom.comp (value V A a f v)) (by
          intro Y Z f g v x
          rw [RingHom.comp_apply, RingHom.comp_apply]
          refine Eq.trans ?_ (congrArg (F.app Z).hom (x.property Y Z f g v))
          exact congrArg (fun k : A.obj Y ⟶ A.obj Z ↦ k.hom (x.val Y f v))
            (F.naturality g).symm))
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := by apply NatTrans.ext; rfl

/-- The augmentation strictly intertwines the two endomorphisms. -/
public theorem augmentation_comm (F : A ⟶ A) :
    Functor.whiskerRight (Functor.whiskerRight F upper) (Functor.const SimplexCategory) ≫
      augmentation V A = augmentation V A ≫ operate V A F := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply ext
  intro Y f v
  exact congrArg (fun k : A.obj X ⟶ A.obj Y ↦ k.hom x.down) (F.naturality f).symm

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
