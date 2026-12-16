module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceNerve

/-! Complete II.3.8.4.1. Functions on tuples of lifts on every
refinement of the current test. Compatibility is imposed before
taking alternating cochains or passing to a derived category. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open CategoryTheory
universe u

/-- Enlarge the universe to accommodate all the refinements of one test. -/
@[expose] public def upper : CommRingCat.{u} ⥤ CommRingCat.{u+1} where
  obj R := CommRingCat.of (ULift.{u+1} R)
  map f := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    (f.hom.comp ULift.ringEquiv.toRingHom))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C : Type (u+1)} [Category.{u} C] (V : C ⥤ Type u) (A : C ⥤ CommRingCat.{u})

/-- Compatible families of functions on tuples of choices over X. -/
@[expose] public def compatible (X : C) (a : SimplexCategory) :
    Subring (∀ Y : C, (X ⟶ Y) → (Fin (a.len+1) → V.obj Y) → A.obj Y) where
  carrier := {s | ∀ (Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (v : Fin (a.len+1) → V.obj Y),
    (A.map g).hom (s Y f v) = s Z (f ≫ g) (fun i ↦ V.map g (v i))}
  one_mem' := fun _ _ _ g _ ↦ map_one (A.map g).hom
  zero_mem' := fun _ _ _ g _ ↦ map_zero (A.map g).hom
  add_mem' := by
    intro x y hx hy Y Z f g v
    exact (map_add (A.map g).hom _ _).trans
      (congrArg₂ (· + ·) (hx Y Z f g v) (hy Y Z f g v))
  mul_mem' := by
    intro x y hx hy Y Z f g v
    exact (map_mul (A.map g).hom _ _).trans
      (congrArg₂ (· * ·) (hx Y Z f g v) (hy Y Z f g v))
  neg_mem' := by
    intro x hx Y Z f g v
    exact (map_neg (A.map g).hom _).trans (congrArg Neg.neg (hx Y Z f g v))

variable {V A} {X Y : C} {a b : SimplexCategory}

/-- Project to a given tuple on one refinement. -/
@[expose] public def value (V : C ⥤ Type u) (A : C ⥤ CommRingCat.{u}) (a : SimplexCategory)
    (f : X ⟶ Y) (v : Fin (a.len+1) → V.obj Y) : compatible V A X a →+* A.obj Y where
  toFun s := s.val Y f v
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The projections detect equality. -/
public theorem ext {s t : compatible V A X a}
    (h : ∀ (Y : C) (f : X ⟶ Y) (v : Fin (a.len+1) → V.obj Y),
      value V A a f v s = value V A a f v t) : s = t :=
  Subtype.ext (funext fun Y ↦ funext fun f ↦ funext (h Y f))

/-- Assemble a compatible system of ring maps. -/
@[expose] public def assemble {R : Type*} [CommRing R] (V : C ⥤ Type u)
    (A : C ⥤ CommRingCat.{u}) (X : C) (a : SimplexCategory)
    (r : ∀ (Y : C), (X ⟶ Y) → (Fin (a.len+1) → V.obj Y) → R →+* A.obj Y)
    (hr : ∀ Y Z (f : X ⟶ Y) (g : Y ⟶ Z) v x,
      (A.map g).hom (r Y f v x) = r Z (f ≫ g) (fun i ↦ V.map g (v i)) x) :
    R →+* compatible V A X a where
  toFun x := ⟨fun Y f v ↦ r Y f v x, fun Y Z f g v ↦ hr Y Z f g v x⟩
  map_one' := ext fun Y f v ↦ map_one (r Y f v)
  map_zero' := ext fun Y f v ↦ map_zero (r Y f v)
  map_add' x y := ext fun Y f v ↦ map_add (r Y f v) x y
  map_mul' x y := ext fun Y f v ↦ map_mul (r Y f v) x y

variable (V A)

/-- Refining X acts by precomposition on the refinements indexing the family. -/
@[expose] public def restrict (a : SimplexCategory) (f : X ⟶ Y) :
    compatible V A X a →+* compatible V A Y a :=
  assemble V A Y a (fun _ g v ↦ value V A a (f ≫ g) v) (by
    intro Z W g h v s
    rw [← Category.assoc]
    exact s.property Z W (f ≫ g) h v)

/-- A simplex operator pulls back the tuple. -/
@[expose] public def simplex (X : C) (θ : a ⟶ b) :
    compatible V A X a →+* compatible V A X b :=
  assemble V A X b (fun _ f v ↦ value V A a f (v ∘ θ.toOrderHom))
    (fun Y Z f g v s ↦ s.property Y Z f g (v ∘ θ.toOrderHom))

/-- The cosimplicial family at one object. -/
@[expose] public def resolution (X : C) : CosimplicialObject CommRingCat.{u+1} where
  obj a := CommRingCat.of (compatible V A X a)
  map θ := CommRingCat.ofHom (simplex V A X θ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A strict functor of test objects. -/
@[expose] public def diagram : C ⥤ CosimplicialObject CommRingCat.{u+1} where
  obj X := resolution V A X
  map f :=
    { app := fun a ↦ CommRingCat.ofHom (restrict V A a f)
      naturality := fun _ _ _ ↦ rfl }
  map_id X := by
    apply NatTrans.ext
    funext a
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    apply ext
    intro Y f v
    change value V A a (𝟙 X ≫ f) v s = value V A a f v s
    rw [Category.id_comp]
  map_comp f g := by
    apply NatTrans.ext
    funext a
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    apply ext
    intro Y h v
    change value V A a ((f ≫ g) ≫ h) v s = value V A a (f ≫ g ≫ h) v s
    rw [Category.assoc]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
