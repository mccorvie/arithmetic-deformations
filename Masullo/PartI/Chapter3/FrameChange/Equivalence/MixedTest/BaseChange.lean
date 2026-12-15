module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Complete, Part I, Chapter 3.

ADII v1 §9.5, pp. 29–30, Complete I.3.5.7, p. 112.
Scalar extension of a single integral comparison on the mixed envelope
along its unique structural map to a test. -/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTest
open CategoryTheory ModuleCat

section BaseChange

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- The generator 1 ⊗ v of extension of scalars. -/
@[expose] public def gen (a : A →+* B) (M : ModuleCat.{0} A) (v : M) : (extendScalars a).obj M :=
  (extendRestrictScalarsAdj.{0,0,0} a).unit.app M v

/-- Scalar change on an extended module, written for a specified composite. -/
public def push {a : A →+* B} {b : A →+* C} (f : B →+* C)
    (e : f.comp a = b) (M : ModuleCat.{0} A) :
    (extendScalars a).obj M ⟶ (restrictScalars f).obj ((extendScalars b).obj M) := by
  subst b
  exact (extendRestrictScalarsAdj f).unit.app _ ≫
    (restrictScalars f).map ((extendScalarsComp a f).inv.app M)

private theorem comp_gen (a : A →+* B) (f : B →+* C) (M : ModuleCat.{0} A) (v : M) :
    (extendScalarsComp a f).hom.app M (gen (f.comp a) M v) = gen f _ (gen a M v) :=
  extendScalarsComp_hom_app_one_tmul a f M v

/-- Scalar change fixes the generating vector. -/
public theorem push_gen {a : A →+* B} {b : A →+* C} (f : B →+* C)
    (e : f.comp a = b) (M : ModuleCat.{0} A) (v : M) :
    push f e M (gen a M v) = gen b M v := by
  subst b
  change (extendScalarsComp a f).inv.app M (gen f _ (gen a M v)) = gen (f.comp a) M v
  rw [← comp_gen, ← ModuleCat.comp_apply, Iso.hom_inv_id_app]
  rfl

/-- Apply scalar change as an ordinary function so that iterated changes
can be compared without transporting restriction-of-scalars structures. -/
@[expose] public def changeScalars {a : A →+* B} {b : A →+* C} (f : B →+* C)
    (e : f.comp a = b) (M : ModuleCat.{0} A) :
    (extendScalars a).obj M → (extendScalars b).obj M := push f e M

/-- Scalar change for a composite agrees with successive scalar changes. -/
public theorem changeScalars_comp {a : A →+* B} {b : A →+* C} {c : A →+* D}
    (f : B →+* C) (g : C →+* D) (e : f.comp a = b) (e' : g.comp b = c)
    (e'' : (g.comp f).comp a = c) (M : ModuleCat.{0} A) (x : (extendScalars a).obj M) :
    changeScalars (g.comp f) e'' M x = changeScalars g e' M (changeScalars f e M x) := by
  have he : push (g.comp f) e'' M = push f e M ≫ (restrictScalars f).map (push g e' M) := by
    apply ExtendScalars.hom_ext
    intro v
    change push (g.comp f) e'' M (gen a M v) = push g e' M (push f e M (gen a M v))
    rw [push_gen, push_gen, push_gen]
  exact congrArg (fun u => u x) he

variable {I : Type 1} [Category.{0} I] {H K : I ⥤ ModuleCat.{0} A}
  {a b : A →+* B} {a' b' : A →+* C}

/-- Pull an isomorphism of extended functors along a ring map. -/
public def pull (f : B →+* C) (ha : f.comp a = a') (hb : f.comp b = b')
    (e : H ⋙ extendScalars b ≅ K ⋙ extendScalars a) :
    H ⋙ extendScalars b' ≅ K ⋙ extendScalars a' := by
  subst a' b'
  exact Functor.isoWhiskerLeft H (extendScalarsComp b f) ≪≫ Functor.isoWhiskerRight e (extendScalars f) ≪≫
    Functor.isoWhiskerLeft K (extendScalarsComp a f).symm

/-- Formula for the pullback on generators. -/
public theorem pull_gen (f : B →+* C) (ha : f.comp a = a') (hb : f.comp b = b')
    (e : H ⋙ extendScalars b ≅ K ⋙ extendScalars a) (X : I) (v : H.obj X) :
    (pull f ha hb e).hom.app X (gen b' _ v) =
      changeScalars f ha _ (e.hom.app X (gen b _ v)) := by
  subst a' b'
  change (extendScalarsComp a f).inv.app (K.obj X)
    ((extendScalars f).map (e.hom.app X)
      ((extendScalarsComp b f).hom.app (H.obj X) (gen (f.comp b) _ v))) = _
  rw [comp_gen]
  rfl

/-- Inverse formula for the pullback on generators. -/
public theorem pull_inv_gen (f : B →+* C) (ha : f.comp a = a') (hb : f.comp b = b')
    (e : H ⋙ extendScalars b ≅ K ⋙ extendScalars a) (X : I) (v : K.obj X) :
    (pull f ha hb e).inv.app X (gen a' _ v) =
      changeScalars f hb _ (e.inv.app X (gen a _ v)) := by
  subst a' b'
  exact pull_gen f rfl rfl e.symm X v

end BaseChange

end Masullo.ADII.Scholze.MixedTest
