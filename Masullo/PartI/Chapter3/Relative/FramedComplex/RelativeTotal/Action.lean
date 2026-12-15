module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Strict

/-! The completed polynomial block in Complete, Proposition I.3.5.4.1,
p. 106. Its multiplications are natural endomorphisms. We use the
universal properties of the two derived completions to preserve addition. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits Pretriangulated Hab
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "D" => DerivedCategory (ModuleCat Habiro)

section
variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]

private theorem additive_reflector (G : C ⥤ C) (u : 𝟭 C ⟶ G)
    (hu : ∀ X Y, Function.Injective (fun f : G.obj X ⟶ G.obj Y => u.app X ≫ f)) :
    G.Additive where
  map_add := by
    intro X Y f g
    apply hu
    change u.app X ≫ G.map (f + g) = u.app X ≫ (G.map f + G.map g)
    rw [Preadditive.comp_add, ← u.naturality, ← u.naturality, ← u.naturality]
    exact Preadditive.add_comp _ _ _ _ _ _

/-- Apply an additive functor to a ring of natural endomorphisms. -/
@[expose] def push {J : Type*} [Category* J] (X : J ⥤ C) (G : C ⥤ B) [G.Additive] :
    CategoryTheory.End X →+* CategoryTheory.End (X ⋙ G) where
  toFun f := ⟨Functor.whiskerRight f.asHom G⟩
  map_zero' := by
    apply CategoryTheory.End.ext
    apply NatTrans.ext
    funext i
    exact G.map_zero _ _
  map_one' := by
    apply CategoryTheory.End.ext
    apply NatTrans.ext
    funext i
    exact G.map_id _
  map_add' f g := by
    apply CategoryTheory.End.ext
    apply NatTrans.ext
    funext i
    exact G.map_add
  map_mul' f g := by
    apply CategoryTheory.End.ext
    apply NatTrans.ext
    funext i
    exact G.map_comp (g.asHom.app i) (f.asHom.app i)

end

theorem cyclotomic_additive : cyclotomicCompletionFunctor.Additive :=
  additive_reflector _ cyclotomicCompletionUnit fun X Y =>
    (cyclotomicCompletionUnit_bijective X (isCyclotomicCompletion_obj Y).complete).injective

theorem taylor_additive : taylorCompletionFunctor.Additive :=
  additive_reflector _ taylorCompletionUnit fun X Y =>
    (taylorCompletionUnit_bijective X (taylorCompletion_complete (isTaylorCompletion_obj Y)
      _ (Ideal.mem_span_singleton_self _))).injective

attribute [local instance] cyclotomic_additive taylor_additive

open scoped Simplicial

section
variable {B : Type} [CommRing B] {C : Type*} [Category* C]
  (N : C ⥤ SimplexCategory ⥤ CommAlgCat.{0} Habiro)
  (v : ∀ X a, B →+* (N.obj X).obj a)
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) Taylor.underlying

/-- A family of compatible coefficient actions acts by chain maps on
the normalized complexes, naturally in the original diagram. -/
def scalarAction
    (hs : ∀ X {a b} (g : a ⟶ b) r, (N.obj X).map g (v X a r) = v X b r)
    (hn : ∀ {X Y} (f : X ⟶ Y) a r, (N.map f).app a (v X a r) = v Y a r) :
    B →+* CategoryTheory.End (N ⋙ (W) ⋙ normalization Habiro) :=
  let action : B →+* CategoryTheory.End (N ⋙ W) :=
    { toFun := fun r =>
        ⟨{app := fun X =>
            { app := fun a => ModuleCat.ofHom (X := Taylor.underlying.obj ((N.obj X).obj a))
                (Y := Taylor.underlying.obj ((N.obj X).obj a))
                (LinearMap.mul Habiro ((N.obj X).obj a) (v X a r))
              naturality := by
                intro a b g
                apply ModuleCat.hom_ext
                apply LinearMap.ext
                intro x
                let x : (N.obj X).obj a := x
                exact (show v X b r * (N.obj X).map g x =
                    (N.obj X).map g (v X a r * x) by rw [map_mul, hs]) }
          naturality := by
            intro X Y f
            apply NatTrans.ext
            funext a
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            let x : (N.obj X).obj a := x
            exact (show v Y a r * (N.map f).app a x =
                (N.map f).app a (v X a r * x) by rw [map_mul, hn]) }⟩
      map_zero' := by
        apply CategoryTheory.End.ext
        ext X a x
        let x : (N.obj X).obj a := x
        exact (show v X a 0 * x = 0 by rw [map_zero, zero_mul])
      map_one' := by
        apply CategoryTheory.End.ext
        ext X a x
        let x : (N.obj X).obj a := x
        exact (show v X a 1 * x = x by rw [map_one, one_mul])
      map_add' := by
        intro r s
        apply CategoryTheory.End.ext
        ext X a x
        let x : (N.obj X).obj a := x
        exact (show v X a (r+s) * x = v X a r * x + v X a s * x by rw [map_add, add_mul])
      map_mul' := by
        intro r s
        apply CategoryTheory.End.ext
        ext X a x
        let x : (N.obj X).obj a := x
        exact (show v X a (r*s) * x = v X a r * (v X a s * x) by rw [map_mul, mul_assoc]) }
  (push _ (normalization Habiro)).comp action

theorem scalarAction_val
    (hs : ∀ X {a b} (g : a ⟶ b) r, (N.obj X).map g (v X a r) = v X b r)
    (hn : ∀ {X Y} (f : X ⟶ Y) a r, (N.map f).app a (v X a r) = v Y a r)
    (r : B) (X : C) (n : ℕ)
    (x : term (N.obj X ⋙ Taylor.underlying) n) :
    ((((scalarAction N v hs hn r).asHom.app X).f n) x).val =
      v X ⦋n⦌ r * (show (N.obj X).obj ⦋n⦌ from x.val) := by
  unfold scalarAction
  exact normalization_map_val _ n x

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
open RelativeNerve

local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "emb" => ComplexShape.embeddingUpNat

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The whole completed
polynomial base acts on the strictly functorial normalized complex. -/
@[expose] def cochainScalars :
    (baseSystem d).limit →+* CategoryTheory.End (cochains F) :=
  scalarAction (nerveFunctor F) (nerveBase F)
    (fun E {_ _} g r => simplex_nerveBase F E g r)
    (fun {_ _} f a r => nerveMap_nerveBase F f a r)

/-- Formula on normalized terms. -/
theorem cochainScalars_val (r : (baseSystem d).limit) (E : Sm) (n : ℕ)
    (x : term ((modules F).obj E) n) :
    ((((cochainScalars F r).asHom.app E).f n) x).val =
      nerveBase F E ⦋n⦌ r * (show (nerve F E).obj ⦋n⦌ from x.val) :=
  scalarAction_val (nerveFunctor F) (nerveBase F)
    (fun E {_ _} g r => simplex_nerveBase F E g r)
    (fun {_ _} f a r => nerveMap_nerveBase F f a r) r E n x

/-- The same ring acts on the derived totalization. -/
@[expose] def totalScalars : (baseSystem d).limit →+* CategoryTheory.End (total F) :=
  (push (cochains F) ((emb).extendFunctor _ ⋙ DerivedCategory.Q)).comp (cochainScalars F)

/-- Scalar action on the first derived limit. -/
@[expose] def crystallineScalars :
    (baseSystem d).limit →+* CategoryTheory.End (crystalline F) :=
  (push (total F) cyclotomicCompletionFunctor).comp (totalScalars F)

/-- Scalar action on the second derived limit. -/
@[expose] def taylorScalars : (baseSystem d).limit →+* CategoryTheory.End (taylor F) :=
  (push (crystalline F) taylorCompletionFunctor).comp (crystallineScalars F)

/-- Scalar action on the direct completion. -/
@[expose] def directScalars : (baseSystem d).limit →+* CategoryTheory.End (direct F) :=
  (push (total F) taylorCompletionFunctor).comp (totalScalars F)

theorem cyclotomicUnit_linear (r : (baseSystem d).limit) :
    (totalScalars F r).asHom ≫ cyclotomicUnit F =
      cyclotomicUnit F ≫ (crystallineScalars F r).asHom :=
  NatTrans.ext (funext fun E =>
    cyclotomicCompletionUnit.naturality ((totalScalars F r).asHom.app E))

theorem taylorUnit_linear (r : (baseSystem d).limit) :
    (crystallineScalars F r).asHom ≫ taylorUnit F =
      taylorUnit F ≫ (taylorScalars F r).asHom :=
  NatTrans.ext (funext fun E =>
    taylorCompletionUnit.naturality ((crystallineScalars F r).asHom.app E))

theorem directUnit_linear (r : (baseSystem d).limit) :
    (totalScalars F r).asHom ≫ directUnit F = directUnit F ≫ (directScalars F r).asHom :=
  NatTrans.ext (funext fun E =>
    taylorCompletionUnit.naturality ((totalScalars F r).asHom.app E))

/-- The direct and successive limits agree over the completed common
block. Whiskering gives the corresponding squares on all derived towers. -/
theorem comparison_linear (r : (baseSystem d).limit) :
    (directScalars F r).asHom ≫ (comparison F).hom =
      (comparison F).hom ≫ (taylorScalars F r).asHom := by
  apply NatTrans.ext
  funext E
  rw [NatTrans.comp_app, NatTrans.comp_app, comparison_app]
  exact (Functor.whiskerRight cyclotomicCompletionUnit taylorCompletionFunctor).naturality
    ((totalScalars F r).asHom.app E)

end Masullo.ADII.Scholze.RelativeTotal
