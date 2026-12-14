module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-! Reassemble a ring of natural chain endomorphisms into a diagram of
complexes of modules over that ring, retaining the original underlying diagram. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory

variable {K B : Type} [CommRing K] [CommRing B] {J : Type*} [Category* J]
  (X : J ⥤ CochainComplex (ModuleCat.{0} K) ℕ) (v : B →+* CategoryTheory.End X)

private def actionAt (i : J) (n : ℕ) : B →+* Module.End K ((X.obj i).X n) where
  toFun b := (((v b).asHom.app i).f n).hom
  map_zero' := by rw [map_zero]; rfl
  map_one' := by rw [map_one]; rfl
  map_add' b c := by rw [map_add]; rfl
  map_mul' b c := by rw [map_mul]; rfl

private def linearTerm (i : J) (n : ℕ) : ModuleCat.{0} B :=
  letI := Module.compHom ((X.obj i).X n) (actionAt X v i n)
  ModuleCat.of B ((X.obj i).X n)

private def linearComplex (i : J) : CochainComplex (ModuleCat.{0} B) ℕ where
  X := linearTerm X v i
  d n m := ModuleCat.ofHom (X := linearTerm X v i n) (Y := linearTerm X v i m)
    { toFun := fun x => (X.obj i).d n m x
      map_add' := fun x y => map_add ((X.obj i).d n m).hom x y
      map_smul' := fun b x => ConcreteCategory.congr_hom (((v b).asHom.app i).comm n m) x }
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun x => ConcreteCategory.congr_hom ((X.obj i).shape n m h) x
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun x => ConcreteCategory.congr_hom ((X.obj i).d_comp_d n m k) x

/-- A strict module-valued diagram from a natural ring action. -/
def linearize : J ⥤ CochainComplex (ModuleCat.{0} B) ℕ where
  obj := linearComplex X v
  map {i j} f :=
    { f := fun n => ModuleCat.ofHom (X := linearTerm X v i n) (Y := linearTerm X v j n)
        { toFun := fun x => (X.map f).f n x
          map_add' := fun x y => map_add ((X.map f).f n).hom x y
          map_smul' := fun b x => ConcreteCategory.congr_hom
            (HomologicalComplex.congr_hom ((v b).asHom.naturality f).symm n) x }
      comm' := fun n m _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom ((X.map f).comm n m) x) }
  map_id i := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun x => ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (X.map_id i) n) x
  map_comp f g := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun x => ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (X.map_comp f g) n) x

variable (u : K →+* B)

private def termIso
    (hv : ∀ (r : K) (i : J) (n : ℕ) (x : (X.obj i).X n), ((v (u r)).asHom.app i).f n x = r • x)
    (i : J) (n : ℕ) :
    (ModuleCat.restrictScalars u).obj (linearTerm X v i n) ≅ (X.obj i).X n where
  hom := ModuleCat.ofHom (X := (ModuleCat.restrictScalars u).obj (linearTerm X v i n))
    (Y := (X.obj i).X n)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => hv r i n x }
  inv := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars u).obj (linearTerm X v i n))
    (X := (X.obj i).X n)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (hv r i n x).symm }
  hom_inv_id := by rfl
  inv_hom_id := by rfl

/-- Restricting scalars recovers the original diagram whenever the
restriction of the action is the original scalar multiplication. -/
def linearizeIso
    (hv : ∀ (r : K) (i : J) (n : ℕ) (x : (X.obj i).X n), ((v (u r)).asHom.app i).f n x = r • x) :
    linearize X v ⋙ (ModuleCat.restrictScalars u).mapHomologicalComplex (.up ℕ) ≅ X :=
  NatIso.ofComponents
    (fun i => HomologicalComplex.Hom.isoOfComponents (termIso X v u hv i) (by intros; rfl))
    (by intros; ext n : 1; rfl)

/-- The isomorphism carries scalar multiplication to the specified action. -/
theorem linearizeIso_smul
    (hv : ∀ (r : K) (i : J) (n : ℕ) (x : (X.obj i).X n), ((v (u r)).asHom.app i).f n x = r • x)
    (i : J) (n : ℕ) (b : B) (x : ((linearize X v).obj i).X n) :
    (((linearizeIso X v u hv).hom.app i).f n) (b • x) =
      ((v b).asHom.app i).f n ((((linearizeIso X v u hv).hom.app i).f n) x) := by
  rfl

end Masullo.ADII.Scholze.RelativeTotal
