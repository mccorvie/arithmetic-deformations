module

public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Transposing two natural inputs

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`). This is the degreewise
linear algebra for interchanging two applications of the resolution of
the constant diagram. Both naturality conditions are retained.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Interchange

open CategoryTheory
variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory

/-- The diagram `a ↦ (V ⟶ B.obj a)` of modules of natural transformations. -/
@[expose] def homDiagram (V : Δ ⥤ ModuleCat.{0} R) (B : Δ ⥤ Δ ⥤ ModuleCat.{0} R) :
    Δ ⥤ ModuleCat.{0} R :=
  B ⋙ (linearCoyoneda R _).obj (Opposite.op V)

variable {U V U' V' : Δ ⥤ ModuleCat.{0} R} {B B' : Δ ⥤ Δ ⥤ ModuleCat.{0} R}

/-- Evaluate the two inputs at an arbitrary pair of simplices. -/
@[expose] def value (z : U ⟶ homDiagram V B) (a b : Δ) (x : U.obj a) (y : V.obj b) :
    (B.obj a).obj b :=
  ((z.app a x : V ⟶ B.obj a).app b) y

theorem value_ext {z w : U ⟶ homDiagram V B}
    (h : ∀ a b x y, value z a b x y = value w a b x y) : z = w := by
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun y => ?_))
  exact h a b x y

theorem value_add (z w : U ⟶ homDiagram V B) (a b : Δ) (x : U.obj a) (y : V.obj b) :
    value (z + w) a b x y = value z a b x y + value w a b x y := rfl

theorem value_smul (r : R) (z : U ⟶ homDiagram V B) (a b : Δ) (x : U.obj a) (y : V.obj b) :
    value (r • z) a b x y = r • value z a b x y := rfl

theorem value_sign (r : ℤˣ) (z : U ⟶ homDiagram V B) (a b : Δ) (x : U.obj a) (y : V.obj b) :
    value (r • z) a b x y = r • value z a b x y := rfl

section

private def transposeAt (z : U ⟶ homDiagram V B) (b : Δ) (y : V.obj b) :
    U ⟶ B.flip.obj b where
  app a := ModuleCat.ofHom {
    toFun := fun x => value z a b x y
    map_add' := fun x x' => by
      dsimp only [value]
      rw [map_add]
      rfl
    map_smul' := fun r x => by
      dsimp only [value]
      rw [map_smul]
      rfl }
  naturality a a' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (fun t : V ⟶ B.obj a' => t.app b y)
      (ConcreteCategory.congr_hom (z.naturality f) x)

private def transposeAux (z : U ⟶ homDiagram V B) : V ⟶ homDiagram U B.flip where
  app b := ModuleCat.ofHom {
    toFun := transposeAt z b
    map_add' := fun y y' => by
      refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      exact map_add ((z.app a x : V ⟶ B.obj a).app b).hom y y'
    map_smul' := fun r y => by
      refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      exact map_smul ((z.app a x : V ⟶ B.obj a).app b).hom r y }
  naturality b b' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact ConcreteCategory.congr_hom ((z.app a x : V ⟶ B.obj a).naturality f) y

end

/-- Interchange of natural linear inputs, contravariant in both weights. -/
def transpose (U V : Δ ⥤ ModuleCat.{0} R) (B : Δ ⥤ Δ ⥤ ModuleCat.{0} R) :
    (U ⟶ homDiagram V B) ≃ₗ[R] (V ⟶ homDiagram U B.flip) where
  toFun := transposeAux
  invFun := transposeAux
  left_inv _ := value_ext fun _ _ _ _ => rfl
  right_inv _ := value_ext fun _ _ _ _ => rfl
  map_add' _ _ := value_ext fun _ _ _ _ => rfl
  map_smul' _ _ := value_ext fun _ _ _ _ => rfl

theorem value_transpose (z : U ⟶ homDiagram V B) (a b : Δ) (x : U.obj a) (y : V.obj b) :
    value (transpose U V B z) b a y x = value z a b x y := by
  rfl

theorem transpose_symm_apply (z : V ⟶ homDiagram U B.flip) :
    (transpose U V B).symm z = transpose V U B.flip z := by
  exact value_ext fun _ _ _ _ => rfl

theorem transpose_transpose (z : U ⟶ homDiagram V B) :
    transpose V U B.flip (transpose U V B z) = z :=
  (transpose U V B).left_inv z

/-- Precompose in the two sources and postcompose in the target. -/
def mapInputs (f : U' ⟶ U) (g : V' ⟶ V) (t : B ⟶ B') (z : U ⟶ homDiagram V B) :
    U' ⟶ homDiagram V' B' :=
  f ≫ z ≫ Functor.whiskerRight t ((linearCoyoneda R _).obj (Opposite.op V)) ≫
    Functor.whiskerLeft B' ((linearCoyoneda R _).map g.op)

theorem value_mapInputs (f : U' ⟶ U) (g : V' ⟶ V) (t : B ⟶ B') (z : U ⟶ homDiagram V B)
    (a b : Δ) (x : U'.obj a) (y : V'.obj b) :
    value (mapInputs f g t z) a b x y =
      (t.app a).app b (value z a b (f.app a x) (g.app b y)) := by
  rfl

theorem transpose_natural (f : U' ⟶ U) (g : V' ⟶ V) (t : B ⟶ B') (z : U ⟶ homDiagram V B) :
    transpose U' V' B' (mapInputs f g t z) =
      mapInputs g f ((flipFunctor _ _ _).map t) (transpose U V B z) := by
  apply value_ext
  intro a b x y
  rfl

end Masullo.ADII.Higher.Weighted.Interchange
