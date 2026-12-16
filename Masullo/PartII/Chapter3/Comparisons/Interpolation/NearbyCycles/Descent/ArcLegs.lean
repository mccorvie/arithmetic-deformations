module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcNerve

/-! Complete II.3.8.4.1. Coordinate formulas for extending a
point of a Čech simplex by a chosen lift of its base point. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)

/-- A copy of the covering ring in the ordinary Čech conerve. -/
@[expose] public def leg (a : SimplexCategory) (i : Fin (a.len+1)) :
    f.right ⟶ f.cechConerve.obj a :=
  WidePushout.ι (fun _ : Fin (a.len+1) ↦ f.hom) i

/-- Precomposition with a simplex operator reindexes the coordinates. -/
public theorem leg_map {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1)) :
    leg f a i ≫ f.cechConerve.map θ = leg f b (θ.toOrderHom i) := by
  erw [leg, Arrow.cechConerve_map, WidePushout.ι_desc]
  rfl

/-- The base map is the composite with any leg. -/
public theorem leg_base (a : SimplexCategory) (i : Fin (a.len+1)) :
    f.hom ≫ leg f a i = f.augmentedCechConerve.hom.app a :=
  WidePushout.arrow_ι (fun _ : Fin (a.len+1) ↦ f.hom) i

variable {Y : C}

/-- Compute the common base point. -/
@[expose] public def base {a : SimplexCategory} (x : f.cechConerve.obj a ⟶ Y) :
    f.left ⟶ Y := f.augmentedCechConerve.hom.app a ≫ x

/-- A simplex operator preserves the common base point. -/
public theorem base_map {a b : SimplexCategory} (θ : a ⟶ b) (x : f.cechConerve.obj b ⟶ Y) :
    base f (f.cechConerve.map θ ≫ x) = base f x := by
  have h := f.augmentedCechConerve.hom.naturality θ
  change 𝟙 _ ≫ _ = _ at h
  rw [Category.id_comp] at h
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) h.symm)

/-- A point is determined by its coordinates. -/
public theorem ext {a : SimplexCategory} {x y : f.cechConerve.obj a ⟶ Y}
    (h : ∀ i, leg f a i ≫ x = leg f a i ≫ y) : x = y := by
  refine WidePushout.hom_ext (fun _ : Fin (a.len+1) ↦ f.hom) _ _ h ?_
  exact (WidePushout.arrow_ι_assoc (fun _ : Fin (a.len+1) ↦ f.hom) 0 x).symm.trans
    ((congrArg (f.hom ≫ ·) (h 0)).trans
      (WidePushout.arrow_ι_assoc (fun _ : Fin (a.len+1) ↦ f.hom) 0 y))

/-- A choice of lift for each base point. -/
public structure Lifts (Y : C) where
  pick : (f.left ⟶ Y) → (f.right ⟶ Y)
  section_ (x : f.left ⟶ Y) : f.hom ≫ pick x = x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
