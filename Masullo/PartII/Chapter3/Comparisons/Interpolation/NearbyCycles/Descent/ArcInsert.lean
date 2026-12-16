module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLegs

/-! Complete II.3.8.4.1. Prepending a chosen lift to the
coordinates of a point in the ordinary Čech conerve. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)
variable {Y : C} (s : Lifts f Y)

/-- The point of the zero simplex corresponding to a chosen lift. -/
@[expose] public def first (x : f.left ⟶ Y) : f.cechConerve.obj ⦋0⦌ ⟶ Y :=
  WidePushout.desc (arrows := fun _ : Fin 1 ↦ f.hom) x
    (fun _ ↦ s.pick x) (fun _ ↦ s.section_ x)

/-- The zero simplex lies over the given point. -/
public theorem first_base (x : f.left ⟶ Y) : base f (first f s x) = x :=
  WidePushout.head_desc (fun _ : Fin 1 ↦ f.hom) x (fun _ ↦ s.pick x) (fun _ ↦ s.section_ x)

/-- Its only vertex is the chosen lift. -/
public theorem first_leg (x : f.left ⟶ Y) (i : Fin 1) :
    leg f ⦋0⦌ i ≫ first f s x = s.pick x :=
  WidePushout.ι_desc (fun _ : Fin 1 ↦ f.hom) x (fun _ ↦ s.pick x) (fun _ ↦ s.section_ x) i

private def newLegs {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    Fin (n+2) → (f.right ⟶ Y) :=
  Fin.cons (s.pick (base f x)) (fun i ↦ leg f ⦋n⦌ i ≫ x)

private theorem compatible {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) (i : Fin (n+2)) :
    f.hom ≫ newLegs f s x i = base f x := by
  cases i using Fin.cases with
  | zero => exact s.section_ _
  | succ i =>
    rw [newLegs, Fin.cons_succ]
    exact WidePushout.arrow_ι_assoc (fun _ : Fin (n+1) ↦ f.hom) i x

/-- Extend a simplex by the chosen lift over its common base point. -/
public def insert {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) : f.cechConerve.obj ⦋n+1⦌ ⟶ Y :=
  WidePushout.desc (arrows := fun _ : Fin (n+2) ↦ f.hom) (base f x) (newLegs f s x)
    (compatible f s x)

/-- The added vertex is the chosen one. -/
public theorem insert_zero {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    leg f ⦋n+1⦌ 0 ≫ insert f s x = s.pick (base f x) :=
  WidePushout.ι_desc (fun _ : Fin (n+2) ↦ f.hom) _ _ (compatible f s x) 0

/-- The old vertices keep their values. -/
public theorem insert_succ {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) (i : Fin (n+1)) :
    leg f ⦋n+1⦌ i.succ ≫ insert f s x = leg f ⦋n⦌ i ≫ x := by
  refine (WidePushout.ι_desc (fun _ : Fin (n+2) ↦ f.hom) _ _ (compatible f s x) i.succ).trans ?_
  exact Fin.cons_succ _ _ _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
