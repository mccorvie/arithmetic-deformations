module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCoverRowPoints

/-! Complete II.3.8.4.1. Prepending a chosen lift to the
coordinates of a point in the ordinary Čech conerve. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.Liftable
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)
variable {Y : C}

private def pick (x : (points f).obj (op (op Y))) : f.right ⟶ Y := x.property.choose

private theorem section_ (x : (points f).obj (op (op Y))) : f.hom ≫ pick f x = x.val :=
  x.property.choose_spec

/-- The point of the zero simplex corresponding to a chosen lift. -/
private def first (x : (points f).obj (op (op Y))) : f.cechConerve.obj ⦋0⦌ ⟶ Y :=
  WidePushout.desc (arrows := fun _ : Fin 1 ↦ f.hom) x.val
    (fun _ ↦ pick f x) (fun _ ↦ section_ f x)

/-- The zero simplex lies over the given point. -/
private theorem first_base (x : (points f).obj (op (op Y))) : foot f (first f x) = x :=
  Subtype.ext (WidePushout.head_desc (fun _ : Fin 1 ↦ f.hom) x.val
    (fun _ ↦ pick f x) (fun _ ↦ section_ f x))

/-- Its only vertex is the chosen lift. -/
private theorem first_leg (x : (points f).obj (op (op Y))) (i : Fin 1) :
    leg f ⦋0⦌ i ≫ first f x = pick f x :=
  WidePushout.ι_desc (fun _ : Fin 1 ↦ f.hom) x.val (fun _ ↦ pick f x) (fun _ ↦ section_ f x) i

private def newLegs {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    Fin (n+2) → (f.right ⟶ Y) :=
  Fin.cons (pick f (foot f x)) (fun i ↦ leg f ⦋n⦌ i ≫ x)

private theorem compatible {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) (i : Fin (n+2)) :
    f.hom ≫ newLegs f x i = base f x := by
  cases i using Fin.cases with
  | zero => exact section_ f (foot f x)
  | succ i =>
    rw [newLegs, Fin.cons_succ]
    exact WidePushout.arrow_ι_assoc (fun _ : Fin (n+1) ↦ f.hom) i x

/-- Extend a simplex by the chosen lift over its common base point. -/
private def insert {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) : f.cechConerve.obj ⦋n+1⦌ ⟶ Y :=
  WidePushout.desc (arrows := fun _ : Fin (n+2) ↦ f.hom) (base f x) (newLegs f x)
    (compatible f x)

/-- The added vertex is the chosen one. -/
private theorem insert_zero {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    leg f ⦋n+1⦌ 0 ≫ insert f x = pick f (foot f x) :=
  WidePushout.ι_desc (fun _ : Fin (n+2) ↦ f.hom) _ _ (compatible f x) 0

/-- The old vertices keep their values. -/
private theorem insert_succ {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) (i : Fin (n+1)) :
    leg f ⦋n+1⦌ i.succ ≫ insert f x = leg f ⦋n⦌ i ≫ x := by
  refine (WidePushout.ι_desc (fun _ : Fin (n+2) ↦ f.hom) _ _ (compatible f x) i.succ).trans ?_
  exact Fin.cons_succ _ _ _

private theorem coord {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1))
    (x : f.cechConerve.obj b ⟶ Y) :
    leg f a i ≫ f.cechConerve.map θ ≫ x = leg f b (θ.toOrderHom i) ≫ x :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (leg_map f θ i))

private theorem one (x : f.cechConerve.obj ⦋0⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.δ 1) ≫ insert f x = first f (foot f x) := by
  apply ext f
  intro i
  rw [Subsingleton.elim (α := Fin 1) i 0, coord, first_leg]
  exact insert_zero f x

private theorem zero {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.δ 0) ≫ insert f x = x := by
  apply ext f
  intro i
  rw [coord]
  exact insert_succ f x i

private theorem face {n : ℕ} (i : Fin (n+2)) (x : f.cechConerve.obj ⦋n+1⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.δ i.succ) ≫ insert f x =
      insert f (f.cechConerve.map (SimplexCategory.δ i) ≫ x) := by
  apply ext f
  intro j
  rw [coord]
  change leg f ⦋n+2⦌ (i.succ.succAbove j) ≫ _ = _
  cases j using Fin.cases with
  | zero => rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _), insert_zero,
      insert_zero, foot_map]
  | succ j =>
    rw [Fin.succ_succAbove_succ, insert_succ, insert_succ, coord]
    rfl

private theorem degeneracy {n : ℕ} (i : Fin (n+1)) (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.σ i.succ) ≫ insert f x =
      insert f (f.cechConerve.map (SimplexCategory.σ i) ≫ x) := by
  apply ext f
  intro j
  rw [coord]
  change leg f ⦋n+1⦌ (i.succ.predAbove j) ≫ _ = _
  cases j using Fin.cases with
  | zero => rw [Fin.predAbove_right_zero, insert_zero, insert_zero, foot_map]
  | succ j =>
    rw [Fin.succ_predAbove_succ, insert_succ, insert_succ, coord]
    rfl

/-- A choice over the liftable points contracts the restricted augmentation at every test. -/
public def extra : SimplicialObject.Augmented.ExtraDegeneracy (atTest f Y) where
  s' := ↾(first f)
  s n := ↾(insert f (n := n))
  s'_comp_ε := by ext x; exact first_base f x
  s₀_comp_δ₁ := by ext x; exact one f x
  s_comp_δ₀ n := by ext x; exact zero f x
  s_comp_δ n i := by ext x; exact face f i x
  s_comp_σ n i := by ext x; exact degeneracy f i x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.Liftable
