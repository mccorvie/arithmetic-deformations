module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcInsert

/-! Complete II.3.8.4.1. The extra-degeneracy identities for
ordinary affine Čech simplices evaluated on a lifting test. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)
variable {Y : C} (s : Lifts f Y)

private theorem coord {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1))
    (x : f.cechConerve.obj b ⟶ Y) :
    leg f a i ≫ f.cechConerve.map θ ≫ x = leg f b (θ.toOrderHom i) ≫ x :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (leg_map f θ i))

private theorem one (x : f.cechConerve.obj ⦋0⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.δ 1) ≫ insert f s x = first f s (base f x) := by
  apply ext f
  intro i
  rw [Subsingleton.elim (α := Fin 1) i 0, coord, first_leg]
  exact insert_zero f s x

private theorem zero {n : ℕ} (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.δ 0) ≫ insert f s x = x := by
  apply ext f
  intro i
  rw [coord]
  exact insert_succ f s x i

private theorem face {n : ℕ} (i : Fin (n+2)) (x : f.cechConerve.obj ⦋n+1⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.δ i.succ) ≫ insert f s x =
      insert f s (f.cechConerve.map (SimplexCategory.δ i) ≫ x) := by
  apply ext f
  intro j
  rw [coord]
  change leg f ⦋n+2⦌ (i.succ.succAbove j) ≫ _ = _
  cases j using Fin.cases with
  | zero => rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _), insert_zero,
      insert_zero, base_map]
  | succ j =>
    rw [Fin.succ_succAbove_succ, insert_succ, insert_succ, coord]
    rfl

private theorem degeneracy {n : ℕ} (i : Fin (n+1)) (x : f.cechConerve.obj ⦋n⦌ ⟶ Y) :
    f.cechConerve.map (SimplexCategory.σ i.succ) ≫ insert f s x =
      insert f s (f.cechConerve.map (SimplexCategory.σ i) ≫ x) := by
  apply ext f
  intro j
  rw [coord]
  change leg f ⦋n+1⦌ (i.succ.predAbove j) ≫ _ = _
  cases j using Fin.cases with
  | zero => rw [Fin.predAbove_right_zero, insert_zero, insert_zero, base_map]
  | succ j =>
    rw [Fin.succ_predAbove_succ, insert_succ, insert_succ, coord]
    rfl

/-- A lifting test contracts the augmented simplicial set evaluated on it. -/
public def extra : SimplicialObject.Augmented.ExtraDegeneracy (values f Y) where
  s' := ↾(first f s)
  s n := ↾(insert f s (n := n))
  s'_comp_ε := by ext x; exact first_base f s x
  s₀_comp_δ₁ := by ext x; exact one f s x
  s_comp_δ₀ n := by ext x; exact zero f s x
  s_comp_δ n i := by ext x; exact face f s i x
  s_comp_σ n i := by ext x; exact degeneracy f s i x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
