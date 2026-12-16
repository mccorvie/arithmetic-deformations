module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Algebra.Category.Grp.Adjunctions

/-! Complete II.3.8.4.1. The augmented simplicial set of tuples of
lifts admits an extra degeneracy, given any choice of one lift. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial
universe u

/-- The nerve of choices, augmented to the point. -/
@[expose] public def tuples (I : Type u) : SimplicialObject.Augmented (Type u) where
  left :=
    { obj := fun a ↦ Fin (a.unop.len+1) → I
      map := fun θ ↦ ↾(fun w ↦ w ∘ θ.unop.toOrderHom)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  right := PUnit
  hom :=
    { app := fun _ ↦ ↾(fun _ ↦ PUnit.unit)
      naturality := fun _ _ _ ↦ rfl }

private def push {I : Type u} (i : I) {n : ℕ} (v : Fin n → I) : Fin (n+1) → I :=
  Fin.cons i v

/-- Prepending the chosen vertex contracts the augmented simplicial set. -/
public def extra {I : Type u} (i : I) :
    SimplicialObject.Augmented.ExtraDegeneracy (tuples I) where
  s' := ↾(fun _ _ ↦ i)
  s n := ↾(fun v ↦ push i v)
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    ext v
    funext j
    change push i v ((1 : Fin 2).succAbove j) = i
    rw [Subsingleton.elim (α := Fin 1) j 0]
    rfl
  s_comp_δ₀ n := by
    ext v
    funext j
    change push i v j.succ = v j
    exact Fin.cons_succ _ _ _
  s_comp_δ n k := by
    ext v
    funext j
    change push i v (k.succ.succAbove j) = push i (v ∘ k.succAbove) j
    cases j using Fin.cases with
    | zero => rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]; rfl
    | succ j => rw [Fin.succ_succAbove_succ]; rfl
  s_comp_σ n k := by
    ext v
    funext j
    change push i v (k.succ.predAbove j) = push i (v ∘ k.predAbove) j
    cases j using Fin.cases with
    | zero => rw [Fin.predAbove_right_zero]; rfl
    | succ j => rw [Fin.succ_predAbove_succ]; rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
