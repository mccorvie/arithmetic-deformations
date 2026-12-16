module

public import Masullo.AppendixA.Relative.Construction.Cancellation

/-! The Alexander–Whitney comparison to a paired weight. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory SimplexCategory Masullo.ADII.Higher.Weighted
open scoped Simplicial

variable {R : Type} [CommRing R]
variable {M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
variable (P : Masullo.ADII.Higher.Weighted.Pairing (simplexChains R) (simplexChains R) M)
variable {i j n : ℕ} {a : SimplexCategory}


private def component (t : ℤ) : (simplexChains R).X t ⟶ M.X t := by
  classical
  by_cases h : ∃ n : ℕ, -(n : ℤ) = t
  · exact h.choose_spec ▸ (simplexChainsHomEquiv h.choose _).symm (diagonal P h.choose)
  · exact 0

private theorem component_neg (n : ℕ) :
    component P (-(n : ℤ)) = (simplexChainsHomEquiv n _).symm (diagonal P n) := by
  unfold component
  split
  · rename_i h
    suffices he : ∀ (m : ℕ) (e : -(m : ℤ) = -(n : ℤ)), (e ▸ (simplexChainsHomEquiv m (M.X (-(m : ℤ)))).symm (diagonal P m) : (simplexChains R).X (-(n : ℤ)) ⟶ M.X (-(n : ℤ))) = (simplexChainsHomEquiv n _).symm (diagonal P n) from he h.choose h.choose_spec
    intro m e
    have : m = n := by omega
    subst m
    rfl
  · exact False.elim (by grind)

private theorem component_comm (n : ℕ) :
    component P (-((n+1 : ℕ) : ℤ)) ≫ M.d _ (-(n : ℤ)) =
      (simplexChains R).d _ _ ≫ component P (-(n : ℤ)) := by
  apply (simplexChainsHomEquiv (n+1) _).injective
  rw [simplexChainsHomEquiv_comp, simplexChainsHomEquiv_d, component_neg, component_neg,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact d_diagonal P n

/-- The diagonal on the standard simplex weights with any specified
target pairing. The integer grading places n-simplices in degree -n. -/
def comparison [M.IsStrictlyLE 0] : simplexChains R ⟶ M where
  f := component P
  comm' x y h := by
    change x + 1 = y at h
    by_cases hy : y ≤ 0
    · let n := (-y).toNat
      have he : y = -(n : ℤ) := by omega
      have hx : x = -((n+1 : ℕ) : ℤ) := by omega
      rw [hx, he]
      exact component_comm P n
    · exact (M.isZero_of_isStrictlyLE 0 y (by omega)).eq_of_tgt _ _

theorem comparison_gen [M.IsStrictlyLE 0] (f : ⦋n⦌ ⟶ a) :
    ((comparison P).f (-(n : ℤ))).app a (simplexChainGen R f) =
      (M.X (-(n : ℤ))).map f (diagonal P n) := by
  change (component P _).app a _ = _
  rw [component_neg, simplexChainsHomEquiv_symm_gen]

theorem comparison_identity [M.IsStrictlyLE 0] (n : ℕ) :
    ((comparison P).f (-(n : ℤ))).app ⦋n⦌ (simplexChainGen R (𝟙 ⦋n⦌)) =
      diagonal P n := by
  rw [comparison_gen, CategoryTheory.Functor.map_id]
  rfl

end Masullo.ADI.Scholze.Construction.AW
