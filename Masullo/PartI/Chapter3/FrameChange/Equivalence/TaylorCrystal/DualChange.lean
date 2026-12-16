module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Complete I.3.5.6.1. Duality and extension of scalars for finite
projective modules over the test rings, without a freeness assumption. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open Module

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    [Module A N] [IsScalarTower A B N] {j : M →ₗ[A] N}

private theorem dual_generators [Module.Finite A M] [Module.Projective A M] :
    ∃ (n : ℕ) (v : Fin n → M) (w : Fin n → Dual A M),
      ∀ x : M, ∑ i, w i x • v i = x := by
  obtain ⟨n, v, h⟩ := Module.Finite.exists_fin (R := A) (M := M)
  have hr : LinearMap.range (Fintype.linearCombination A v) = ⊤ := by
    rw [Fintype.range_linearCombination, h]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  exact ⟨n, v, fun i => (LinearMap.proj i).comp s, fun x => DFunLike.congr_fun hs x⟩

private theorem dual_expansion {n : ℕ} (v : Fin n → M) (w : Fin n → Dual A M)
    (hw : ∀ x : M, ∑ i, w i x • v i = x) (f : Dual A M) :
    ∑ i, f (v i) • w i = f := by
  apply LinearMap.ext
  intro x
  change (∑ i, f (v i) • w i) x = f x
  refine Eq.trans ?_ (congrArg f (hw x))
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]

private theorem dual_expansion_change (h : IsBaseChange B j)
    {n : ℕ} (v : Fin n → M) (w : Fin n → Dual A M)
    (hw : ∀ x : M, ∑ i, w i x • v i = x) (f : Dual B N) :
    ∑ i, f (j (v i)) • h.toDual (w i) = f := by
  apply h.algHom_ext
  intro x
  refine Eq.trans ?_ (congrArg f (congrArg j (hw x)))
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, h.toDual_comp_apply,
    smul_eq_mul, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← IsScalarTower.algebraMap_smul B, map_smul, smul_eq_mul, mul_comm]

/-- For finite projective modules, the dual restriction is itself a base change. -/
theorem dual_baseChange [Module.Finite A M] [Module.Projective A M] (h : IsBaseChange B j) :
    IsBaseChange B h.toDual := by
  obtain ⟨n, v, w, hw⟩ := dual_generators (M := M) (A := A)
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let s : Dual B N →ₗ[B] Q := ∑ i, (Dual.eval B N (j (v i))).smulRight (g (w i))
  have hs : (s.restrictScalars A).comp h.toDual = g := by
    apply LinearMap.ext
    intro f
    change s (h.toDual f) = g f
    refine Eq.trans ?_ (congrArg g (dual_expansion v w hw f))
    simp only [s, LinearMap.sum_apply, LinearMap.smulRight_apply, Dual.eval_apply,
      h.toDual_comp_apply, IsScalarTower.algebraMap_smul, map_sum, map_smul]
  refine ⟨s, hs, fun t ht => LinearMap.ext fun f => ?_⟩
  rw [← dual_expansion_change h v w hw f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : t (h.toDual (w i)) = s (h.toDual (w i)) :=
    DFunLike.congr_fun (ht.trans hs.symm) (w i)
  rw [map_smul, map_smul, e]

end Masullo.ADII.Scholze.TaylorCrystal
