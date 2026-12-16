module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltOrderedFaces

/-! Complete II.3.8.4.1. Compatibility of the insertion sum with
the recursion defining the Amitsur differentials. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    {n : ℕ}

local notation "B" => A ⊗[R] S

/-- Alternating sum in the convention of the cosimplicial cochain complex. -/
@[expose] public def faceSum (H : Fin n → A →ₐ[R] B) : A →ₗ[R] B :=
  ∑ i, (-1 : ℤ) ^ i.val • (H i).toLinearMap

/-- The recursive differential is the alternating sum of the
new face maps if the preceding differential is. -/
public theorem faceSum_cons (H : Fin n → A →ₐ[R] B) :
    faceSum (consFace H) = step (faceSum H) := by
  have ht (i : Fin n) : (consFace H i.succ).toLinearMap =
      LinearMap.rTensorHom S (H i).toLinearMap := by
    rw [consFace, Fin.cons_succ]
    rfl
  rw [faceSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, step, sub_eq_add_neg]
  apply congrArg₂ (· + ·)
  · rfl
  change _ = -LinearMap.rTensorHom S (faceSum H)
  rw [faceSum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, ht]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
