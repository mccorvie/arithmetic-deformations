module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTermCharts

/-! Complete II.3.8.4.1. Alternating insertions of the unit in
tensor powers. The last insertion has positive sign. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open LinearMap
open Algebra.TensorProduct (includeLeft includeRight tmul_pow)

variable {R B S : Type u} [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S]

/-- The two insertions on the first tensor factor. -/
@[expose] public def first (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₗ[R] S ⊗[R] S :=
  includeLeft.toLinearMap - includeRight.toLinearMap

/-- Add a final insertion and reverse the sign of all the earlier ones. -/
@[expose] public def step (δ : B →ₗ[R] B ⊗[R] S) :
    B ⊗[R] S →ₗ[R] (B ⊗[R] S) ⊗[R] S :=
  includeLeft.toLinearMap - rTensor S δ

/-- Explicit value in the first degree. -/
public theorem first_apply (R : Type u) [CommRing R] [Algebra R S] (z : S) :
    first R S z = z ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] z := rfl

/-- Recursive description on arbitrary cochains. -/
public theorem step_apply (δ : B →ₗ[R] B ⊗[R] S) (z : B ⊗[R] S) :
    step δ z = z ⊗ₜ[R] (1 : S) - rTensor S δ z := rfl

/-- Two successive differentials vanish on the first term. -/
public theorem first_closed (R : Type u) [CommRing R] [Algebra R S] (z : S) :
    step (first R S) (first R S z) = 0 := by
  rw [step_apply, first_apply, map_sub, rTensor_tmul, rTensor_tmul, first_apply,
    first_apply, sub_self, TensorProduct.zero_tmul, sub_zero, sub_self]

private theorem kill_tensor (δ : B →ₗ[R] B ⊗[R] S) (h : ∀ b, step δ (δ b) = 0)
    (z : B ⊗[R] S) : rTensor S (step δ) (rTensor S δ z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul x y => rw [rTensor_tmul, rTensor_tmul, h, TensorProduct.zero_tmul]

/-- The chain relation propagates under the recursive formula. -/
public theorem step_closed (δ : B →ₗ[R] B ⊗[R] S) (h : ∀ b, step δ (δ b) = 0)
    (z : B ⊗[R] S) : step (step δ) (step δ z) = 0 := by
  rw [step_apply, step_apply δ z, map_sub, rTensor_tmul, kill_tensor δ h, sub_zero,
    step_apply, sub_self]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
