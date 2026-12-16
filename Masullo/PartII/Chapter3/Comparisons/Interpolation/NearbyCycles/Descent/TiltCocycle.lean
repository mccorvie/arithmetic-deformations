module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltObstruction

/-! Complete II.3.8.4.1. The extra tensor factor in the
augmented Amitsur complex kills the obstruction to a primitive. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

open scoped TensorProduct
open LinearMap TensorProduct
variable {p : ℕ} {X : Stage.{u} p}

private theorem kill {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R S] [Algebra R A] (d : R) (U : Submodule R A) (v : A ⊗[R] S) :
    rTensor S (residual d U 3).mkQ (d ^ 3 • v) = 0 := by
  induction v using TensorProduct.inductionOn with
  | add y w hy hw => rw [smul_add, map_add, hy, hw, add_zero]
  | tmul a s =>
    have h : (residual d U 3).mkQ (d ^ 3 • a) = 0 := by
      rw [← mem_ker, Submodule.ker_mkQ, Algebra.smul_def, map_pow]
      exact small (dvd_mul_right _ _)
    rw [TensorProduct.smul_tmul', rTensor_tmul, h, zero_tmul]

private theorem boundary {R A S E : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R S] [Algebra R A] [AddCommGroup E] [Module R E]
    (d : R) (U : Submodule R A) (δ : E →ₗ[R] A)
    (hδ : ∀ y, δ y ∈ U) (t : E ⊗[R] S) :
    rTensor S (residual d U 3).mkQ (rTensor S δ t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add y w hy hw => rw [map_add, map_add, hy, hw, add_zero]
  | tmul y s =>
    have h : (residual d U 3).mkQ (δ y) = 0 := by
      rw [← mem_ker, Submodule.ker_mkQ, mem_residual]
      exact ⟨_, hδ y, by rw [sub_self]; exact dvd_zero _⟩
    rw [rTensor_tmul, rTensor_tmul, h, zero_tmul]

/-- If the cocycle equation holds modulo d³ in the tensor term, taking
the quotient by the image of the previous differential and d³ kills
the class tensored with one. In the recursive Amitsur complex t is z
viewed in the tensor presentation of its degree. -/
public theorem of_cocycle {E : Type u} [AddCommGroup E] [Module X.R E]
    (δ : E →ₗ[X.R] X.A) (hδ : ∀ y, δ y ∈ X.U) {z : X.A}
    (h : letI := X.f.toAlgebra
         ∃ t : E ⊗[X.R] X.S, algebraMap X.R (X.A ⊗[X.R] X.S) X.d ^ 3 ∣
           z ⊗ₜ[X.R] (1 : X.S) - rTensor X.S δ t) : Vanishes X z := by
  let := X.f.toAlgebra
  obtain ⟨t, v, hv⟩ := h
  rw [← map_pow, ← Algebra.smul_def] at hv
  have he := congrArg (rTensor X.S (residual X.d X.U 3).mkQ) hv
  rw [map_sub, boundary _ _ δ hδ, kill, sub_zero, rTensor_tmul] at he
  exact he

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
