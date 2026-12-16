module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMatrix
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Complete II.3.8.4.1. Projecting one tensor factor modulo
the sum of the image and the cube of the parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u


open scoped TensorProduct
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The submodule of elements of the target with a lift to order three. -/
@[expose] public def lifted (d : R) (S : Type u) [CommRing S] [Algebra R S] : Submodule R S where
  carrier := {z | Lift d (algebraMap R S) z}
  zero_mem' := ⟨0, by rw [map_zero, sub_zero]; exact dvd_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, by rw [map_add, add_sub_add_comm]; exact dvd_add ha hb⟩
  smul_mem' := by
    rintro t x ⟨a, ha⟩
    exact ⟨t*a, by rw [Algebra.smul_def, map_mul, ← mul_sub]; exact dvd_mul_of_dvd_right ha _⟩

/-- Membership is the explicit congruence used for the columns of a system. -/
public theorem mem_lifted {d : R} {z : S} :
    z ∈ lifted d S ↔ Lift d (algebraMap R S) z := Iff.rfl

open LinearMap TensorProduct

private theorem kill (d : R) (y : S ⊗[R] S) :
    rTensor S (lifted d S).mkQ (d ^ 3 • y) = 0 := by
  induction y using TensorProduct.inductionOn with
  | add y w hy hw => rw [smul_add, map_add, hy, hw, add_zero]
  | tmul x y =>
    have h : (lifted d S).mkQ (d ^ 3 • x) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, mem_lifted]
      refine ⟨0, ?_⟩
      rw [map_zero, zero_sub, dvd_neg, Algebra.smul_def, map_pow]
      exact dvd_mul_right _ _
    rw [TensorProduct.smul_tmul', rTensor_tmul, h, zero_tmul]

/-- After taking the quotient, the third tensor congruence kills the
class of the numerator tensored with one. -/
public theorem vanish {d : R} {z : S}
    (h : algebraMap R (S ⊗[R] S) d ^ 3 ∣ z ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] z) :
    (lifted d S).mkQ z ⊗ₜ[R] (1 : S) = 0 := by
  have h1 : (lifted d S).mkQ 1 = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, mem_lifted]
    exact ⟨1, by rw [map_one, sub_self]; exact dvd_zero _⟩
  obtain ⟨y, hy⟩ := h
  rw [← map_pow, ← Algebra.smul_def] at hy
  have he := congrArg (rTensor S (lifted d S).mkQ) hy
  rw [map_sub, rTensor_tmul, rTensor_tmul, h1, zero_tmul, sub_zero, kill] at he
  exact he

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
