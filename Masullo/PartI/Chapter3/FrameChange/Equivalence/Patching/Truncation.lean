module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Arithmetic
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Lifting
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Complete I.3.5.7. Truncation and reduction of changes of lattice. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
local notation "L(" A "," p ")" => AdicCompletion (Ideal.span {((p : ℕ) : A)}) A
local notation "C(" A "," p ")" => Localization.Away (p : L(A,p))
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

variable (R : Type) [CommRing R] (m : ℕ)
local notation "u(" R ")" => algebraMap S Ah(R) h

private theorem pow_zero (n : ℕ) :
    algebraMap Ah(R) (Localization.Away (n : Am(R,m))) (u(R) ^ m) = 0 := by
  have he : Ideal.Quotient.mk (hIdeal(Ah(R)) ^ m) (u(R) ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  rw [IsScalarTower.algebraMap_apply Ah(R) Am(R,m),Ideal.Quotient.algebraMap_eq,he,map_zero]

theorem open_nil : IsNilpotent (algebraMap Ah(R) Bm(R,m) u(R)) :=
  ⟨m, by rw [← map_pow]; exact pow_zero R m _⟩

variable {M : Type} [AddCommGroup M] [Module Ah(R) M]

theorem widen_truncation (v : Bt(R,m) ⊗[Ah(R)] M) : u(R) ^ m • v = 0 := by
  rw [← IsScalarTower.algebraMap_smul Bt(R,m),pow_zero,zero_smul]

theorem next_surjective (M : Type) [AddCommGroup M] [Module Ah(R) M] :
    Function.Surjective ((precNext R m).toLinearMap.rTensor M) :=
  LinearMap.rTensor_surjective M (precNext_surjective R m)

/-- The image on generators of a normalized change at the lower level. -/
theorem widen_change (b : M →ₗ[Ah(R)] Bm(R,m) ⊗[Ah(R)] M) (v : M) :
    (precWiden R m).toLinearMap.rTensor M
        (change u(R) b (open_nil R m) (1 ⊗ₜ[Ah(R)] v)) =
      (precNext R m).toLinearMap.rTensor M (1 ⊗ₜ[Ah(R)] v) +
        u(R) • ((precWiden R m).toLinearMap.rTensor M (b v)) := by
  rw [change_apply,map_add,map_smul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,map_one,map_one]

end Masullo.ADII.Scholze.Patching
