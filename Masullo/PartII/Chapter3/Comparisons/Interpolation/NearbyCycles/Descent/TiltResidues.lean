module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltDigit
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! Complete II.3.8.4.1. Principal-adic Cauchy sequences in an
algebra regarded as a module over its base. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {p : ℕ} {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A]
variable {C : Type u} [CommRing C] [Algebra R C]
    {d : R} {f : B →ₗ[R] A} {g : A →ₗ[R] C}

local notation "a" => algebraMap R A d
local notation "c" => algebraMap R C d
local notation "J" => Ideal.span (singleton d : Set R)
open AdicCompletion

/-- Congruences over R are divisibility by the corresponding power
of the structure map in the algebra. -/
public theorem mod_iff {n : ℕ} {x y : A} :
    x ≡ y [SMOD ((J)^n • ⊤ : Submodule R A)] ↔ a^n ∣ x-y := by
  rw [SModEq.def, Submodule.Quotient.eq, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Algebra.smul_def, map_pow]
  exact exists_congr fun u ↦ eq_comm

/-- Move an approximation from a later term of a Cauchy sequence
to an earlier one. -/
public theorem reduce_precision (z : AdicCauchySequence (J) A)
    {m n : ℕ} (hle : m ≤ n) {w : A} (h : a^m ∣ w - a*z n) :
    a^m ∣ w - a*z m := by
  have e : a^m ∣ z n - z m := mod_iff.mp (z.property hle).symm
  have hv := dvd_add h (dvd_mul_of_dvd_right e a)
  rwa [mul_sub, sub_add_sub_cancel] at hv

/-- Closedness in the completion gives the finite-order cocycle
equation on every representative. -/
public theorem finite_closed (z : AdicCauchySequence (J) A)
    (hz : AdicCompletion.map (J) g (AdicCompletion.mk (J) A z) = 0) (n : ℕ) :
    c^n ∣ g (z n) := by
  have he := congrArg (fun w : AdicCompletion (J) C ↦ w.val n) hz
  have h : g (z n) ≡ 0 [SMOD ((J)^n • ⊤ : Submodule R C)] := by
    rw [SModEq.def, Submodule.Quotient.mk_zero]
    exact he
  rwa [mod_iff, sub_zero] at h

/-- Equality of a completed boundary with d times the given cocycle
is detected on compatible finite approximations. -/
public theorem completed_eq (z : AdicCauchySequence (J) A) (y : AdicCauchySequence (J) B)
    (hy : ∀ n, a^n ∣ f (y n) - a*z n) :
    AdicCompletion.map (J) f (AdicCompletion.mk (J) B y) =
      d • AdicCompletion.mk (J) A z := by
  refine AdicCompletion.ext fun n ↦ ?_
  have h := mod_iff.mpr (hy n)
  rw [← Algebra.smul_def] at h
  exact h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
