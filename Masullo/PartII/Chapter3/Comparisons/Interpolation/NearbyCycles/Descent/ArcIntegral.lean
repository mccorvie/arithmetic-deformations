module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDenominator
public import Mathlib.RingTheory.AdicCompletion.Basic

/-! Complete II.3.8.4.1. Detection in the generic fibre by integral divisibility
when the localization kernel is killed by p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u

open TauCeti
variable {R W : Type*} [CommRing R] [CommRing W] [Algebra R W]
    {p : ℕ} [hp : Fact p.Prime] [IsLocalization.Away (p : R) W]

local notation "j" => algebraMap R W
local notation "A" => (⊥ : Subalgebra R W)

local notation "uₚ" => (IsLocalization.Away.invSelf (p : R) : W)

private theorem divide (hc : (A).IsPRootClosed p) (x : R)
    (h : ∀ n : ℕ, IsIntegral R (j x * uₚ ^ n)) (n : ℕ) :
    ∃ y : R, j x = j ((p : R) ^ n * y) := by
  obtain ⟨y, hy⟩ := Algebra.mem_bot.mp (clear hc (h (n + 1)))
  refine ⟨y, ?_⟩
  rw [map_mul, map_pow, hy, ← mul_assoc, ← pow_succ, mul_left_comm,
    ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- If every p-power denominator gives an integral fraction, the numerator
vanishes in the generic fibre. No torsion-freeness assumption is needed. -/
public theorem vanishes [IsHausdorff (Ideal.span {(p : R)}) R]
    (hc : (A).IsPRootClosed p) (hk : ∀ z : R, j z = 0 → (p : R) * z = 0)
    (x : R) (h : ∀ n : ℕ, IsIntegral R (j x * uₚ ^ n)) : j x = 0 := by
  have he : (p : R) * x = 0 := by
    apply IsHausdorff.haus' (I := Ideal.span {(p : R)})
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨y, hy⟩ := divide hc x h n
    have hz := hk (x - (p : R) ^ n * y) (by rw [map_sub, hy, sub_self])
    rw [mul_sub, sub_eq_zero] at hz
    rw [hz, mul_left_comm]
    exact dvd_mul_right _ _
  apply (IsLocalization.Away.algebraMap_isUnit (S := W) (p : R)).mul_right_inj.mp
  rw [← map_mul, he, map_zero, mul_zero]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
