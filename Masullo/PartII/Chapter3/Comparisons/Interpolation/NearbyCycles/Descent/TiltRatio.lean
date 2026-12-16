module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltBinary
public import Mathlib.Algebra.Polynomial.Laurent

/-! Complete II.3.8.4.1. The Laurent calculation for the charts
on which two specified elements become comparable. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

open LaurentPolynomial
open Polynomial (toLaurent X)
open scoped Polynomial

variable {R : Type u} [CommRing R]

private theorem trunc_invert (y : R[X]) :
    ∃ r : R, trunc (invert (toLaurent y)) = Polynomial.C r := by
  induction y using Polynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by rw [map_add, map_add, map_add, ha, hb, map_add]⟩
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, map_mul, invert_C, invert_T, trunc_C_mul_T]
    cases n with
    | zero => exact ⟨a, by simp⟩
    | succ n => exact ⟨0, by rw [ite_eq_right (by omega), map_zero]⟩

private theorem common (x y : R[X]) (h : toLaurent x = invert (toLaurent y)) :
    ∃ r, x = Polynomial.C r ∧ y = Polynomial.C r := by
  obtain ⟨r, hr⟩ := trunc_invert y
  rw [← h, Polynomial.trunc_toLaurent] at hr
  refine ⟨r, hr, Polynomial.toLaurent_injective (invert.injective ?_)⟩
  rw [← h, hr, Polynomial.toLaurent_C, invert_C]

/-- The constant term stays on the first chart. The strictly negative
part has one extra factor of the inverse variable. -/
public theorem parts (w : R[T;T⁻¹]) :
    ∃ x y : R[X], w = toLaurent x + invert (toLaurent y) * T (-1) := by
  induction w using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, b, rfl⟩ := hf
    obtain ⟨c, d, rfl⟩ := hg
    exact ⟨a+c, b+d, by rw [map_add, map_add, map_add, add_mul, add_add_add_comm]⟩
  | C_mul_T n a =>
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      exact ⟨Polynomial.monomial n a, 0, by
        rw [Polynomial.toLaurent_C_mul_T, map_zero, map_zero, zero_mul, add_zero]⟩
    · refine ⟨0, Polynomial.monomial (-n-1).toNat a, ?_⟩
      rw [map_zero, zero_add, Polynomial.toLaurent_C_mul_T, map_mul, invert_C, invert_T,
        mul_assoc, ← T_add, show -((-n-1).toNat : ℤ) + -1 = n by omega]

/-- The relation adjoining a quotient of a by b, without cancelling b. -/
@[expose] public def ratio (a b : R) : R[X] := Polynomial.C a - Polynomial.C b * X

/-- Reversing the ratio on the overlap changes its relation by a unit. -/
public theorem swap (a b : R) :
    toLaurent (ratio a b) * T (-1) = -invert (toLaurent (ratio b a)) := by
  simp only [ratio, map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
    invert_C, invert_T, sub_mul, mul_assoc, ← T_add, neg_sub]
  rw [show (1 : ℤ) + -1 = 0 by decide, T_zero, mul_one]

/-- Whenever two polynomials agree on the overlap, they are represented
by a common constant on the two charts. -/
public theorem common_mod (a b : R) (x y : R[X])
    (h : toLaurent (ratio a b) ∣ toLaurent x - invert (toLaurent y)) :
    ∃ r, ratio a b ∣ x - Polynomial.C r ∧ ratio b a ∣ y - Polynomial.C r := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨u, v, rfl⟩ := parts w
  have he : toLaurent (x - ratio a b * u) = invert (toLaurent (y - ratio b a * v)) := by
    rw [map_sub, map_sub, map_sub, ← sub_eq_zero, sub_sub_sub_comm, hw, mul_add,
      mul_left_comm _ (invert (toLaurent v)), swap, mul_neg, ← sub_eq_add_neg,
      map_mul, map_mul, map_mul, mul_comm (invert (toLaurent v)), sub_self]
  obtain ⟨r, hx, hy⟩ := common _ _ he
  exact ⟨r, ⟨u, by rw [← hx, sub_sub_cancel]⟩, v, by rw [← hy, sub_sub_cancel]⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
