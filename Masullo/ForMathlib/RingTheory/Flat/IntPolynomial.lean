module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Int

/-! Flat modules over `ℤ[X]`: the regular pair `(X - 1, p)` and torsion-freeness modulo `X - 1`. -/

public section
namespace Masullo.IntPolynomialFlat

open Polynomial in
/-- In a flat `ℤ[X]`-module every relation `(X-1)u + p w = 0` with `p` prime is a Koszul relation. -/
theorem flat_pair {M : Type*} [AddCommGroup M] [Module ℤ[X] M] [Module.Flat ℤ[X] M]
    {p : ℕ} (hp : p.Prime) {u w : M} (H : (X - 1 : ℤ[X]) • u + (p : ℤ[X]) • w = 0) :
    ∃ y, u = (p : ℤ[X]) • y ∧ w = -(X - 1 : ℤ[X]) • y := by
  obtain ⟨k, a, y, hxy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := ![(X - 1 : ℤ[X]), (p : ℤ[X])]) (x := ![u, w])
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using H)
  have hprime : Prime (p : ℤ[X]) := by
    rw [← map_natCast C]
    exact Polynomial.prime_C_iff.mpr (Nat.prime_iff_prime_int.mp hp)
  have hndvd : ¬ (p : ℤ[X]) ∣ X - 1 := by
    rw [← map_natCast C, Polynomial.C_dvd_iff_dvd_coeff]
    intro hd
    have h1 := hd 1
    rw [coeff_sub, coeff_X_one, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), sub_zero] at h1
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h1)
  have hj (j : Fin k) : ∃ t, a 0 j = p * t ∧ a 1 j = -(X - 1) * t := by
    have hj := ha j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hj
    have hd : (p : ℤ[X]) ∣ (X - 1) * a 0 j := ⟨-a 1 j, by linear_combination hj⟩
    obtain ⟨t, ht⟩ := (hprime.dvd_or_dvd hd).resolve_left hndvd
    refine ⟨t, ht, ?_⟩
    have hp0 : (p : ℤ[X]) ≠ 0 := hprime.ne_zero
    apply mul_left_cancel₀ hp0
    linear_combination hj - (X - 1) * ht
  choose t ht using hj
  refine ⟨∑ j, t j • y j, ?_, ?_⟩
  · rw [show u = ![u, w] 0 from rfl, hxy 0, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(ht j).1, mul_smul]
  · rw [show w = ![u, w] 1 from rfl, hxy 1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(ht j).2, mul_smul]

open Polynomial in
/-- A flat `ℤ[X]`-module modulo `X - 1` has no torsion by positive integers. -/
theorem flat_torsion {M : Type*} [AddCommGroup M] [Module ℤ[X] M] [Module.Flat ℤ[X] M]
    {n : ℕ} (hn : 0 < n) {w y : M} (H : (n : ℤ[X]) • w = (X - 1 : ℤ[X]) • y) :
    ∃ z, w = (X - 1 : ℤ[X]) • z := by
  induction n using Nat.strong_induction_on generalizing w y with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      exact ⟨y, by simpa only [Nat.cast_one, one_smul] using H⟩
    have hp := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn)
    have H' : (X - 1 : ℤ[X]) • y + (n.minFac : ℤ[X]) • (-((m : ℤ[X]) • w)) = 0 := by
      rw [smul_neg, ← mul_smul, ← Nat.cast_mul, ← hm, H, add_neg_cancel]
    obtain ⟨z, _, hz⟩ := flat_pair hp H'
    have hmlt : m < n := by
      rcases hp.two_le with h2
      nlinarith [hm, hp.two_le]
    exact ih m hmlt hm0 (y := z) (neg_injective (by rw [hz, neg_smul]))


end Masullo.IntPolynomialFlat
