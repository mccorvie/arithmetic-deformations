module

public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal.DividedPowers
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! A divisibility step for the crystalline fibre in ADIV 5.1.2. -/

namespace Masullo.ADIV.PrimeComparison

open Nat TauCeti TauCeti.DeltaRing

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p R]

private theorem iterate_division (hr : IsLeftRegular (p : R)) (x : R)
    (hx : (p : R) ∣ frobenius p R x) :
    ∃ y : R, x ^ p = (p : R) * y ∧ (p : R) ∣ frobenius p R y := by
  obtain ⟨z, hz⟩ := hx
  have h : x ^ p = (p : R) * (z - delta p x) := by
    rw [mul_sub, ← hz, frobenius_apply, add_sub_cancel_right]
  refine ⟨_, h, ?_⟩
  have he := congrArg (frobenius p R) h
  rw [map_pow, hz, map_mul, map_natCast, mul_pow] at he
  obtain ⟨k, hk⟩ := pow_dvd_pow (p : R) hp.out.two_le
  refine ⟨k * z ^ p, hr ?_⟩
  change (p : R) * _ = (p : R) * _
  rw [← he, hk, pow_two, mul_assoc, mul_assoc]

private theorem power_division (hr : IsLeftRegular (p : R)) (n : ℕ) (x : R)
    (hx : (p : R) ∣ frobenius p R x) :
    (p : R) ^ multiplicity p n.factorial ∣ x ^ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨y, hy, hy'⟩ := iterate_division hr x hx
    have hrec := ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.out.one_lt) y hy'
    rw [← multiplicity_mul_div_factorial (p := p) n, multiplicity_factorial_mul,
      Nat.add_comm, pow_add]
    refine dvd_trans ?_ (pow_dvd_pow x (Nat.mul_div_le n p))
    rw [pow_mul, hy, mul_pow]
    exact mul_dvd_mul_left _ hrec

/-- ADIV 5.1.2. Elements whose Frobenius lies in pR admit all factorial divisions.
Use the canonical divided powers on the factorial divisibility ideal as a target for
the ordinary PD envelope. The prime-to-p units condition holds for p-complete R. -/
public theorem mem_factorialDvdPowIdeal_of_dvd_frobenius (hr : IsLeftRegular (p : R))
    (hu : ∀ n : ℕ, p.Coprime n → IsUnit (n : R)) {x : R}
    (hx : (p : R) ∣ frobenius p R x) : x ∈ factorialDvdPowIdeal R := by
  refine mem_factorialDvdPowIdeal.mpr fun n => ?_
  have h := power_division hr n x hx
  rw [multiplicity_eq_factorization hp.out] at h
  have h' := mul_dvd_mul h
    ((hu _ (coprime_ordCompl hp.out (factorial_ne_zero n))).dvd : _ ∣ (1 : R))
  rw [mul_one] at h'
  have he : (p : R) ^ n.factorial.factorization p * (ordCompl[p] n.factorial : R) =
      (n.factorial : R) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact congrArg (fun m : ℕ => (m : R)) (ordProj_mul_ordCompl_eq_self n.factorial p)
  rwa [he] at h'

end Masullo.ADIV.PrimeComparison
