module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Adic
public import Mathlib.FieldTheory.Perfect

/-! Complete II.3.8.4.1. The Artin–Schreier equation on the generic open
of a perfect ring. Only the residue ring needs the root property. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Absolute
open Completed

variable {p : ℕ} {R : Type*} [CommRing R]

private theorem improve (hp : p.Prime) (hz : (p : R) = 0)
    (perf : PerfectRing R p) (t : R)
    (root : ∀ a b : R, ∃ z : R, t ∣ a * z - z ^ p - b)
    (n : ℕ) (a b : R) : ∃ z : R, t ^ (p ^ n) ∣ a * z - z ^ p - b := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, pow_one]
    exact root a b
  | succ n ih =>
    obtain ⟨c,hc⟩ := perf.bijective_frobenius.surjective a
    obtain ⟨d,hd⟩ := perf.bijective_frobenius.surjective b
    change c ^ p = a at hc
    change d ^ p = b at hd
    obtain ⟨z,h⟩ := ih c d
    refine ⟨z^p, ?_⟩
    have he := pow_dvd_pow_of_dvd h p
    rwa [power_sub hp hz, power_sub hp hz, mul_pow, hc, hd, ← pow_mul, ← pow_succ] at he

private theorem precision (hp : p.Prime) (hz : (p : R) = 0)
    (perf : PerfectRing R p) (t : R)
    (root : ∀ a b : R, ∃ z : R, t ∣ a * z - z ^ p - b)
    (n : ℕ) (a b : R) : ∃ z : R, t ^ n ∣ a * z - z ^ p - b := by
  obtain ⟨z,h⟩ := improve hp hz perf t root n a b
  exact ⟨z,(pow_dvd_pow t (Nat.lt_pow_self hp.one_lt (n := n)).le).trans h⟩

section
variable (t : R) {S : Type*} [CommRing S] [Algebra R S] [IsLocalization.Away t S]
local notation "j" => algebraMap R S

private theorem divide (a z w : R) (n : ℕ) (x : S)
    (hx : x * j t ^ n = j a)
    (hw : (t^n)^(p-1) * z - z^p - (t^n)^(p-1) * a = t^(n*p+1) * w)
    (hp : p.Prime) :
    ∃ y : S, y - y^p - x = j (t*w) := by
  have hu := IsLocalization.Away.algebraMap_pow_isUnit (S := S) t n
  obtain ⟨y, hy⟩ := (show j t ^ n ∣ j z from hu.dvd)
  refine ⟨y, ?_⟩
  apply (hu.pow p).mul_left_inj.mp
  have h := congrArg j hw
  rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, hy, ← hx,
    map_mul, pow_succ, pow_mul, map_mul, map_pow, map_pow, mul_pow] at h
  have hpow : (j t ^ n)^(p-1) * j t ^ n = (j t ^ n)^p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  rw [mul_comm x, ← mul_assoc, hpow, ← mul_assoc _ _ x, hpow] at h
  rw [sub_mul, sub_mul, map_mul]
  convert h using 1 <;> ac_rfl

end

section
variable {S : Type*} [CommRing S] [Algebra R S]
local notation "j" => algebraMap R S

/-- Surjectivity on the localization follows by clearing the denominator,
solving a scaled equation modulo t, improving its precision by Frobenius,
then removing the error in the open ideal by contraction. -/
public theorem surjective (hp : p.Prime) (hz : (p : R) = 0)
    (perf : PerfectRing R p) (t : R)
    [IsLocalization.Away t S] (hc : Contracts p t)
    (root : ∀ a b : R, ∃ z : R, t ∣ a * z - z ^ p - b) :
    Function.Surjective (fun y : S => y - y^p) := by
  intro x
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj t x
  obtain ⟨z,w,hw⟩ := precision hp hz perf t root (n*p+1) ((t^n)^(p-1)) ((t^n)^(p-1)*a)
  obtain ⟨y,hy⟩ := divide t a z w n x ha hw hp
  obtain ⟨b,hb⟩ := hc.1 w
  have hS : (p : S) = 0 := by rw [← map_natCast j, hz, map_zero]
  refine ⟨y - j (t*b), ?_⟩
  change y - j (t*b) - (y - j (t*b))^p = x
  rw [power_sub hp hS, sub_sub_sub_comm, ← map_pow, ← map_sub, ← hb, ← hy, sub_sub_cancel]

end
end Masullo.ADIV.Interpolation.NearbyCycles.Absolute
