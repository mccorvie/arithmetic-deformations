module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Criterion
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Complete II.3.8.4.1. Laurent approximation and reflection for a map
which is an isomorphism modulo every positive power of the parameter.
Clearing one more denominator handles torsion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (t : R) (f : R →+* S) [Algebra R A] [Algebra S B]
    [IsLocalization.Away t A] [IsLocalization.Away (f t) B]
    (g : A →+* B)
    (comm : ∀ r, g (algebraMap R A r) = algebraMap S B (f r))

local notation "j" => algebraMap R A
local notation "k" => algebraMap S B

include comm in
/-- Every Laurent element is congruent modulo the open subgroup to an
element of the source Laurent ring. -/
public theorem approximate (hd : ∀ (n : ℕ) (b : S), ∃ a, (f t)^n ∣ b - f a) (y : B) :
    ∃ x, small k (f t) (y - g x) := by
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (f t) y
  obtain ⟨a,c,hc⟩ := hd (n+1) b
  have hu := IsLocalization.Away.algebraMap_pow_isUnit (S := A) t n
  obtain ⟨x,hx⟩ := (show j t ^ n ∣ j a from hu.dvd)
  have hxa : x * j t ^ n = j a := (mul_comm _ _).trans hx.symm
  refine ⟨x, c, ?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := B) (f t) n).mul_left_inj.mp
  rw [sub_mul, hb, ← comm, ← map_pow, ← map_mul, hxa, comm, ← map_sub, hc, pow_succ,
    map_mul, map_mul, map_pow, map_mul, map_pow g, comm]
  ac_rfl

include comm in
/-- The open subgroup pulls back exactly, without assuming injectivity of
either localization or of the original ring map. -/
public theorem reflect (hi : ∀ (n : ℕ) (a : R), (f t)^n ∣ f a → t^n ∣ a) (x : A) :
    small j t x ↔ small k (f t) (g x) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨f a, by rw [comm, map_mul f]⟩
  rintro ⟨c, hc⟩
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj t x
  have h : k (f a) = k ((f t)^(n+1) * c) := by
    rw [← comm, ← ha, map_mul g, hc, map_pow g, comm, pow_succ, map_mul, map_mul, map_mul, map_pow]
    ac_rfl
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (f t) h
  have hdiv : (f t)^(m+n+1) ∣ f (t^m * a) := by
    refine ⟨c, ?_⟩
    rw [map_mul, map_pow, hm, ← mul_assoc, ← pow_add, Nat.add_assoc]
  obtain ⟨d, hd⟩ := hi _ _ hdiv
  refine ⟨d, ?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := A) t (m+n)).mul_left_inj.mp
  have he := congrArg j hd
  rw [map_mul, map_mul, map_pow, pow_succ, map_mul, map_pow, ← ha] at he
  rw [pow_add] at he
  rw [map_mul, pow_add]
  exact (show x * (j t ^ m * j t ^ n) = j t ^ m * (x * j t ^ n) by ac_rfl).trans
    (he.trans (by ac_rfl))

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
