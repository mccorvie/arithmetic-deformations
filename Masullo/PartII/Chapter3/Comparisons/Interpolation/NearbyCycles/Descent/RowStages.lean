module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowApprox

/-! Complete II.3.8.4.1. Direct perfection commutes with reduction
in the sense needed for the Artin–Schreier comparison. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing RingHom.IterateColimit

local notation:max "π" p:arg A:arg => Ideal.Quotient.mk (Ideal.span {(p : A)})
local notation:max "Q" p:arg A:arg => (A ⧸ Ideal.span {(p : A)})

variable (p : ℕ) [hp : Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A]

local notation "F" => DeltaRing.frobenius p A
local notation "C" => ColimPerfection p A

public theorem prime_zero (p : ℕ) (R : Type*) [CommRing R] : (p : Q p R) = 0 := by
  rw [← map_natCast (π p R), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private theorem power (i : ℕ) (x : A) :
    π p A ((F)^[i] x) = (π p A x)^(p^i) := by
  induction i with
  | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast, prime_zero, zero_mul, add_zero, ih, ← pow_mul, pow_succ]

/-- Every element of the reduced direct perfection occurs at one stage. -/
public theorem stage_exists (z : Q p (C)) :
    ∃ (i : ℕ) (x : Q p A), reduce p (mk (F) i) x = z := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨i, x, rfl⟩ := exists_eq_mk z
  exact ⟨i, π p A x, reduce_mk _ _ _⟩

/-- The original parameter is the p^i-th power of its image at stage i. -/
public theorem stage_power (i : ℕ) (x : Q p A) :
    reduce p (mk (F) i) (x ^ (p^i)) = reduce p (initial p A) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← power, reduce_mk, reduce_mk, initial, ← of_eq_mk]

/-- A suitable power of Frobenius lands in the image. -/
public theorem stage_image (z : Q p (C)) :
    ∃ (n : ℕ) (x : Q p A), z ^ (p^n) = reduce p (initial p A) x := by
  obtain ⟨i, x, rfl⟩ := stage_exists p A z
  exact ⟨i, x, (map_pow _ _ _).symm.trans (stage_power p A i x)⟩

/-- Any element of the kernel is killed at a finite stage. -/
public theorem stage_kernel (x : Q p A) (hx : reduce p (initial p A) x = 0) :
    ∃ n : ℕ, x ^ (p^n) = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [reduce_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨i, z, rfl⟩ := exists_eq_mk y
  have he : mk (F) i ((F)^[i] x) = mk (F) i ((p : A) * z) := by
    rw [← of_eq_mk, map_mul, map_natCast]
    exact hy
  obtain ⟨k, hk⟩ := mk_eq_mk_iff.mp he
  refine ⟨k+i, ?_⟩
  rw [← power, Function.iterate_add_apply, hk, power, map_mul, map_natCast, prime_zero,
    zero_mul, zero_pow (pow_ne_zero _ hp.out.ne_zero)]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
