module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurPerfect

/-! Complete II.3.8.4.1. Lifting one digit of an approximate
primitive without assuming the parameter is regular. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {p : ℕ} {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A]
variable {C : Type u} [CommRing C] [Algebra R C]
    {d : R} {f : B →ₗ[R] A} {g : A →ₗ[R] C}

local notation "a" => algebraMap R A d
local notation "c" => algebraMap R C d

/-- One fixed-precision lifting property for a pair of linear maps.
The right term is where parameter torsion needs to be controlled. -/
public structure Liftable (d : R) (f : B →ₗ[R] A) (g : A →ₗ[R] C) : Prop where
  reduced : IsReduced C
  complex : ∀ y, g (f y) = 0
  lift : ∀ z, algebraMap R C d ^ 3 ∣ g z →
    ∃ y, algebraMap R A d ^ 3 ∣ f y - algebraMap R A d * z

private theorem cancel_digit [IsReduced C] {x : C} {k : ℕ}
    (h : c^(k+2) ∣ c^k*x) : c^3 ∣ c*x := by
  obtain ⟨w, hw⟩ := h
  rw [pow_add, mul_assoc] at hw
  have he : c^k * (x - c^2*w) = 0 := by rw [mul_sub, hw, sub_self]
  have hv : c * (x - c^2*w) = 0 := by
    refine IsReduced.eq_zero _ ⟨k+1, ?_⟩
    rw [mul_pow, pow_succ c, pow_succ' (_-_), mul_mul_mul_comm, he, zero_mul]
  rw [mul_sub, sub_eq_zero] at hv
  exact ⟨w, by rw [hv, ← mul_assoc, ← pow_succ']⟩

/-- A correction divisible by d^n increases the precision of the
boundary from n+2 to n+3, provided the cocycle is known through n+4.
Only the fixed estimate at the cube of d is invoked. -/
public theorem Liftable.improve (h : Liftable d f g) {z : A} {y : B} {n : ℕ}
    (hz : c^(n+2+2) ∣ g z) (hy : a^(n+2) ∣ f y - a*z) :
    ∃ u : B, a^(n+3) ∣ f (y - d^n • u) - a*z := by
  obtain ⟨v, hv⟩ := hy
  have he := congrArg g hv
  rw [map_sub, h.complex, zero_sub, ← Algebra.smul_def, ← map_pow, ← Algebra.smul_def,
    map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, map_pow] at he
  let := h.reduced
  have hh : c^3 ∣ g (a*v) := by
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
    apply cancel_digit (k := n+2)
    rw [← he]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hz _)
  obtain ⟨u, hu⟩ := h.lift _ hh
  refine ⟨u, ?_⟩
  have he' := mul_dvd_mul (dvd_refl (a^n)) hu
  rw [← pow_add, mul_sub, ← mul_assoc _ a, ← mul_assoc _ a, ← pow_succ, ← pow_succ] at he'
  rw [map_sub, map_smul, Algebra.smul_def, map_pow, sub_right_comm, hv, ← neg_sub, dvd_neg]
  exact he'

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
