module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltFactor

/-! Complete II.3.8.4.1. A pivot in the base ring also
controls approximation for an arbitrary Frobenius-stable image. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {d : R} {U : Submodule R A} {p : ℕ} [hp : Fact p.Prime] {z : A}

local notation "j" => algebraMap R A

variable {S : Type u} [CommRing S] {f : R →+* S}

/-- Any multiple of d³ is zero to the required precision. -/
public theorem small (hz : j d ^ 3 ∣ z) : z ∈ residual d U 3 := by
  exact mem_residual.mpr ⟨0, U.zero_mem, by rw [zero_sub, dvd_neg]; exact hz⟩

include hp in
/-- Transfer the congruence on a pivot multiple to a coefficient
divisible by that pivot on the covering algebra. The cochain ring A
and the covering algebra S can be different. -/
public theorem transfer (hU : Stable p U) (hpA : (p : A) = 0)
    (hf : ArcUntilt.Covers d f) {a b : R} (ha : a ∣ d ^ 3)
    (hb : f a ∣ f b) (hz : j a * z ∈ residual d U 3) :
    Approx p d U (j b * z) := by
  intro K
  obtain ⟨k, t, ht, w, hw⟩ := reflect_factor p hf ha hb K
  refine ⟨k, t, ht, ?_⟩
  have hu := mul_mem (raise hU hpA hz k) w
  rw [mul_pow, ← mul_assoc, mul_comm (j w), ← map_pow, ← map_mul, ← hw] at hu
  rw [mul_pow, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul]
  exact hu

include hp in
/-- If a coefficient is divisible on the cover by d³ then any term
with this coefficient admits the prescribed scaled approximations. -/
public theorem negligible (hU : Stable p U) (hpA : (p : A) = 0)
    (hf : ArcUntilt.Covers d f) {b : R} (hb : f (d ^ 3) ∣ f b) (x : A) :
    Approx p d U (j b * x) := by
  apply transfer hU hpA hf (dvd_refl _) hb
  rw [map_pow]
  exact small (dvd_mul_right _ _)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
