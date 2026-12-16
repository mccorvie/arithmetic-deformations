module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRescale

/-! Complete II.3.8.4.1. Solving the single pivot term of a
system of linear relations modulo the cube of the parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

/-- Exact lift up to an error divisible by the cube of the parameter. -/
@[expose] public def Lift {R S : Type u} [CommRing R] [CommRing S] (d : R)
    (f : R →+* S) (z : S) : Prop := ∃ y, f d ^ 3 ∣ f y - z

/-- A lifted value remains lifted after a linear column operation. -/
public theorem Lift.sub_mul {w : S} (hz : Lift d f z) (hw : Lift d f w) (a : R) :
    Lift d f (z - f a * w) := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨y, hy⟩ := hw
  refine ⟨x-a*y, ?_⟩
  rw [map_sub, map_mul, sub_sub_sub_comm, ← mul_sub]
  exact dvd_sub hx (dvd_mul_of_dvd_right hy _)

/-- Transport a congruence across any commuting square. -/
public theorem Lift.map {A T : Type u} [CommRing A] [CommRing T] (hz : Lift d f z)
    {i : R →+* A} {g : A →+* T} {l : S →+* T} (he : l.comp f = g.comp i) :
    Lift (i d) g (l z) := by
  obtain ⟨x, hx⟩ := hz
  have he' (a : R) : l (f a) = g (i a) := RingHom.congr_fun he a
  have h := map_dvd l hx
  rw [map_pow, he', map_sub, he'] at h
  exact ⟨i x, h⟩

include hp in
/-- A pivot dividing the cube of d divides b on the target. The
corresponding linear combination therefore admits an approximation
on the source, even though the pivot might be a zero divisor. -/
public theorem solve_term (hf : ArcUntilt.Covers d f) (hs : (p : S) = 0)
    {a b : R} (ha : a ∣ d ^ 3) (hb : f a ∣ f b) (hz : Lift d f (f a * z)) :
    Good p d f (f b * z) := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨c, hc⟩ := ha
  have hdiv : f d ^ 3 ∣ f c * f b := by
    rw [← map_pow, hc, map_mul, mul_comm (f a)]
    exact mul_dvd_mul_left _ hb
  apply of_order hf hs (m := 3) (x := c*b*x)
  have h := mul_dvd_mul hdiv hx
  rw [← pow_add, mul_sub, ← mul_assoc (f c * f b) (f a), mul_right_comm (f c) (f b) (f a),
    mul_comm (f c) (f a), ← map_mul f a, ← hc, map_pow, mul_assoc (f d ^ 3)] at h
  rw [map_mul, map_mul]
  exact h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
