module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPivotTerm

/-! Complete II.3.8.4.1. Finite systems of linear relations
witnessing the descent of a numerator. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

variable {I J : Type*} [Fintype I] {s : Finset J} {M : I → J → R}
    {b : I → R} {x : I → S} {w : J → S}

/-- The coefficients b are obtained from a matrix M and a solution w
over S. Pairing each column of M against x gives a lift modulo d³.
The desired pairing of b against x is z. -/
public structure System {R S : Type u} {I J : Type*} [CommRing R] [CommRing S] [Fintype I]
    (d : R) (f : R →+* S) (z : S) (s : Finset J)
    (M : I → J → R) (b : I → R) (x : I → S) (w : J → S) : Prop where
  value : z = ∑ i, f (b i) * x i
  rows : ∀ i, f (b i) = ∑ j ∈ s, f (M i j) * w j
  cols : ∀ j ∈ s, Lift d f (∑ i, f (M i j) * x i)

/-- The same system survives any compatible changes of both rings. -/
public theorem System.map {A T : Type u} [CommRing A] [CommRing T]
    (H : System d f z s M b x w)
    {i : R →+* A} {g : A →+* T} {l : S →+* T} (he : l.comp f = g.comp i) :
    System (i d) g (l z) s (fun u v ↦ i (M u v)) (i ∘ b) (l ∘ x) (l ∘ w) := by
  have he' (a : R) : l (f a) = g (i a) := RingHom.congr_fun he a
  constructor
  · rw [H.value, map_sum]
    simp only [map_mul, he', Function.comp_apply]
  · intro u
    simpa only [map_sum, map_mul, he', Function.comp_apply] using congrArg l (H.rows u)
  · intro v hv
    simpa only [map_sum, map_mul, he', Function.comp_apply] using (H.cols v hv).map he

/-- A divisor of the matrix entries divides all the row values on S. -/
public theorem System.row_dvd (H : System d f z s M b x w) {a : R} (u : I)
    (ha : ∀ j ∈ s, a ∣ M u j) : f a ∣ f (b u) := by
  rw [H.rows u]
  exact Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left (map_dvd f (ha j hj)) _

/-- The branch where every entry is small needs no elimination. -/
public theorem System.small (p : ℕ) [Fact p.Prime] (H : System d f z s M b x w)
    (h : ∀ i, ∀ j ∈ s, d ^ 3 ∣ M i j) : Good p d f z := by
  apply direct (x := 0)
  rw [map_zero, zero_sub, dvd_neg, H.value, ← map_pow]
  exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (H.row_dvd i (h i)) _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
