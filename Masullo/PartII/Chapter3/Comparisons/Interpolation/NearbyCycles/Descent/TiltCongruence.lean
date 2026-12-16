module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltInfinitesimal

/-! Complete II.3.8.4.1. An exact finite-precision test for matching
in the perfect characteristic-p case. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
universe u

open TiltPair
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {y : S}

/-- The two images of d*y agree modulo any ideal cutting out a
nilpotent thickening on which the two base maps agree. -/
public theorem congr (h : Infinitesimal d f y) {D : Type u} [CommRing D] (a b : S →+* D)
    (I : Ideal D) (hd : a (f d) ∈ I.radical) (he : ∀ x, a (f x) - b (f x) ∈ I) :
    a (f d * y) - b (f d * y) ∈ I := by
  let q := Ideal.Quotient.mk I
  have heq : (q.comp a).comp f = (q.comp b).comp f :=
    RingHom.ext fun x ↦ Ideal.Quotient.eq.mpr (he x)
  obtain ⟨n, hn⟩ := hd
  have hnil : IsNilpotent ((q.comp a) (f d)) := by
    refine ⟨n, ?_⟩
    rw [RingHom.comp_apply, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  exact Ideal.Quotient.eq.mp (h _ _ _ heq hnil)

/-- In particular the difference lies in every power of the image ideal
in an arbitrary algebra with two maps under the source. -/
public theorem powers (h : Infinitesimal d f y) {D : Type u} [CommRing D] (a b : S →+* D)
    (he : a.comp f = b.comp f) (n : ℕ) :
    a (f d) ^ n ∣ a (f d * y) - b (f d * y) := by
  apply Ideal.mem_span_singleton.mp
  exact congr h a b _ ⟨n, Ideal.mem_span_singleton_self _⟩ fun x ↦ by
    rw [show a (f x) = b (f x) from RingHom.congr_fun he x, sub_self]
    exact Ideal.zero_mem _

/-- Separation recovers matching on complete algebras from the
infinitesimal tests, uniformly with exponent one. -/
public theorem of_infinitesimal (h : Infinitesimal d f y) : Matches p d f y := by
  intro W _ _ _ _ a b hab hc
  have he : a (f d * y) = b (f d * y) := by
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := Ideal.span {a (f d)})
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact powers h a b hab n
  refine ⟨1, ?_⟩
  rw [pow_one, ← map_mul, he, map_mul, show a (f d) = b (f d) from RingHom.congr_fun hab d]

/-- The matching condition has an equivalent formulation quantifying
only over nilpotent thickenings, without completeness restrictions. -/
public theorem matches_iff [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p] :
    Matches p d f y ↔ Infinitesimal d f y := ⟨infinitesimal, of_infinitesimal⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
