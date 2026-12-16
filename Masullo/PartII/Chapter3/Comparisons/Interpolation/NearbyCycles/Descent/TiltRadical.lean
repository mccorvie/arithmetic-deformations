module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltOneOrder

/-! Complete II.3.8.4.1. Exact lifts after multiplication by any element
of the radical of the parameter ideal. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
universe u

open TiltPair
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S}

/-- Powers of a matching numerator still match. -/
public theorem matches_pow {y : S} (h : Matches p d f y) (r : ℕ) :
    Matches p d f (y ^ r) := by
  intro W _ _ _ _ a b hab hc
  obtain ⟨m, hm⟩ := h W a b hab hc
  exact ⟨m*r, by rw [pow_mul, map_pow, map_pow, ← mul_pow, ← mul_pow, hm]⟩

variable [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]
    [IsAdicComplete (Ideal.span {d}) R] [IsHausdorff (Ideal.span {f d}) S]

/-- A single extra order gives an exact lift of every matching
numerator after multiplication by the fourth power of the parameter. -/
public theorem lift_four (hf : ArcUntilt.Covers d f) (h : OneOrder p d f)
    {y : S} (hy : Matches p d f y) : ∃ x, f x = f d ^ 4 * y := by
  obtain ⟨x, hx⟩ := closed (p := p) hf _ (approximate hf h y hy)
  exact ⟨x, hx.trans (by rw [← mul_assoc, ← pow_succ'])⟩

/-- In fact any element of the radical suffices. Apply the uniform
bound to a Frobenius power and take its unique root in the source. -/
public theorem lift_radical (hf : ArcUntilt.Covers d f) (h : OneOrder p d f)
    {y : S} (hy : Matches p d f y) {t : R} (ht : t ∈ (Ideal.span {d}).radical) :
    ∃ x, f x = f t * y := by
  obtain ⟨n, hn⟩ := ht
  let r := n * 4
  have hr : r ≤ p ^ r := (Nat.lt_two_pow_self (n := r)).le.trans
    (Nat.pow_le_pow_left hp.out.two_le _)
  have hd : d ^ 4 ∣ t ^ p ^ r := by
    apply dvd_trans _ (pow_dvd_pow t hr)
    rw [show r = n * 4 from rfl, pow_mul]
    exact pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp hn) 4
  obtain ⟨c, hc⟩ := hd
  obtain ⟨x, hx⟩ := lift_four hf h (matches_pow hy (p ^ r))
  obtain ⟨z, hz⟩ := (iterateFrobeniusEquiv R p r).surjective (c*x)
  rw [iterateFrobeniusEquiv_def] at hz
  refine ⟨z, (iterateFrobeniusEquiv S p r).injective ?_⟩
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← map_pow f z, hz, mul_pow,
    ← map_pow f t, hc, map_mul, map_mul, map_pow, hx, ← mul_assoc, mul_comm (f c)]

/-- Equivalence of the reduced gluing statement with one-order
approximation for every punctured cover in characteristic p. -/
public theorem criterion (p : ℕ) [Fact p.Prime] :
    LaurentDescent.{u} p ↔
      ∀ (R S : Type u) [CommRing R] [CommRing S] [CharP R p] [CharP S p]
        [PerfectRing R p] [PerfectRing S p] (d : R) (f : R →+* S),
        IsAdicComplete (Ideal.span {d}) R → IsAdicComplete (Ideal.span {f d}) S →
        ArcUntilt.Covers d f → OneOrder p d f := by
  constructor
  · intro h R S _ _ _ _ _ _ d f hr hs hf
    exact (one_iff hf).mpr (h R S d f hr hs hf)
  · intro h R S _ _ _ _ _ _ d f hr hs hf
    exact (one_iff hf).mp (h R S d f hr hs hf)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
