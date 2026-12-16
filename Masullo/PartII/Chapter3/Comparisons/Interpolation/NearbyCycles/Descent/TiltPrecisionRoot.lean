module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPrecision

/-! Complete II.3.8.4.1. After returning to perfect rings, a
single approximation at a sufficiently large scale suffices. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

open TiltPair TiltBound TiltFinite
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

variable [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]

/-- Take the unique root of a padded approximation. -/
public theorem Good.root (h : Good p d f z) :
    ∃ x, f d ^ 3 ∣ f x - f d * z := by
  obtain ⟨k, t, ht, h⟩ := h
  obtain ⟨a, b, he⟩ := h.pad ht.le
  obtain ⟨x, hx⟩ := (iterateFrobeniusEquiv R p k).surjective a
  obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv S p k).surjective b
  rw [iterateFrobeniusEquiv_def] at hx hy
  refine ⟨x, y, (iterateFrobeniusEquiv S p k).injective ?_⟩
  rw [map_sub, map_mul, map_mul, iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def,
    iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def,
    ← map_pow f x, hx, hy, ← pow_mul, he]

private theorem sufficient (h : ∀ z, TensorMatch d f z → Good p d f z) : TwoOrders d f := by
  intro y hy
  obtain ⟨x, hx⟩ := (h y hy).root
  exact ⟨1, x, by rw [pow_one]; exact hx⟩

private theorem necessary [IsAdicComplete (Ideal.span {d}) R]
    [IsHausdorff (Ideal.span {f d}) S] (hf : ArcUntilt.Covers d f) (h : Effective p d f)
    (hz : TensorMatch d f z) : Good p d f z := by
  have hm : Matches p d f z := by
    apply of_infinitesimal
    intro D _ a b he hn
    obtain ⟨k, hk⟩ := hn
    have hl := tensor_powers hz a b he k
    rw [hk, zero_dvd_iff, sub_eq_zero] at hl
    rw [map_mul, map_mul, hl, show a (f d) = b (f d) from RingHom.congr_fun he d]
  obtain ⟨x, hx⟩ := lift_radical hf ((one_iff hf).mpr h)
    (matches_pow hm (p^1)) (Ideal.le_radical (Ideal.mem_span_singleton_self d))
  refine ⟨1, 1, by rw [pow_one]; exact hp.out.one_lt, x, ?_⟩
  rw [pow_one (f d), hx, sub_self]
  exact dvd_zero _

/-- The approximation used for descent on intermediate rings has the
same force as Laurent descent on the original perfect complete rings. -/
public theorem criterion (p : ℕ) [Fact p.Prime] :
    LaurentDescent.{u} p ↔
      ∀ (R S : Type u) [CommRing R] [CommRing S] [CharP R p] [CharP S p]
        [PerfectRing R p] [PerfectRing S p] (d : R) (f : R →+* S),
        IsAdicComplete (Ideal.span {d}) R → IsAdicComplete (Ideal.span {f d}) S →
        ArcUntilt.Covers d f → ∀ z, TensorMatch d f z → Good p d f z := by
  constructor
  · intro h R S _ _ _ _ _ _ d f hr hs hf z hz
    exact necessary hf (h R S d f hr hs hf) hz
  · intro h
    apply (TiltFinite.criterion p).mpr
    intro R S _ _ _ _ _ _ d f hr hs hf
    exact sufficient (h R S d f hr hs hf)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
