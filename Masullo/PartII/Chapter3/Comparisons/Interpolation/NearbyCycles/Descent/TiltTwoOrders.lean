module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTensor

/-! Complete II.3.8.4.1. Reducing the remaining gluing assertion
to a finite approximation on an uncompleted tensor square. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
universe u

open TiltPair
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {y : S}

open TiltBound

/-- For a tensor-compatible element approximate to two orders beyond
some denominator. Neither the exponent nor the approximating element
has to be chosen functorially. -/
@[expose] public def TwoOrders {R S : Type u} [CommRing R] [CommRing S]
    (d : R) (f : R →+* S) : Prop :=
  ∀ z, TensorMatch d f z → ∃ (m : ℕ) (x : R), f d ^ (m+2) ∣ f x - f d ^ m * z

variable [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]

/-- Passing from the tensor congruences back to the Laurent numerator
costs one power of the parameter. -/
public theorem one (h : TwoOrders d f) : OneOrder p d f := by
  intro y hy
  obtain ⟨m, x, hx⟩ := h _ (match_tensor.mp hy)
  rw [← mul_assoc, ← pow_succ] at hx
  exact ⟨m+1, x, hx⟩

/-- When a matching element descends after localization, every tensor-
compatible element has an exact lift after clearing a denominator. -/
public theorem two (h : Effective p d f) : TwoOrders d f := by
  intro z hz
  have hm : Matches p d f z := by
    apply of_infinitesimal
    intro D _ a b he hn
    obtain ⟨k, hk⟩ := hn
    have hl := tensor_powers hz a b he k
    rw [hk, zero_dvd_iff, sub_eq_zero] at hl
    rw [map_mul, map_mul, hl, show a (f d) = b (f d) from RingHom.congr_fun he d]
  obtain ⟨m, x, hx⟩ := h z hm
  exact ⟨m, x, by rw [hx, mul_comm z, sub_self]; exact dvd_zero _⟩

/-- Laurent descent is equivalent to approximation to two orders beyond
the denominator for tensor-compatible elements of each cover. -/
public theorem criterion (p : ℕ) [Fact p.Prime] :
    LaurentDescent.{u} p ↔
      ∀ (R S : Type u) [CommRing R] [CommRing S] [CharP R p] [CharP S p]
        [PerfectRing R p] [PerfectRing S p] (d : R) (f : R →+* S),
        IsAdicComplete (Ideal.span {d}) R → IsAdicComplete (Ideal.span {f d}) S →
        ArcUntilt.Covers d f → TwoOrders d f := by
  constructor
  · intro h R S _ _ _ _ _ _ d f hr hs hf
    exact two (h R S d f hr hs hf)
  · intro h
    apply (TiltBound.criterion p).mpr
    intro R S _ _ _ _ _ _ d f hr hs hf
    exact one (h R S d f hr hs hf)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
