module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltNormalize

/-! Complete II.3.8.4.1. A single order of precision implies all orders by
Frobenius, even if the denominators depend on the chosen roots. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
universe u

open TiltPair
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S}

/-- For each matching element there is a denominator and an approximation
to one order beyond that denominator. -/
@[expose] public def OneOrder (p : ℕ) [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    (d : R) (f : R →+* S) : Prop :=
  ∀ y, Matches p d f y → ∃ (m : ℕ) (x : R), f d ^ (m+1) ∣ f x - f d ^ m * y

/-- If a Frobenius power matches after inverting the parameter, so does
its root, since the perfect test algebras are reduced. -/
public theorem root_matches {y : S} {r : ℕ} (h : Matches p d f (y ^ p ^ r)) :
    Matches p d f y := by
  intro W _ _ _ _ a b hab hc
  obtain ⟨m, hm⟩ := h W a b hab hc
  refine ⟨m, (iterateFrobeniusEquiv W p r).injective ?_⟩
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, mul_pow, mul_pow,
    ← map_pow a y, ← map_pow b y]
  obtain ⟨c, he⟩ := dvd_pow_self (a (f d) ^ m) (pow_ne_zero r hp.out.ne_zero)
  rw [he, mul_comm _ c, mul_assoc, mul_assoc, hm]

variable [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]

private theorem raise {z : S} {m : ℕ} {x : R}
    (h : f d ^ (m+1) ∣ f x - f d ^ m * z) (n : ℕ) :
    f d ^ (m * p^n + 1 + n) ∣ f (x ^ p^n) - f d ^ (m * p^n) * z ^ p^n := by
  have hn : n < p ^ n := (Nat.lt_two_pow_self (n := n)).trans_le
    (Nat.pow_le_pow_left hp.out.two_le _)
  have hk : m * p^n + 1 + n ≤ (m+1) * p^n := by
    rw [add_mul, one_mul]
    omega
  have he := map_dvd (iterateFrobenius S p n) h
  rw [map_sub, iterateFrobenius_def, iterateFrobenius_def, iterateFrobenius_def,
    mul_pow, ← pow_mul, ← pow_mul, ← map_pow f x] at he
  exact (pow_dvd_pow _ hk).trans he

/-- One order suffices to approximate the numerator multiplied by the
fixed third power of the parameter to arbitrary precision. -/
public theorem approximate (hf : ArcUntilt.Covers d f) (h : OneOrder p d f) (y : S)
    (hy : Matches p d f y) (n : ℕ) : ∃ w, f d ^ n ∣ f w - f d ^ 3 * y := by
  obtain ⟨z, hz⟩ := (iterateFrobeniusEquiv S p n).surjective y
  rw [iterateFrobeniusEquiv_def] at hz
  subst y
  obtain ⟨m, x, hx⟩ := h z (root_matches hy)
  exact normalize (p := p) hf (raise hx n)

/-- One-order approximation is equivalent to effectiveness over a
complete source and separated target. -/
public theorem one_iff [IsAdicComplete (Ideal.span {d}) R]
    [IsHausdorff (Ideal.span {f d}) S] (hf : ArcUntilt.Covers d f) :
    OneOrder p d f ↔ Effective p d f := by
  constructor
  · intro h
    exact (effective_iff hf).mpr fun y hy ↦ ⟨3, approximate hf h y hy⟩
  · intro h y hy
    obtain ⟨m, x, hx⟩ := h y hy
    exact ⟨m, x, by rw [hx, mul_comm y, sub_self]; exact dvd_zero _⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
