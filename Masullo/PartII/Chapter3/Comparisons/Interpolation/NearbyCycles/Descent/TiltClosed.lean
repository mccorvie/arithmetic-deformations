module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltBound
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltDescent

/-! Complete II.3.8.4.1. Completeness converts arbitrary approximations
to genuine lifts after multiplying by the parameter once. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
universe u

open TiltPair
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    [CharP R p] [PerfectRing R p] {d : R} {f : R →+* S}

include hp in
private theorem limit [IsAdicComplete (Ideal.span {d}) R]
    (hf : ArcUntilt.Covers d f) (y : S) (a : ℕ → R)
    (ha : ∀ n : ℕ, f d ^ (n+2) ∣ f (a n) - y) :
    ∃ x : R, ∀ n : ℕ, d ^ n ∣ d * a n - x := by
  have h (m n : ℕ) (hmn : m ≤ n) : d ^ m ∣ d * a m - d * a n := by
    have h' : f d ^ (m+2) ∣ f (a m - a n) := by
      rw [map_sub, ← sub_sub_sub_cancel_right (f (a m)) (f (a n)) y]
      exact dvd_sub (ha m) ((pow_dvd_pow _ (Nat.add_le_add_right hmn 2)).trans (ha n))
    rw [← mul_sub]
    exact (pow_dvd_pow _ m.le_succ).trans (bound (p := p) hf h')
  have hc : ∀ {m n : ℕ}, m ≤ n → d * a m ≡ d * a n
      [SMOD ((Ideal.span {d}) ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact h m n hmn
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := Ideal.span {d}) (fun n ↦ d * a n) hc
  refine ⟨x, fun n ↦ ?_⟩
  have he := hx n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at he
  exact he

include hp in
/-- An element in the adic closure of the image has a lift after
multiplication by the parameter. No compatibility between the
approximating elements is assumed. -/
public theorem closed [IsAdicComplete (Ideal.span {d}) R] [IsHausdorff (Ideal.span {f d}) S]
    (hf : ArcUntilt.Covers d f) (y : S) (h : ∀ n : ℕ, ∃ x, f d ^ n ∣ f x - y) :
    ∃ x, f x = f d * y := by
  choose a ha using fun n : ℕ ↦ h (n + 2)
  obtain ⟨x, hx⟩ := limit (p := p) hf y a ha
  refine ⟨x, (sub_eq_zero.mp ?_).symm⟩
  apply IsHausdorff.haus' (I := Ideal.span {f d})
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hx' := map_dvd f (hx n)
  rw [map_pow, map_sub, map_mul] at hx'
  have hy : f d ^ n ∣ f d * (f (a n) - y) :=
    dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.le_add_right n 2)).trans (ha n)) _
  rw [mul_sub] at hy
  simpa only [sub_sub_sub_cancel_left] using dvd_sub hx' hy

/-- A uniform power clearing the numerator up to arbitrary adic
precision suffices for descent after inversion. -/
@[expose] public def Approximates (p : ℕ) [Fact p.Prime] {R S : Type u}
    [CommRing R] [CommRing S] (d : R) (f : R →+* S) : Prop :=
  ∀ y, Matches p d f y → ∃ m : ℕ, ∀ n : ℕ, ∃ x, f d ^ n ∣ f x - f d ^ m * y

/-- Effective descent in terms of approximations. -/
public theorem effective_iff [IsAdicComplete (Ideal.span {d}) R]
    [IsHausdorff (Ideal.span {f d}) S] (hf : ArcUntilt.Covers d f) :
    Effective p d f ↔ Approximates p d f := by
  constructor
  · intro h y hy
    obtain ⟨m, x, hx⟩ := h y hy
    exact ⟨m, fun n ↦ ⟨x, by rw [hx, mul_comm y, sub_self]; exact dvd_zero _⟩⟩
  · intro h y hy
    obtain ⟨m, hm⟩ := h y hy
    obtain ⟨x, hx⟩ := closed (p := p) hf _ hm
    exact ⟨m+1, x, by rw [hx, ← mul_assoc, ← pow_succ', mul_comm]⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
