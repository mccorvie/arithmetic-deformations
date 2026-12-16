module

public import TauCeti.RingTheory.IntegralClosure.PRootClosure
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Complete II.3.8.4.1. All powers of a single integral element have a common
denominator. For a p-root closed image, p itself clears the element. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u

open TauCeti
variable {R W : Type*} [CommRing R] [CommRing W] [Algebra R W]
    {p : ℕ} [hp : Fact p.Prime] [IsLocalization.Away (p : R) W]

local notation "j" => algebraMap R W
local notation "A" => (⊥ : Subalgebra R W)

include hp in
private theorem denominator {x : W} (h : IsIntegral R x) :
    ∃ k : ℕ, ∀ n : ℕ, j (p : R) ^ k * x ^ n ∈ A := by
  obtain ⟨s, hs⟩ := h.fg_adjoin_singleton
  obtain ⟨⟨b, k, rfl⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers (p : R)) s
  let L : W →ₗ[R] W := ((p : R) ^ k) • LinearMap.id
  have hle : (Algebra.adjoin R {x}).toSubmodule ≤ (A).toSubmodule.comap L := by
    rw [← hs, Submodule.span_le]
    intro z hz
    exact Algebra.mem_bot.mpr (hb z hz)
  refine ⟨k, fun n ↦ ?_⟩
  have hm : x ^ n ∈ Algebra.adjoin R {x} :=
    pow_mem (Algebra.subset_adjoin (Set.mem_singleton x)) _
  rw [← map_pow, ← Algebra.smul_def]
  exact hle hm

/-- The integral closure is contained in the original image after multiplying
by p, including for non-injective localization maps. -/
public theorem clear (hc : (A).IsPRootClosed p) {x : W} (h : IsIntegral R x) :
    j (p : R) * x ∈ A := by
  obtain ⟨k, hk⟩ := denominator (p := p) h
  apply hc.mem_of_pow_pow_mem (n := k)
  have he : k ≤ p ^ k := (Nat.lt_two_pow_self (n := k)).le.trans
    (Nat.pow_le_pow_left hp.out.two_le _)
  have hm := (A).mul_mem ((A).pow_mem ((A).algebraMap_mem (p : R)) (p ^ k - k)) (hk (p ^ k))
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel he, ← mul_pow] at hm
  exact hm


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
