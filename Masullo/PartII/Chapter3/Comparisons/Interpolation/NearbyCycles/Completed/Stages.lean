module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Perfection.Comparison
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Adic

/-! Complete II.3.8.4.1. The filtered union of Frobenius stages retains
the contraction property before completion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open CategoryTheory TauCeti PrimeComparison.ArtinSchreier
open Perfection

universe u

variable (p : Nat.Primes) (A : CommRingCat.{u}) (t : (modPrime p).obj A)

private theorem written (n : ℕ) : ∃ s, t ∣ s ∧ ((stage p n).app A).hom s = ((stage p 0).app A).hom t := by
  induction n with
  | zero => exact ⟨t, dvd_refl _, rfl⟩
  | succ n ih =>
    obtain ⟨s, hs, he⟩ := ih
    exact ⟨s ^ p.val, hs.trans (dvd_pow_self _ p.property.ne_zero), (stage_step p A n s).trans he⟩

/-- The direct limit can be incomplete and non-separated. Contraction is
checked at a finite Frobenius stage, with the parameter at that stage. -/
public theorem contracts_limit (hd : IsDerivedComplete (Ideal.span {t}) ((modPrime p).obj A)) :
    Contracts p.val (((stage p 0).app A).hom t) := by
  have hs (s) (h : t ∣ s) : Contracts p.val s :=
    contracts_of_complete p.property (prime_zero p A)
      (hd.of_le (Ideal.span_singleton_le_span_singleton.mpr h))
  constructor
  · intro x
    obtain ⟨i, a, rfl⟩ := stage_surjective p A x
    obtain ⟨s, h, he⟩ := written p A t i
    obtain ⟨b, hb⟩ := (hs s h).1 a
    refine ⟨((stage p i).app A).hom b, ?_⟩
    rw [← he, ← map_mul, hb, map_sub, map_pow, map_mul]
  · intro x
    obtain ⟨i, a, rfl⟩ := stage_surjective p A x
    obtain ⟨s, h, he⟩ := written p A t i
    simpa only [map_sub, map_pow, map_one, map_mul, he] using ((hs s h).2 a).map (((stage p i).app A).hom)

section
variable {C D E : Type*} [CommRing C] [CommRing D] [CommRing E]
  {f : C →+* D} {g : D →+* E}

local notation:max "u" x:arg => (x - x ^ p.val)

/-- Exactness of the comparison row is stable under composition. -/
public theorem row_comp (he : (p.val : E) = 0)
    (h : Row (fun x => u x) (fun y => u y) f)
    (k : Row (fun y => u y) (fun z => u z) g) :
    Row (fun x => u x) (fun z => u z) (g.comp f) := by
  constructor
  · intro z
    obtain ⟨y, a, ha⟩ := k.last z
    obtain ⟨x, b, hb⟩ := h.last y
    refine ⟨x, g b + a, ?_⟩
    have hv : (g b + a) ^ p.val = (g b)^p.val + a^p.val := by
      have hh := power_sub p.property he (g b + a) a
      rw [add_sub_cancel_right] at hh
      exact (eq_sub_iff_add_eq.mp hh).symm
    rw [ha, hb, RingHom.comp_apply, map_add, map_sub, map_pow, hv, add_assoc,
      add_sub_add_comm]
  · intro x z hz
    obtain ⟨y, hy, hy'⟩ := k.middle (f x) z hz
    obtain ⟨w, hw, hw'⟩ := h.middle x y hy
    exact ⟨w, hw, by rw [hy', hw', RingHom.comp_apply]⟩
  · intro x hx hz
    exact h.first x hx (k.first (f x) (by rw [← map_pow, ← map_sub, hx, map_zero]) hz)

end
end Masullo.ADIV.Interpolation.NearbyCycles.Completed
