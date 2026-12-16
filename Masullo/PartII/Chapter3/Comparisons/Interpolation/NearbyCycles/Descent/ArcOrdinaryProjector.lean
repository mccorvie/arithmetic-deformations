module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryCover
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture

/-! Complete II.3.8.4.1. The added boundary summands disappear upon puncturing
the completed product. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
universe u

open Completed
variable (p : ℕ)

private theorem inf_zero {A : Type u} [CommRing A] (x : A) (h : ∀ n : ℕ, (p : A)^n ∣ x) :
    into (p : A) x = 0 := by
  let J := Ideal.span {(p : A)}
  have e : algebraMap A (AdicCompletion J A) x = 0 := by
    change AdicCompletion.of J A x = 0
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_of, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    unfold J
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h n
  unfold into
  rw [RingHom.comp_apply, e, map_zero]

/-- The idempotent projecting onto the covering ring is one in the
punctured completion, since p kills the closed part and is infinitely
divisible by itself on the inverted part. -/
public theorem boundary (S A B : Type u) [CommRing S] [CommRing A] [CommRing B]
    (ha : (p : A) = 0) (hb : IsUnit (p : B)) :
    into (p : S × A × B) (1, 0, 0) = 1 := by
  let z : S × A × B := (1, 0, 0)
  let t : S × A × B := p
  have hi (n : ℕ) : t^n ∣ t * (1-z) := by
    obtain ⟨b, hb'⟩ := (show (p : B)^n ∣ (p : B) from (hb.pow n).dvd)
    refine ⟨(0, 0, b), ?_⟩
    ext
    · change (p : S) * (1 - 1) = (p : S)^n * 0
      rw [sub_self, mul_zero, mul_zero]
    · change (p : A) * (1 - 0) = (p : A)^n * 0
      rw [ha, zero_mul, mul_zero]
    · change (p : B) * (1 - 0) = (p : B)^n * b
      rw [sub_zero, mul_one, ← hb']
  have hz := inf_zero p (t * (1-z)) hi
  rw [map_mul, map_sub, map_one] at hz
  exact (sub_eq_zero.mp ((unit_into t).mul_left_cancel (hz.trans (mul_zero _).symm))).symm

/-- The projector for the boundary pieces used in an ordinary arc cover. -/
public theorem projector (R S : Type u) [CommRing R] [CommRing S] :
    into (p : S × (R ⧸ Ideal.span {(p : R)}) × Localization.Away (p : R)) (1, 0, 0) = 1 := by
  apply boundary
  · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)})) p,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · rw [← map_natCast (algebraMap R (Localization.Away (p : R))) p]
    exact IsLocalization.Away.algebraMap_isUnit _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
