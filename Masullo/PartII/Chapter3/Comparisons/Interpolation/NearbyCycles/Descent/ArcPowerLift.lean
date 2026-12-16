module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcClopensDetection
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcNewton

/-! Complete II.3.8.4.1, p. 211. Recovery of generic idempotents from
finite precision before completing the rings of an arc cover. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch

open Completed
universe u

variable {p : ℕ} {R S : Type u} [CommRing R] [CommRing S]

local notation:max "C(" A "," a ")" => AdicCompletion (Ideal.span {((a : ℕ) : A)}) A
local notation:max "L(" A "," a ")" => Localization.Away (algebraMap A C(A,a) (a : A))

private theorem complete (R : Type u) [CommRing R] (p : ℕ) :
    IsAdicComplete (Ideal.span {(p : C(R,p))}) C(R,p) := by
  have hc : IsAdicComplete ((Ideal.span {(p : R)}).map (algebraMap R C(R,p))) C(R,p) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hc

private theorem localize [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsAdicComplete (Ideal.span {(p : S)}) S]
    {t : R} {s : S} (ht : t = (p : R)) (hs : s = (p : S))
    (f : R →+* S) (ha : IsArcAt p f)
    (g : Localization.Away t →+* Localization.Away s)
    (hg : ∀ x, g (algebraMap R _ x) = algebraMap S _ (f x))
    (l : ℕ) (y : S) (hy : y * y = (p : S)^l * y) (n : ℕ) (x : R)
    (hx : (p : S)^(n+l+3) ∣ (p : S)^l * f x - (p : S)^n * y) :
    ∃ z : Localization.Away t, IsIdempotentElem z ∧
      (p : Localization.Away s)^l * g z = algebraMap S _ y := by
  subst t s
  exact ArcClopen.lift_approx f ha g hg l y hy n x hx

/-- An approximation before completion suffices to lift the idempotent
to the punctured completion of the source. -/
public theorem lift_approx (f : R →+* S) (ha : IsArcAt p f)
    (l : ℕ) (y : S) (hy : y * y = (p : S)^l * y) (n : ℕ) (x : R)
    (hx : (p : S)^(n+l+3) ∣ (p : S)^l * f x - (p : S)^n * y) :
    ∃ z : puncture (p : R), IsIdempotentElem z ∧
      (p : L(S,p))^l * punctureMap f (map_natCast f p) z =
        into (p : S) y := by
  have := complete R p
  have := complete S p
  refine localize (map_natCast _ p) (map_natCast _ p) _ (ArcClopen.completion f ha)
    _ (punctureMap_apply f (map_natCast f p)) l (algebraMap S C(S,p) y) ?_
    n (algebraMap R C(R,p) x) ?_
  · rw [← map_mul, hy, map_mul, map_pow, map_natCast]
  · rw [adicHom_of]
    simpa only [map_sub, map_mul, map_pow, map_natCast] using
      map_dvd (algebraMap S C(S,p)) hx

/-- An approximation to the scaled numerator modulo the square of the scale
recovers the idempotent once the scale absorbs the denominator and three more powers. -/
public theorem lift_close (f : R →+* S) (ha : IsArcAt p f)
    (l : ℕ) (y : S) (hy : y * y = (p : S)^l * y)
    (N : ℕ) (hl : l+3 ≤ 3*N) (x : R) (hx : (p : S)^(6*N) ∣ f x - (p : S)^(3*N) * y) :
    ∃ z : puncture (p : R), IsIdempotentElem z ∧
      (p : L(S,p))^l * punctureMap f (map_natCast f p) z =
        into (p : S) y := by
  apply lift_approx f ha l y hy (3*N+l) x
  rw [Nat.add_comm (3*N) l, pow_add _ l (3*N), mul_assoc, ← mul_sub]
  exact (pow_dvd_pow (p : S) (show l + 3*N + l + 3 ≤ l + 6*N by omega)).trans
    (by rw [pow_add]; exact mul_dvd_mul_left _ hx)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
