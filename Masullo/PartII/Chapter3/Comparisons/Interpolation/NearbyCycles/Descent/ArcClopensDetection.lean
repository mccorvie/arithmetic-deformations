module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcValuation
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ClosedPoint
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tests
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.Extension

/-! Complete II.3.8.4.1, p. 211. Detection of idempotents after completion
and inversion of p, without torsion or reducedness assumptions. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen

open Completed
universe u

variable {p : ℕ} {R S : Type u} [CommRing R] [CommRing S]

local notation:max "C(" A "," a ")" => AdicCompletion (Ideal.span {((a : ℕ) : A)}) A

/-- Completing both rings preserves arc covers at p. -/
public theorem completion (f : R →+* S) (ha : IsArcAt p f) :
    IsArcAt p (adicHom f (map_natCast f p)) := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨W, _, _, _, _, i, ψ, hi, _, he⟩ :=
    ha V hn hu (φ.comp (algebraMap R C(R,p)))
  have hn' : (p : W) ≠ 0 := by rw [← map_natCast i, ← map_zero i]; exact hi.ne hn
  have hu' : ¬ IsUnit (p : W) := by
    rw [← map_natCast i]
    exact fun h => hu (isUnit_of_map_unit i _ h)
  obtain ⟨D, _, _, _, _, j, hc, hj, _⟩ :=
    TauCeti.exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hn') hu'
  have hj' := injective_at_parameter j _ hu' hj
  rw [map_natCast] at hc
  obtain ⟨g, hg, _⟩ := completion_tests p D (j.comp ψ)
  have h : g.comp (adicHom f (map_natCast f p)) = (j.comp i).comp φ := by
    apply (completion_tests p).ext
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, adicHom_of]
    exact (RingHom.congr_fun hg (f x)).trans (congrArg j (RingHom.congr_fun he x))
  obtain ⟨U, c, d, v, r, k, hk, hkl⟩ := j.exists_krullDimLE_one_injective_isLocalHom_comp hj'
  refine ⟨U, c, d, v, r, (k.comp j).comp i, k.comp g, hk.comp hi,
    RingHom.isLocalHom_comp _ _, ?_⟩
  rw [RingHom.comp_assoc, h, RingHom.comp_assoc, RingHom.comp_assoc, RingHom.comp_assoc]

-- The parameter belongs to every maximal ideal of every integral extension.
private theorem one_sub_unit [IsAdicComplete (Ideal.span {(p : R)}) R]
    [Algebra R S] [Algebra.IsIntegral R S] (b : S) : IsUnit (1 - (p : S) * b) := by
  by_contra hu
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hu)
  have hm' := Ideal.IsMaximal.under R m
  have hp : (p : R) ∈ m.under R := Ring.jacobson_le_of_isMaximal _
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _))
  have hs : (p : S) ∈ m := by
    rw [← map_natCast (algebraMap R S)]
    exact hp
  apply hm.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa only [sub_add_cancel] using
    m.add_mem (hle (Ideal.mem_span_singleton_self _)) (m.mul_mem_right b hs)

private theorem zero [IsAdicComplete (Ideal.span {(p : R)}) R] [Algebra R S]
    {z b : S} (hz : IsIdempotentElem z) (hb : IsIntegral R b) (he : (p : S) * b = z) :
    z = 0 := by
  let B := integralClosure R S
  let c : B := ⟨b, hb⟩
  have hu := (one_sub_unit (R := R) (p := p) c).map (algebraMap B S)
  rw [map_sub, map_one, map_mul, map_natCast, show algebraMap B S c = b from rfl, he] at hu
  apply hu.mul_right_inj.mp
  rw [sub_mul, one_mul, hz.eq, sub_self, mul_zero]

section
local notation "W" => Localization.Away (p : R)
local notation "j" => algebraMap R (W)

private theorem generic_zero [IsAdicComplete (Ideal.span {(p : R)}) R]
    (f : R →+* S) (ha : IsArcAt p f) {D : Type u} [CommRing D] [Algebra S D]
    [IsLocalization.Away (p : S) D]
    (g : (W) →+* D) (hg : ∀ x, g (j x) = algebraMap S D (f x))
    (z : W) (hz : IsIdempotentElem z) (hgz : g z = 0) : z = 0 := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (p : R) z
  have he : algebraMap S D (f x) = 0 := by rw [← hg, ← hx, map_mul, hgz, zero_mul]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (p : S)
    (he.trans (map_zero (algebraMap S D)).symm)
  refine zero (p := p) hz (ArcValuation.integral p x ?_ (n+1)) ?_
  · intro V _ _ _ _ hn hu φ
    obtain ⟨U, _, _, _, _, i, ψ, hi, _, hw⟩ := ha V hn hu φ
    have hU : (p : U) ≠ 0 := by rw [← map_natCast i, ← map_zero i]; exact hi.ne hn
    have e := congrArg ψ hm
    rw [mul_zero, map_zero, map_mul, map_pow, map_natCast, ← RingHom.comp_apply, hw] at e
    exact hi (((mul_eq_zero.mp e).resolve_left (pow_ne_zero m hU)).trans (map_zero i).symm)
  · rw [← map_natCast (j), ← hx, pow_succ, ← mul_assoc (z * _), mul_assoc z,
      ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one, mul_left_comm,
      IsLocalization.Away.mul_invSelf, mul_one]

end

private theorem localize [IsAdicComplete (Ideal.span {(p : R)}) R]
    {t : R} {s : S} (ht : t = (p : R)) (hs : s = (p : S))
    (f : R →+* S) (ha : IsArcAt p f)
    (g : Localization.Away t →+* Localization.Away s)
    (hg : ∀ x, g (algebraMap R _ x) = algebraMap S _ (f x))
    (z : Localization.Away t) (hz : IsIdempotentElem z) (hgz : g z = 0) : z = 0 := by
  subst t s
  exact generic_zero f ha g hg z hz hgz

/-- The map of generic fibres of an arc cover kills no nonzero idempotent. -/
public theorem puncture_zero (f : R →+* S) (ha : IsArcAt p f)
    (z : puncture (p : R)) (hz : IsIdempotentElem z)
    (hgz : punctureMap f (map_natCast f p) z = 0) : z = 0 := by
  have hc : IsAdicComplete ((Ideal.span {(p : R)}).map (algebraMap R C(R,p))) C(R,p) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  exact localize (map_natCast _ p) (map_natCast _ p) _ (completion f ha)
    _ (punctureMap_apply f (map_natCast f p)) z hz hgz

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
