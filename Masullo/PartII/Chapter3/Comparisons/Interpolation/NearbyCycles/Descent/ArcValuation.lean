module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime

/-! Complete II.3.8.4.1, p. 211. An integrality criterion for the
generic fibre using valuation rings of rank at most one. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcValuation

universe u

section
open Polynomial

-- In a separated valuation ring every nonzero prime contains the parameter.
-- Thus the radical of the parameter cuts out a localization of rank at most one.
private theorem rank_one {W : Type u} [CommRing W] [IsDomain W] [ValuationRing W]
    (a : W) [IsHausdorff (Ideal.span {a}) W]
    (r : Ideal W) [r.IsPrime] (hr : r = (Ideal.span {a}).radical) :
    Ring.KrullDimLE 1 (Localization.AtPrime r) := by
  let V := Localization.AtPrime r
  refine Ring.KrullDimLE.mk₁' fun I hn hi => ?_
  let J := I.comap (algebraMap W V)
  have hj : J.IsPrime := Ideal.comap_isPrime _ I
  have hle : J ≤ r := Set.disjoint_compl_left_iff_subset.mp
    ((IsLocalization.isPrime_iff_isPrime_disjoint r.primeCompl V I).mp hi).2
  have hj0 : J ≠ ⊥ := fun h => hn <| by
    dsimp only [J] at h
    rw [← IsLocalization.map_under r.primeCompl V I, Ideal.under, h, Ideal.map_bot]
  obtain ⟨b, hb, hb0⟩ := J.ne_bot_iff.mp hj0
  obtain ⟨n, hd⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := a) hb0
  have he : J = r := le_antisymm hle <| by
    rw [hr, hj.radical_le_iff, Ideal.span_singleton_le_iff_mem]
    exact hj.mem_of_pow_mem n (J.mem_of_dvd hd hb)
  dsimp only [J] at he
  rw [← IsLocalization.map_under r.primeCompl V I, Ideal.under, he,
    Localization.AtPrime.map_eq_maximalIdeal]
  exact IsLocalRing.maximalIdeal.isMaximal V

private theorem test {B : Type u} [CommRing B] (a : B) (ha : IsRegular a)
    (hu : ¬ IsUnit a) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (_ : Ring.KrullDimLE 1 V) (f : B →+* V), f a ≠ 0 ∧ ¬ IsUnit (f a) := by
  have hq : Ideal.span {a} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hu
  obtain ⟨W, _, _, _, _, y, hc, hne, hnu⟩ :=
    TauCeti.exists_isAdicComplete_valuationRing_of_isRegular hq ha
      (Ideal.mem_span_singleton_self a)
  have hy := hnu _ (Ideal.mem_span_singleton_self a)
  let r := (Ideal.span {y a}).radical
  have hr : r.IsPrime := Ideal.IsRadical.isPrime_of_ne_top (Ideal.radical_isRadical _) <| by
    rw [Ne, Ideal.radical_eq_top, Ideal.span_singleton_eq_top]
    exact hy
  let V := Localization.AtPrime r
  refine ⟨V, inferInstance, inferInstance, inferInstance, rank_one (y a) r rfl,
    (algebraMap W V).comp y, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (IsLocalization.injective V r.primeCompl_le_nonZeroDivisors)).mpr hne
  · exact fun h => (IsLocalization.AtPrime.isUnit_to_map_iff V r (y a)).mp h
      (Ideal.le_radical (Ideal.mem_span_singleton_self _))

-- Clearing the denominator only multiplies the monic equation by a power of X.
private theorem of_away {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (t : S) [IsLocalization.Away t T] (h : IsIntegral R (algebraMap S T t)) :
    IsIntegral R t := by
  obtain ⟨f, hm, hf⟩ := h
  rw [← aeval_def, aeval_algebraMap_apply] at hf
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) T _).mp hf
  refine ⟨X ^ n * f, (monic_X_pow n).mul hm, ?_⟩
  rw [← aeval_def, map_mul, map_pow, aeval_X]
  exact hn

private theorem of_inverse (p : ℕ) {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      [Ring.KrullDimLE 1 V], (p : V) ≠ 0 → ¬ IsUnit (p : V) → ∀ φ : R →+* V, φ x = 0)
    (n : ℕ) (t s : T) (hs : s * t = 1) (ht : t * (p : T) ^ n = algebraMap R T x)
    (hp : IsUnit (p : T)) : IsIntegral R t := by
  let B := Algebra.adjoin R ({s} : Set T)
  let i := algebraMap B T
  have hi : Function.Injective i := Subtype.val_injective
  have hreg : IsRegular (p : B) := by
    apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro b c he
    apply hi
    apply hp.isRegular.left
    simpa only [map_mul, map_natCast] using congrArg i he
  have hx : i (algebraMap R B x) = algebraMap R T x :=
    (IsScalarTower.algebraMap_apply R B T x).symm
  have hu : IsUnit (p : B) := by
    by_contra hnu
    obtain ⟨V, _, _, _, _, f, hne, hnon⟩ := test _ hreg hnu
    rw [map_natCast] at hne hnon
    let b : B := ⟨s, Algebra.subset_adjoin (Set.mem_singleton s)⟩
    have he : b * algebraMap R B x = (p : B) ^ n := by
      apply hi
      rw [map_mul, hx, ← ht, ← mul_assoc, show i b = s from rfl, hs, one_mul,
        map_pow, map_natCast]
    have hz : f (algebraMap R B x) = 0 :=
      h V hne hnon (f.comp (algebraMap R B))
    apply pow_ne_zero n hne
    simpa only [map_mul, hz, mul_zero, map_pow, map_natCast] using (congrArg f he).symm
  obtain ⟨c, hc⟩ := (hu.pow n).exists_right_inv
  have he : i (algebraMap R B x * c) = t := by
    have hc' := congrArg i hc
    rw [map_mul, map_pow, map_natCast, map_one] at hc'
    rw [map_mul, hx, ← ht, mul_assoc, hc', mul_one]
  apply isIntegral_of_isIntegral_adjoin_of_mul_eq_one t s hs
  rw [← he]
  exact isIntegral_algebraMap

end

/-- If an element vanishes in all rank-at-most-one valuation rings where
the integer p is a nonzero nonunit, dividing it by any power of p gives
an element integral over the original ring. -/
public theorem integral (p : ℕ) {R : Type u} [CommRing R] (x : R)
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      [Ring.KrullDimLE 1 V], (p : V) ≠ 0 → ¬ IsUnit (p : V) → ∀ φ : R →+* V, φ x = 0)
    (n : ℕ) : IsIntegral R (algebraMap R (Localization.Away (p : R)) x *
      (IsLocalization.Away.invSelf (p : R) : Localization.Away (p : R)) ^ n) := by
  let S := Localization.Away (p : R)
  let t := algebraMap R S x * (IsLocalization.Away.invSelf (p : R) : S) ^ n
  let T := Localization.Away t
  have ht : t * (p : S) ^ n = algebraMap R S x := by
    have hi := IsLocalization.Away.mul_invSelf (S := S) (p : R)
    rw [map_natCast] at hi
    dsimp only [t]
    rw [mul_assoc, ← mul_pow, mul_comm _ (p : S), hi, one_pow, mul_one]
  refine of_away (R := R) (T := T) t ?_
  refine of_inverse p x h n _ (IsLocalization.Away.invSelf t) ?_ ?_ ?_
  · rw [mul_comm, IsLocalization.Away.mul_invSelf]
  · rw [IsScalarTower.algebraMap_apply R S T]
    simpa only [map_mul, map_pow, map_natCast] using congrArg (algebraMap S T) ht
  · have hp := (IsLocalization.Away.algebraMap_isUnit (S := S) (p : R)).map (algebraMap S T)
    rwa [map_natCast, map_natCast] at hp

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcValuation
