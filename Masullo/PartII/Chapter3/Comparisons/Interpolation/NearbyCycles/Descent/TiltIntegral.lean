module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcTiltCover
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Integral

/-! Complete II.3.8.4.1. The valuation bound on the inverse chart
of a fraction. Strict divisibility forces integrality after inverting the parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
universe u

open TauCeti
variable {R S : Type u} [CommRing R] [CommRing S] {d : R} {f : R →+* S}

private theorem valuation {B : Type u} [CommRing B] (b : B) (hr : IsRegular b)
    (hu : ¬ IsUnit b) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (_ : Ring.KrullDimLE 1 V) (j : B →+* V), j b ≠ 0 ∧ ¬ IsUnit (j b) := by
  obtain ⟨W, _, _, _, _, y, hc, hn, hnu⟩ :=
    exists_isAdicComplete_valuationRing_of_isRegular (mt Ideal.span_singleton_eq_top.mp hu)
      hr (Ideal.mem_span_singleton_self b)
  obtain ⟨V, c, i, v, r, j, _, he, h⟩ :=
    ArcUntilt.coarsen (y b) hn (hnu b (Ideal.mem_span_singleton_self b))
  exact ⟨V, c, i, v, r, j.comp y, he, h⟩

private theorem unit (hf : ArcUntilt.Covers d f) {n : ℕ} {x : R}
    (hx : f d ^ (n+1) ∣ f x) {B : Type u} [CommRing B] (g : R →+* B)
    (hr : IsRegular (g d)) (hs : g x ∣ g d ^ n) : IsUnit (g d) := by
  by_contra hu
  obtain ⟨V, _, _, _, _, j, hn, hnu⟩ := valuation (g d) hr hu
  obtain ⟨W, _, _, _, _, k, a, hk, hl, he⟩ := hf V (j.comp g) hn hnu
  have he' (y : R) : a (f y) = k (j (g y)) := RingHom.congr_fun he y
  have h := map_dvd a hx
  rw [map_pow, he', he'] at h
  have h' := map_dvd k (map_dvd j hs)
  rw [map_pow, map_pow] at h'
  have h0 := (map_ne_zero_iff k hk).mpr hn
  have hi : k (j (g d)) ∣ 1 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero n h0)).mp
    rw [mul_one, ← pow_succ]
    exact h.trans h'
  exact hnu (isUnit_of_map_unit k _ (isUnit_iff_dvd_one.mpr hi))

private theorem inverse (hf : ArcUntilt.Covers d f) {n : ℕ} {x : R}
    (hx : f d ^ (n+1) ∣ f x) {T : Type u} [CommRing T] [Algebra R T] (z s : T)
    (hs : s * z = 1) (hz : z * algebraMap R T d ^ n = algebraMap R T x)
    (hd : IsUnit (algebraMap R T d)) : IsIntegral R z := by
  let B := Algebra.adjoin R ({s} : Set T)
  let i := algebraMap B T
  let g := algebraMap R B
  have hi : Function.Injective i := Subtype.val_injective
  have h (a : R) : i (g a) = algebraMap R T a :=
    (IsScalarTower.algebraMap_apply R B T a).symm
  have hr : IsRegular (g d) := by
    apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro b c he
    apply hi
    apply hd.isRegular.left
    simpa only [map_mul, h] using congrArg i he
  have hdiv : g x ∣ g d ^ n := by
    refine ⟨⟨s, Algebra.subset_adjoin (Set.mem_singleton s)⟩, ?_⟩
    apply hi
    rw [map_pow, mul_comm, map_mul, h, h, ← hz, ← mul_assoc]
    change _ = s * z * _
    rw [hs, one_mul]
  obtain ⟨c, hc⟩ := ((unit hf hx g hr hdiv).pow n).exists_right_inv
  have he : i (g x * c) = z := by
    have hc' := congrArg i hc
    rw [map_mul, map_pow, h, map_one] at hc'
    rw [map_mul, h, ← hz, mul_assoc, hc', mul_one]
  apply isIntegral_of_isIntegral_adjoin_of_mul_eq_one z s hs
  rw [← he]
  exact isIntegral_algebraMap

open Polynomial

/-- A denominator which divides with one order to spare after the cover
gives an integral fraction over the source, even with torsion. -/
public theorem integral (hf : ArcUntilt.Covers d f) {n : ℕ} {x : R}
    (hx : f d ^ (n+1) ∣ f x) {U : Type u} [CommRing U] [Algebra R U]
    (z : U) (hz : z * algebraMap R U d ^ n = algebraMap R U x)
    (hd : IsUnit (algebraMap R U d)) : IsIntegral R z := by
  let T := Localization.Away z
  let j := algebraMap U T
  have he (a : R) : j (algebraMap R U a) = algebraMap R T a :=
    (IsScalarTower.algebraMap_apply R U T a).symm
  have h : IsIntegral R (j z) := by
    refine inverse hf hx _ (IsLocalization.Away.invSelf z) ?_ ?_ ?_
    · exact (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf z)
    · rw [← he, ← he, ← map_pow, ← map_mul, hz]
    · rw [← he]; exact hd.map j
  obtain ⟨q, hm, hq⟩ := h
  rw [← aeval_def, aeval_algebraMap_apply] at hq
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers z) T _).mp hq
  refine ⟨X ^ k * q, (monic_X_pow k).mul hm, ?_⟩
  rw [← aeval_def, map_mul, map_pow, aeval_X]
  exact hk


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
