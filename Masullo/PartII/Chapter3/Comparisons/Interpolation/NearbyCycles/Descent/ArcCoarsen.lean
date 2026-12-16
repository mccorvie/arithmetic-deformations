module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import TauCeti.RingTheory.Valuation.ValuationRing.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Valuation.Extension

/-! Complete II.3.8.4.1. Coarsening a separated valuation at the radical
of a nonzero nonunit gives a rank-one test preserving that parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
universe u

open IsLocalRing
variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

private theorem contains (t : V) [IsHausdorff (Ideal.span {t}) V]
    (I : Ideal V) [hi : I.IsPrime] (hI : I ≠ ⊥) : t ∈ I := by
  obtain ⟨x, hx, hx0⟩ := I.ne_bot_iff.mp hI
  by_contra hn
  apply hx0
  refine IsHausdorff.haus' (I := Ideal.span {t}) _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (ValuationRing.dvd_total (t ^ n) x).resolve_right fun h ↦
    hn (hi.mem_of_pow_mem n (I.mem_of_dvd h hx))

private theorem rank (t : V) [IsHausdorff (Ideal.span {t}) V]
    (r : Ideal V) [r.IsPrime] (hr : r = (Ideal.span {t}).radical) :
    Ring.KrullDimLE 1 (Localization.AtPrime r) := by
  let W := Localization.AtPrime r
  refine Ring.KrullDimLE.mk₁' fun I hI0 hI ↦ ?_
  let J := I.comap (algebraMap V W)
  have hj : J.IsPrime := Ideal.comap_isPrime _ I
  have hle : J ≤ r := Set.disjoint_compl_left_iff_subset.mp
    ((IsLocalization.isPrime_iff_isPrime_disjoint r.primeCompl W I).mp hI).2
  have hn : J ≠ ⊥ := fun h ↦ hI0 <| by
    dsimp only [J] at h
    rw [← IsLocalization.map_under r.primeCompl W I, Ideal.under, h, Ideal.map_bot]
  have he : J = r := le_antisymm hle (by
    rw [hr, hj.radical_le_iff, Ideal.span_singleton_le_iff_mem]
    exact contains t J hn)
  dsimp only [J] at he
  rw [← IsLocalization.map_under r.primeCompl W I, Ideal.under, he,
    Localization.AtPrime.map_eq_maximalIdeal]
  exact maximalIdeal.isMaximal W

/-- Coarsen at the radical of the parameter. Adic separatedness forces every
nonzero prime of the source to contain that radical. -/
public theorem coarsen (t : V) [IsHausdorff (Ideal.span {t}) V]
    (ht : t ≠ 0) (hu : ¬ IsUnit t) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : Ring.KrullDimLE 1 W) (j : V →+* W), Function.Injective j ∧
      j t ≠ 0 ∧ ¬ IsUnit (j t) := by
  let r := (Ideal.span {t}).radical
  have hr : r.IsPrime := Ideal.IsRadical.isPrime_of_ne_top (Ideal.radical_isRadical _) <| by
    rw [Ne, Ideal.radical_eq_top, Ideal.span_singleton_eq_top]
    exact hu
  let W := Localization.AtPrime r
  have hi := IsLocalization.injective W r.primeCompl_le_nonZeroDivisors
  exact ⟨W, inferInstance, inferInstance, inferInstance, rank t r rfl, algebraMap V W, hi,
    (map_ne_zero_iff _ hi).mpr ht, fun h ↦
      (IsLocalization.AtPrime.isUnit_to_map_iff W r t).mp h
        (Ideal.le_radical (Ideal.mem_span_singleton_self t))⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
