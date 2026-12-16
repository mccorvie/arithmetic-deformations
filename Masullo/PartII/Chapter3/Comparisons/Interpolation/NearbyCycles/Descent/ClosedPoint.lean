module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! Complete II.3.8.4.1. A generic point of an adic ring specializes
to a closed point at which the parameter is still non-nilpotent. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent

/-- The parameter may be a zero divisor. Its image at a suitable local
ring is not nilpotent, since that point specializes a point of D(t). -/
public theorem closed_point {R : Type*} [CommRing R] (t : R)
    [IsAdicComplete (Ideal.span {t}) R] [Nontrivial (Localization.Away t)] :
    ∃ (m : Ideal R) (_ : m.IsMaximal),
      t ∈ m ∧ ¬ IsNilpotent (algebraMap R (Localization.AtPrime m) t) := by
  obtain ⟨q, hq⟩ := Ideal.exists_maximal (Localization.Away t)
  let r := q.comap (algebraMap R (Localization.Away t))
  have hr : r.IsPrime := Ideal.comap_isPrime _ _
  have ht : t ∉ r := fun h => hq.ne_top
    (Ideal.eq_top_of_isUnit_mem q h (IsLocalization.Away.algebraMap_isUnit t))
  obtain ⟨m, hm, hrm⟩ := Ideal.exists_le_maximal r hr.ne_top
  have htm := Ring.jacobson_le_of_isMaximal m
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self t))
  refine ⟨m, hm, htm, ?_⟩
  rintro ⟨n,hn⟩
  rw [← map_pow] at hn
  obtain ⟨⟨s,hs⟩,he⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp hn
  exact (hr.mem_or_mem (show s * t^n ∈ r by rw [he]; exact r.zero_mem)).elim
    (fun h => hs (hrm h)) (fun h => ht (hr.mem_of_pow_mem n h))

/-- An extension preserving one nonzero nonunit of a rank-one
valuation domain is automatically injective. -/
public theorem injective_at_parameter {V W : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] [Ring.KrullDimLE 1 V] [CommRing W] [IsDomain W]
    (f : V →+* W) (t : V) (ht : ¬ IsUnit t) (hne : f t ≠ 0) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hmax := IsLocalRing.eq_maximalIdeal ((RingHom.ker f).isMaximal_of_isPrime_of_ne_bot h)
  apply hne
  rw [← RingHom.mem_ker, hmax]
  exact (IsLocalRing.mem_maximalIdeal _).mpr ht

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
