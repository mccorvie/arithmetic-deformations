module

public import Masullo.AppendixA.Relative.Construction.IntegralOrbit
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Basic

/-! Complete A.7.3.6. Integrality of p/[p] at precision m after
inverting m!. For p>m the last binomial coefficient occurs in a
power annihilated by the precision ideal. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open TauCeti DeltaRing

variable {A : Type*} [CommRing A] {p m : ℕ} [hp : Fact p.Prime]
  [DeltaRing p A] {U : Subring A} {t : A}

private theorem expansion (t : A) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 + t) ^ i =
      ∑ i ∈ Finset.range n, (n.choose (i + 1) : A) * t ^ i := by
  have h := Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := ℤ) n
  simp only [Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp] at h
  have e := congrArg (Polynomial.aeval t) h
  rw [add_comm (1 : A)]
  simpa only [map_sum, map_pow, map_add, Polynomial.aeval_X, map_one, map_mul, map_natCast] using e

private theorem inverse_one (V : Subring A) {z y : A} (hz : z ∈ V)
    (he : z * y = 1) (ht : t ∣ 1 - z) (hi : ∀ a : A, t ^ m ∣ a → a ∈ V) : y ∈ V := by
  let s := ∑ i ∈ Finset.range m, (1-z) ^ i
  have hs : s ∈ V := V.sum_mem fun i _ => V.pow_mem (V.sub_mem V.one_mem hz) _
  have hd : t ^ m ∣ y - s := by
    have hh : s * z = 1 - (1-z)^m := by
      simpa only [sub_sub_cancel] using geom_sum_mul_neg (1-z) m
    rw [show y - s = (1-z)^m * y by
      rw [show (1-z)^m = 1 - s * z by rw [hh, sub_sub_cancel], sub_mul, mul_assoc,
        he, mul_one, one_mul]]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht m) y
  simpa only [sub_add_cancel] using V.add_mem (hi _ hd) hs

private theorem nat_mem (U : Subring A) (i : ℕ) : (i : A) ∈ U := by
  rw [← map_natCast U.subtype]
  exact (i : U).property

private theorem normalized_sum (V : Subring A) {r : A} (hr : (p : A) * r = 1)
    (hs : p ≤ m → r ∈ V) (ht : t ∈ V) (hi : ∀ a : A, t ^ m ∣ a → a ∈ V) :
    (∑ i ∈ Finset.range p, (1 + t) ^ i) * r ∈ V := by
  rw [expansion, Finset.sum_mul]
  refine V.sum_mem fun i hi' => ?_
  by_cases h : m ≤ i
  · exact hi _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ h) _) _)
  by_cases h' : p ≤ m
  · exact V.mul_mem (V.mul_mem (nat_mem _ _) (V.pow_mem ht _)) (hs h')
  obtain ⟨k,hk⟩ := hp.out.dvd_choose_self (Nat.succ_ne_zero i) (show i + 1 < p by omega)
  rw [hk, Nat.cast_mul, mul_right_comm, mul_right_comm (p : A), hr, one_mul]
  exact V.mul_mem (nat_mem _ _) (V.pow_mem ht _)

private theorem normalized_one {r : A} (hr : (p : A) * r = 1) (t : A) :
    t ∣ 1 - (∑ i ∈ Finset.range p, (1 + t) ^ i) * r := by
  have hd : t ∣ (∑ i ∈ Finset.range p, (1 + t) ^ i) - p := by
    rw [← nsmul_one, ← Finset.card_range p, ← Finset.sum_const, Finset.card_range,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    simpa only [add_sub_cancel_left] using sub_one_dvd_pow_sub_one (1+t) k
  simpa only [sub_mul, hr, neg_sub] using dvd_neg.mpr (dvd_mul_of_dvd_left hd r)

/-- Every δ-iterate of p/[p] evaluates integrally through order m. -/
theorem denominator {r y : A} (hr : (p : A) * r = 1)
    (hs : p ≤ m → r ∈ U) (ht : ∀ n, t ∈ through p U n)
    (hi : ∀ a : A, t ^ m ∣ a → a ∈ U) (hf : t ∣ frobenius p A t)
    (hy : (∑ i ∈ Finset.range p, (1 + t) ^ i) * r * y = 1)
    (n : ℕ) : y ∈ through p U n := by
  have hu : IsUnit (p : A) := ⟨⟨_, r, hr, (mul_comm _ _).trans hr⟩, rfl⟩
  have hI (a : A) (ha : t ^ m ∣ a) : a ∈ through p U n := by
    apply of_ideal hu (Ideal.span {t^m}) (fun z hz => hi z (Ideal.mem_span_singleton.mp hz))
      _ (Ideal.mem_span_singleton.mpr ha)
    intro z hz
    have he := map_dvd (frobenius p A) (Ideal.mem_span_singleton.mp hz)
    rw [map_pow] at he
    exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow_of_dvd hf m).trans he)
  refine inverse_one _ (normalized_sum _ hr ?_ (ht n) hI) hy (normalized_one hr t) hI
  intro h
  apply inverse hr (fun j => nat_mem _ _) _ n
  intro i
  suffices (frobenius p A)^[i] r = r by rw [this]; exact hs h
  apply Function.iterate_fixed
  apply hu.mul_left_cancel
  rw [hr, ← map_natCast (frobenius p A), ← map_mul, hr, map_one]

end Masullo.ADI.Scholze.Construction.IntegralOrbit
