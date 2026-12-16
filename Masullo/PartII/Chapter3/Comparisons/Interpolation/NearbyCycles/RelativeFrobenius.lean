module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.PrismTilt
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.DeltaRing.Free

/-! Complete II.3.8.4.1. Relative Frobenius and root closure on the generic open. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)
local notation "q" => Ideal.Quotient.mk P.ideal
local notation "φ" => DeltaRing.frobenius p T

private theorem associated_pow (perf : Function.Bijective (φ))
    {y : T} (hy : φ y = D.gen) : Associated ((q y) ^ p) (p : T ⧸ P.ideal) := by
  have hu : IsUnit (DeltaRing.delta p y) := by
    have h := DeltaRing.isDistinguished_iff.mp D.isDistinguished
    rw [← hy, DeltaRing.delta_frobenius] at h
    let i := RingEquiv.ofBijective _ perf
    change IsUnit (i (DeltaRing.delta p y)) at h
    simpa only [i.symm_apply_apply] using h.map i.symm
  have h : q (φ y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hy.symm ▸ D.gen_mem)
  rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast] at h
  rw [eq_neg_of_add_eq_zero_left h, ← mul_neg]
  exact associated_mul_unit_left _ _ (hu.map q).neg

private theorem divides_root (perf : Function.Bijective (φ))
    {y : T} (hy : φ y = D.gen) (x : T) (hx : (p : T ⧸ P.ideal) ∣ q x ^ p) : q y ∣ q x := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_pow, ← map_natCast q, ← map_mul, Ideal.Quotient.eq, D.ideal_eq,
    Ideal.mem_span_singleton] at hc
  obtain ⟨b, hb⟩ := hc
  obtain ⟨z, rfl⟩ := perf.surjective b
  obtain ⟨u, hu⟩ := perf.surjective (a + DeltaRing.delta p x)
  have he : x = y * z + p * u := by
    apply perf.injective
    rw [map_add, map_mul, map_mul, map_natCast, hu, hy, ← hb, DeltaRing.frobenius_apply,
      mul_add, ← add_assoc, sub_add_cancel]
  have hd := (dvd_pow_self (q y) hp.out.ne_zero).trans (associated_pow P D perf hy).dvd
  rw [he, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)

include D in
/-- A relative Frobenius isomorphism B/(π) ≃ B/(πᵖ), with πᵖ associated
to p. No injectivity of multiplication by p on B is used. -/
public theorem relative_frobenius (perf : Function.Bijective (φ)) :
    ∃ (π : T ⧸ P.ideal) (h : Associated (π ^ p) (p : T ⧸ P.ideal)),
      Function.Bijective (frobeniusModPow p h.dvd) := by
  obtain ⟨y, hy⟩ := perf.surjective D.gen
  have h := associated_pow P D perf hy
  refine ⟨q y, h, (frobeniusModPow_injective_iff h.dvd).mpr ?_,
    (frobeniusModPow_surjective_iff h.dvd).mpr ?_⟩
  · intro b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact divides_root P D perf hy x (h.symm.dvd.trans hb)
  · intro b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨z, rfl⟩ := perf.surjective x
    refine ⟨q z, h.dvd.trans ?_⟩
    rw [DeltaRing.frobenius_apply, map_add, map_mul, map_pow, map_natCast, add_sub_cancel_left]
    exact dvd_mul_right _ _

private theorem away_root {R W : Type*} [CommRing R] [CommRing W] [Algebra R W]
    [IsLocalization.Away (p : R) W] {π : R} (h : Associated (π ^ p) (p : R)) :
    IsLocalization.Away π W := by
  have : IsLocalization.Away (π ^ p) W := IsLocalization.Away.of_associated h.symm
  apply IsLocalization.of_le (Submonoid.powers (π ^ p))
  · exact Submonoid.powers_le.mpr ⟨p, rfl⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := hx
    have hu := IsLocalization.Away.algebraMap_isUnit (S := W) (π ^ p)
    rw [map_pow] at hu ⊢
    exact (isUnit_of_dvd_unit (dvd_pow_self _ hp.out.ne_zero) hu).pow n

include D in
/-- If the prism is transversal, its quotient is p-root closed in the
generic open. This applies to any model of the localization. -/
public theorem root_closed (perf : Function.Bijective (φ)) (hr : IsLeftRegular (p : T ⧸ P.ideal))
    (W : Type*) [CommRing W] [Algebra (T ⧸ P.ideal) W]
    [IsLocalization.Away (p : T ⧸ P.ideal) W] :
    (⊥ : Subalgebra (T ⧸ P.ideal) W).IsPRootClosed p := by
  obtain ⟨π, h, hf⟩ := relative_frobenius P D perf
  have : IsLocalization.Away π W := away_root h
  have hπ : π ∈ nonZeroDivisors (T ⧸ P.ideal) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply hr
    change (p : T ⧸ P.ideal) * x = (p : T ⧸ P.ideal) * 0
    rw [mul_zero]
    obtain ⟨a, ha⟩ := (dvd_pow_self π hp.out.ne_zero).trans h.dvd
    rw [ha, mul_comm _ x, ← mul_assoc, hx, zero_mul]
  exact (frobeniusModPow_injective_iff_isPRootClosed h.dvd W hπ).mp hf.injective

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
