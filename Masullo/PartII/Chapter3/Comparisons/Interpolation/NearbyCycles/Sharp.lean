module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.PrismTilt
public import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.Jacobson.Basic

/-! Complete II.3.8.4.1. The untilt of the Laurent parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)

private theorem lift_pow (perf : Function.Bijective (DeltaRing.frobenius p T))
    {y : T} (hy : DeltaRing.frobenius p T y = D.gen)
    (x : T ⧸ P.ideal) (hx : Ideal.Quotient.mk (Ideal.span {(p : T ⧸ P.ideal)}) x =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk P.ideal y)) :
    Associated (x ^ p) (p : T ⧸ P.ideal) := by
  let q := Ideal.Quotient.mk P.ideal
  have hu : IsUnit (DeltaRing.delta p y) := by
    have h : IsUnit (DeltaRing.delta p D.gen) := DeltaRing.isDistinguished_iff.mp D.isDistinguished
    rw [← hy, DeltaRing.delta_frobenius] at h
    let i := RingEquiv.ofBijective _ perf
    change IsUnit (i (DeltaRing.delta p y)) at h
    simpa only [i.symm_apply_apply] using h.map i.symm
  have hpow : q y ^ p = (p : T ⧸ P.ideal) * q (-DeltaRing.delta p y) := by
    have h : q (DeltaRing.frobenius p T y) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hy.symm ▸ D.gen_mem)
    rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast] at h
    rw [map_neg, mul_neg]
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hx)
  have h := hp.out.dvd_add_pow_sub_pow_of_dvd (x - q y) (q y)
    (r := (p : T ⧸ P.ideal) ^ 2)
    ((pow_dvd_pow _ hp.out.two_le).trans (pow_dvd_pow_of_dvd ⟨z, hz⟩ p))
    (by rw [sq]; exact mul_dvd_mul_left _ ⟨z, hz⟩)
  rw [sub_add_cancel, hpow] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hunit := (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson
    (Ideal.mul_mem_right w _ P.natCast_mem_jacobson)).mpr hu.neg
  have h' : x ^ p = (p : T ⧸ P.ideal) * q (-DeltaRing.delta p y + p * w) := by
    rw [map_add, map_mul, map_natCast, mul_add, ← mul_assoc, ← sq, ← ha, add_sub_cancel]
  rw [h']
  exact associated_mul_unit_left _ _ (hunit.map q)

/-- Under the tilt identification the image of the equation has sharp
associated to p. This identifies the two opens even in the presence of
p-torsion in the untilt. -/
public theorem sharp (hb : P.IsBounded) (perf : Function.Bijective (DeltaRing.frobenius p T))
    [Fact (¬IsUnit (p : T ⧸ P.ideal))] :
    letI := PrimeComparison.boundedPrism_residue_complete P hb D
    Associated (equiv P D perf (Ideal.Quotient.mk _ D.gen)).untilt (p : T ⧸ P.ideal) := by
  let := PrimeComparison.boundedPrism_residue_complete P hb D
  obtain ⟨y, hy⟩ := perf.surjective D.gen
  let π := Ideal.Quotient.mk (Ideal.span {(p : T)})
  have hπ : π D.gen = (π y) ^ p := by
    have hz : π (p : T) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [← hy, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, hz, zero_mul, add_zero]
  rw [hπ, map_pow, map_pow]
  exact lift_pow P D perf hy _ ((PreTilt.mk_untilt_eq_coeff_zero _).trans (coeff_equiv P D perf y))

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
