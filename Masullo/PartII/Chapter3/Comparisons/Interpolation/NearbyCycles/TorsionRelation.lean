module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.RelativeFrobenius
import TauCeti.RingTheory.DeltaRing.Free

/-! Complete II.3.8.4.1. Detect p-torsion by the annihilator of the equation in the perfect reduction. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
open TauCeti
variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)
local notation "B" => T ⧸ P.ideal
local notation "q" => Ideal.Quotient.mk P.ideal
local notation "φ" => DeltaRing.frobenius p T
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})
local notation "U" => ModP T p
local notation "δ" => DeltaRing.delta p


private theorem scalar_regular (hf : Function.Injective (φ)) :
    IsLeftRegular (p : T) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  apply hf
  rw [map_zero,DeltaRing.frobenius_apply]
  have h := congrArg (DeltaRing.delta p) hx
  rw [DeltaRing.delta_zero,DeltaRing.delta_mul,DeltaRing.delta_natCast_self] at h
  have he : (p : T) * (p : T) ^ (p-1) = (p : T)^p := by
    rw [← pow_succ',Nat.sub_add_cancel hp.out.pos]
  have hz : (p : T) ^ (p-1) * x ^ p = 0 := by
    have h₁ := dvd_pow_self (p : T) (show p-1 ≠ 0 by have := hp.out.two_le; omega)
    have h₃ := mul_dvd_mul h₁ (dvd_pow_self x hp.out.ne_zero)
    rwa [hx,zero_dvd_iff] at h₃
  rw [mul_sub,mul_one,mul_comm (x ^ p),hz,sub_zero,mul_sub,mul_one,he,sub_mul] at h
  rw [← h]
  abel

theorem reduction_reduced (perf : Function.Bijective (φ)) : IsReduced U := by
  apply (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr
  intro x hx
  exact (perfect perf).bijective_frobenius.injective (hx.trans (zero_pow hp.out.ne_zero).symm)

theorem cancel_equation (perf : Function.Bijective (φ)) {x y : T}
    (h : (p : T) * x = D.gen * y) (hy : π y = 0) : q x = 0 := by
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  rw [mul_left_comm D.gen] at h
  rw [scalar_regular perf.injective h,map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr D.gen_mem,zero_mul]

/-- If p x = e y then x modulo (p,e) is y times a fixed unit. -/
theorem torsion_relation (perf : Function.Bijective (φ)) :
    ∃ u : T, IsUnit u ∧ ∀ x y : T, (p : T) * x = D.gen * y →
      ∃ a b : T, x = u * y + D.gen * a + p * b := by
  obtain ⟨d,hd⟩ := perf.surjective D.gen
  have hu : IsUnit (δ d) := by
    have h := DeltaRing.isDistinguished_iff.mp D.isDistinguished
    rw [← hd,DeltaRing.delta_frobenius] at h
    let i := RingEquiv.ofBijective _ perf
    change IsUnit (i (δ d)) at h
    simpa only [i.symm_apply_apply] using h.map i.symm
  refine ⟨_,hu,?_⟩
  intro x y h
  obtain ⟨z,hz⟩ := perf.surjective y
  obtain ⟨w,hw⟩ := perf.surjective x
  have he : d * z = p * w := by
    apply perf.injective
    rw [map_mul,map_mul,map_natCast,hd,hz,hw,h]
  refine ⟨δ z,(p:T)^(p-2) * w^p - δ d * δ z,scalar_regular perf.injective ?_⟩
  have hpow : (p:T)^p = p * p * (p:T)^(p-2) := by
    rw [← sq,← pow_add,Nat.add_sub_of_le hp.out.two_le]
  beta_reduce
  rw [h,← hz,DeltaRing.frobenius_apply,mul_add]
  have hm : D.gen * z^p = p * p * (p:T)^(p-2) * w^p + p * δ d * z^p := by
    rw [← hd,DeltaRing.frobenius_apply,add_mul,← mul_pow,he,mul_pow,hpow]
  rw [hm]
  ring

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
