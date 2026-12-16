module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.TorsionKilled
import TauCeti.RingTheory.DeltaRing.Free

/-! Complete II.3.8.4.1. Extracting a pth root modulo p inside the torsion subgroup. -/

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


local notation "s" => Ideal.Quotient.mk (Ideal.span {(p:B)})

private theorem root_annihilates (perf : Function.Bijective (φ)) {x y z u : T}
    (h : (p:T) * x = D.gen * y) (hz : φ z = u * y) :
    ∃ w : T, (p:T) * w = D.gen * z := by
  have : IsReduced (T ⧸ Ideal.span {(p:T)}) := reduction_reduced perf
  have h0 : π (p:T) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have ht : π (D.gen * z) = 0 := by
    apply IsNilpotent.eq_zero
    refine ⟨p,?_⟩
    have he := congrArg π hz
    rw [DeltaRing.frobenius_apply,map_add,map_pow,map_mul,h0,zero_mul,add_zero,map_mul] at he
    obtain ⟨t,ht⟩ := dvd_pow_self (π D.gen) hp.out.ne_zero
    rw [map_mul,mul_pow,he,ht,mul_comm (π u),mul_mul_mul_comm,torsion_annihilates P D h,zero_mul]
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)
  exact ⟨w,hw.symm⟩

private theorem reduced_value {x u y a b : T}
    (h : x = u * y + D.gen * a + p * b) : s (q x) = s (q u) * s (q y) := by
  have h0 : s (p:B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  simp only [h,map_add q,map_mul q,Ideal.Quotient.eq_zero_iff_mem.mpr D.gen_mem,
    zero_mul,add_zero,map_natCast q,map_add s,map_mul s,h0]

include D in
/-- Torsion in the reduction can be lifted through Frobenius by a torsion
element. No assumption on multiplication by p in the prism quotient is needed. -/
theorem torsion_root (perf : Function.Bijective (φ)) {b : B} (hb : (p:B) * b = 0) :
    ∃ v : B, (p:B) * v = 0 ∧ s b = (s v)^p := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨y,h⟩ := torsion_present P D hb
  obtain ⟨u,hu,hm⟩ := torsion_relation P D perf
  obtain ⟨a,c,hx⟩ := hm x y h
  obtain ⟨z,hz⟩ := perf.surjective (u*y)
  obtain ⟨w,hw⟩ := root_annihilates P D perf h hz
  obtain ⟨d,f,he⟩ := hm w z hw
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨q w * q t,?_,?_⟩
  · rw [← mul_assoc,← map_natCast q,← map_mul,hw,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr
      D.gen_mem,zero_mul,zero_mul]
  have hv : s (q w * q t) = s (q z) := by
    rw [map_mul,reduced_value P D he,mul_right_comm,← map_mul s (q u) (q t),← map_mul q u t,ht,map_one,map_one,one_mul]
  have h0 : s (p:B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [hv,reduced_value P D hx,← map_mul s,← map_mul q,← hz,DeltaRing.frobenius_apply]
  simp only [map_add q,map_pow q,map_mul q,map_natCast q,map_add s,map_mul s,h0,zero_mul,
    add_zero,map_pow s]

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
