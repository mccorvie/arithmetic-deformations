module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.TorsionRelation
import TauCeti.RingTheory.DeltaRing.Free

/-! Complete II.3.8.4.1. The p-power torsion is killed by p and contains no nonzero nilpotents. -/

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


theorem torsion_present {x : T} (hx : (p:B) * q x = 0) :
    ∃ y : T, (p:T) * x = D.gen * y := by
  rw [← map_natCast q,← map_mul,Ideal.Quotient.eq_zero_iff_mem,D.ideal_eq,
    Ideal.mem_span_singleton] at hx
  exact hx

theorem torsion_annihilates {x y : T} (h : (p:T) * x = D.gen * y) :
    π D.gen * π y = 0 := by
  have h0 : π (p : T) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [← map_mul,← h,map_mul,h0,zero_mul]

include D

/-- A p-torsion element whose pth power is a multiple of p is zero. -/
theorem torsion_separated (perf : Function.Bijective (φ)) {b : B}
    (hb : (p:B) * b = 0) (hd : (p:B) ∣ b ^ p) : b = 0 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨y,h⟩ := torsion_present P D hb
  have hy := torsion_annihilates P D h
  have h0 : π (p : T) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have : IsReduced (T ⧸ Ideal.span {(p:T)}) := reduction_reduced perf
  have hx : π x * π y = 0 := by
    obtain ⟨a,ha⟩ := hd
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow,← map_natCast q,← map_mul,Ideal.Quotient.eq,D.ideal_eq,
      Ideal.mem_span_singleton] at ha
    obtain ⟨w,hw⟩ := ha
    have he := congrArg π hw
    rw [map_sub,map_pow,map_mul,h0,zero_mul,sub_zero,map_mul] at he
    apply IsNilpotent.eq_zero
    refine ⟨p,?_⟩
    obtain ⟨t,ht⟩ := dvd_pow_self (π y) hp.out.ne_zero
    rw [mul_pow,he,ht,mul_mul_mul_comm,hy,zero_mul]
  obtain ⟨u,hu,hm⟩ := torsion_relation P D perf
  obtain ⟨a,z,hz⟩ := hm x y h
  rw [hz,map_add,map_add,map_mul,map_mul,map_mul,h0,zero_mul,add_zero,add_mul,
    mul_right_comm (π D.gen),hy,zero_mul,add_zero,mul_assoc] at hx
  apply cancel_equation P D perf h
  apply IsNilpotent.eq_zero
  refine ⟨2,?_⟩
  rw [sq]
  exact (hu.map π).mul_right_inj.mp (hx.trans (mul_zero _).symm)

theorem torsion_killed (perf : Function.Bijective (φ)) {b : B} {n : ℕ}
    (hb : (p:B)^n * b = 0) : (p:B) * b = 0 := by
  induction n generalizing b with
  | zero => rw [pow_zero,one_mul] at hb; rw [hb,mul_zero]
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hb
    exact torsion_separated P D perf (ih (b := (p:B) * b) hb)
      (dvd_pow (dvd_mul_right _ _) hp.out.ne_zero)

theorem torsion_reduced (perf : Function.Bijective (φ)) {b : B}
    (hb : (p:B) * b = 0) (hn : IsNilpotent b) : b = 0 := by
  obtain ⟨n,hn⟩ := hn
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at hn
    exact (one_mul b).symm.trans (by rw [hn,zero_mul])
  | succ n ih =>
    by_cases h : n = 0
    · simpa [h] using hn
    have he : (b^p)^n = 0 := by
      rw [← pow_mul]
      apply pow_eq_zero_of_le _ hn
      have := Nat.mul_le_mul_right n hp.out.two_le
      omega
    exact torsion_separated P D perf hb
      (by rw [ih (by obtain ⟨t,ht⟩ := dvd_pow_self b hp.out.ne_zero; rw [ht,← mul_assoc,hb,zero_mul]) he]; exact dvd_zero _)

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
