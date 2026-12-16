module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ScaledRoots
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericSharp
import TauCeti.RingTheory.DeltaRing.Free

/-! Complete II.3.8.4.1. On a perfect prism, multiplication by the tilt parameter clears every lifted root. -/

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


open Perfection

include D in
theorem clear_root_kernel (perf : Function.Bijective (φ)) (W : Type*) [CommRing W]
    [Algebra B W] [IsLocalization.Away (p:B) W] (t : Perfection B p)
    (ht : Associated (coeffMonoidHom B p 0 t) (p:B)) : ClearsKernel t W := by
  intro n x y h
  have h₁ : (p:B) * (x-y) = 0 :=
    kernel_killed P D perf (W := W) (by rw [map_sub,h,sub_self])
  rw [← sub_eq_zero,← mul_sub]
  apply torsion_reduced P D perf
  · rw [mul_left_comm,h₁,mul_zero]
  refine ⟨p^n,?_⟩
  obtain ⟨a,ha⟩ := ht.symm.dvd
  obtain ⟨b,hb⟩ := dvd_pow_self (x-y) (pow_ne_zero n hp.out.ne_zero)
  rw [mul_pow,coeffMonoidHom_pow_p_pow_self,ha,hb,mul_mul_mul_comm,h₁,zero_mul]

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
