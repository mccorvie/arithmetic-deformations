module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpModel

/-! Complete II.3.8.4.1. Reduction of the generic fibre makes the zeroth coordinate
of a compatible root sequence detect vanishing. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u


open Perfection TauCeti

/-- A multiplicative comparison with a system of roots detects zero
at the zeroth coordinate when the generic ring is reduced. -/
public theorem roots_zero {U V : Type*} [CommRing U] [CommRing V] [IsReduced V]
    {p : ℕ} [hp : Fact p.Prime] (i : U ≃* Perfection V p) (x : U) :
    coeffMonoidHom V p 0 (i x) = 0 ↔ x = 0 := by
  have hz (n : ℕ) : coeffMonoidHom V p n (i 0) = 0 := by
    let z : Perfection V p := ⟨fun _ ↦ 0, fun _ ↦ zero_pow hp.out.ne_zero⟩
    have h : i 0 = i 0 * z := by
      rw [← i.apply_symm_apply z, ← map_mul, zero_mul]
    rw [h, map_mul, show coeffMonoidHom V p n z = 0 from rfl, mul_zero]
  refine ⟨fun h ↦ i.injective (extMonoid fun n ↦ ?_), by rintro rfl; exact hz _⟩
  rw [hz]
  exact IsReduced.eq_zero _ ⟨p ^ n, (coeffMonoidHom_pow_p_pow_self _ _).trans h⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
