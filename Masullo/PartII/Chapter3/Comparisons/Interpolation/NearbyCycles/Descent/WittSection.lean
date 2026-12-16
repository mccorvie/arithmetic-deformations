module

public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.RingTheory.WittVector.Basic
import TauCeti.RingTheory.DeltaRing.Torsion
import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-! Complete II.3.8.4.1. The canonical Witt section of a δ-ring
with injective Frobenius, constructed using Dwork's criterion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti WittVector

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]

/-- A ring section of the zeroth Witt component, with all ghost
components prescribed by the Frobenius lift. -/
public theorem exists_witt_section (h : Function.Injective (DeltaRing.frobenius p T)) :
    ∃ s : T →+* WittVector p T, (∀ x, (s x).coeff 0 = x) ∧
      ∀ x n, ghostMap (s x) n = (DeltaRing.frobenius p T)^[n] x := by
  let F := DeltaRing.frobenius p T
  have inj := TauCeti.WittVector.ghostMap_injective
    (DeltaRing.isRegular_natCast_of_injective_frobenius h).mem_nonZeroDivisors
  have he (x : T) : ∃ w : WittVector p T, ghostMap w = fun n ↦ F^[n] x := by
    refine (TauCeti.WittVector.mem_range_ghostMap_iff F
      (DeltaRing.natCast_dvd_frobenius_sub_pow (p := p)) _).mpr ?_
    intro n
    rw [Function.iterate_succ_apply', sub_self]
    exact dvd_zero _
  choose w hw using he
  let s : T →+* WittVector p T :=
    { toFun := w
      map_one' := inj (by rw [hw, map_one]; funext n; exact iterate_map_one F n)
      map_zero' := inj (by rw [hw, map_zero]; funext n; exact iterate_map_zero F n)
      map_mul' := fun a b ↦ inj (by
        rw [hw, map_mul, hw, hw]
        funext n
        exact iterate_map_mul F n a b)
      map_add' := fun a b ↦ inj (by
        rw [hw, map_add, hw, hw]
        funext n
        exact iterate_map_add F n a b) }
  refine ⟨s, fun x ↦ ?_, fun x n ↦ congrFun (hw x) n⟩
  have hz : ghostMap (w x) 0 = x := congrFun (hw x) 0
  change (w x).coeff 0 = x
  simpa [ghostMap_apply, ghostComponent_apply, aeval_wittPolynomial] using hz

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
