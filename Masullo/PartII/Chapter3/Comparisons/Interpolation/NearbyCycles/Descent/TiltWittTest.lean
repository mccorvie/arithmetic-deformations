module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltDeltaTest
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.DeltaRing.WittVector
import Mathlib.RingTheory.WittVector.Complete

/-! Complete II.3.8.4.1. Witt realization over a given marked test,
compatible with the specified map on reductions. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

/-- The Witt model realizes any complete perfect characteristic-p
algebra under the reduction as the reduction of a marked prism. -/
public theorem realize_witt (he : P.ideal = Ideal.span {e}) (X : 𝒯)
    {W : Type u} [CommRing W] [CharP W p.val] [PerfectRing W p.val]
    (b : ModP X.obj.ring p.val →+* W)
    [hc : IsAdicComplete (Ideal.span {b (parameter P e X)}) W] :
    ∃ (Z : 𝒯) (a : X ⟶ Z) (i : ModP Z.obj.ring p.val ≃+* W),
      i.toRingHom.comp (TiltPair.restrict P a) = b := by
  let := X.obj.point.delta
  have hx := DeltaRing.isPerfect_iff.mp X.property
  let π := Ideal.Quotient.mk (Ideal.span {(p.val : X.obj.ring)})
  obtain ⟨v, hv, _⟩ := unique_witt_lift hx (b.comp π)
  have hc' : IsAdicComplete (joint p.val (v (algebraMap T X.obj.ring e))) (WittVector p.val W) := by
    rw [joint, ← Ideal.span_insert]
    apply WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := b (parameter P e X))
    · rw [← WittVector.constantCoeff_apply, map_natCast, CharP.cast_eq_zero W p.val]
      exact dvd_zero _
    · rw [hv]
      exact dvd_refl _
  obtain ⟨Z, a, i, h⟩ := realize_delta P he X v (delta_of_witt hx.2 v) isPerfect_wittVector
  refine ⟨Z, a, i.trans WittVector.quotientPEquiv, ?_⟩
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  change WittVector.quotientPEquiv ((i.toRingHom.comp (TiltPair.restrict P a)) (π z)) = _
  rw [h, show π z = Ideal.Quotient.mk (Ideal.span {(p.val : X.obj.ring)}) z from rfl,
    ModP.map_mk]
  exact hv z

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
