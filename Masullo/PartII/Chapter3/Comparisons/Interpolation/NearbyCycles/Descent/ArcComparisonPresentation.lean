module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonRecovery
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRecoveryReduction

/-! Complete II.3.8.4.1. A single Čech descent input for the two affine
formulations of the étale comparison. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
universe u

open CategoryTheory TauCeti AlgebraicGeometry PrimeComparison

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
    [Algebra.Smooth (T ⧸ P.ideal) B] {e : T}

/-- The prismatic presentation needed for both comparisons follows
from Čech descent of mod-p generic étale cochains alone. -/
public theorem presentation (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (h : GenericDescent.{u} p.val p.val) :
    let W := AdicCompletion (Ideal.span {(p.val : B)}) B
    Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
      ∃ (A : RelativeCech p B) (E : RelativeLaurent A e), E.HasCommonTarget := by
  apply TiltCochain.presentation_of_recovery P he hb hp
  intro W _
  obtain ⟨I, hi, t, ht⟩ := ArcResolution.exists_injective.{u} p.val
  exact ⟨I, hi, t, ht, recovery_of_descent p.val p.property.ne_zero t ht h _⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
