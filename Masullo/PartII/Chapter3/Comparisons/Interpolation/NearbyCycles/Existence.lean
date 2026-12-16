module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Localization
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth

/-! Complete II.3.8.4.1. Construction of the diagrams on the affine basis. -/

noncomputable section
namespace Masullo.ADIV.Interpolation

open PrimeComparison TauCeti
universe u

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The Čech–Alexander and Laurent
diagrams exist on every smooth affine over a bounded oriented prism.
Perfection is unnecessary for this first clause of `nearbyCycles_affineBasis`. -/
public theorem nearbyCycles_affineBasis_exists {T : Type u} [CommRing T] (p : Nat.Primes)
    [Fact p.val.Prime] [DeltaRing p.val T] (P : Prism p.val T) (hb : P.IsBounded)
    (e : T) (he : P.ideal = Ideal.span {e}) (R : CommAlgCat.{u} (T ⧸ P.ideal))
    (smooth : Algebra.Smooth (T ⧸ P.ideal) R) :
    ∃ D : RelativeCech p R, Nonempty (RelativeLaurent D e) := by
  obtain ⟨D⟩ := CrystallinePullback.smooth_relativeCech p (P := P) ⟨e, he⟩ hb R
  exact ⟨D, ⟨RelativeLaurent.ofCech D e⟩⟩

end Masullo.ADIV.Interpolation
