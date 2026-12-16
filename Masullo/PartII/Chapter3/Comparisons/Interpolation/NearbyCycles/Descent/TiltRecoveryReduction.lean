module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMarkedAcyclic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth

/-! Complete II.3.8.4.1. On smooth affines only the generic étale
recovery map remains to supply the common target. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

open AlgebraicGeometry LiftConstants FixedRecovery
variable [Algebra.Smooth (T ⧸ P.ideal) B]

/-- It suffices to recover the generic étale cochains at the
original affine. No condition on higher Laurent sections remains. -/
public theorem presentation_of_recovery (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (left : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
            Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ,
                (∀ i, Injective (I.X i)) ∧ ∃ t : ArcResolution.sheaves p.val ⟶ I,
                QuasiIso t ∧ QuasiIso ((ArcResolution.modCoefficients p.val).map
                   ((ArcResolution.recovery t).app (CommRingCat.of B)))) :
    let W := AdicCompletion (Ideal.span {(p.val : B)}) B
    Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
      ∃ (A : RelativeCech p B) (E : RelativeLaurent A e), E.HasCommonTarget := by
  apply MarkedCover.presentation P he hb hp left
  intro W _
  obtain ⟨D⟩ := CrystallinePullback.smooth_relativeCech p (P := P) ⟨e, he⟩ hb B
  exact ⟨D, TiltSpread.ordinary P he hp, fun a ↦ marked_acyclic P he hp ((simplices he D).obj a)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
