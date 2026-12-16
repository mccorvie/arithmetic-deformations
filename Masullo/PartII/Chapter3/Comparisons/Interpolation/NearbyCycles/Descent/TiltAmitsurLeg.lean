module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRawCompleted

/-! Complete II.3.8.4.1. Canonical legs of the actual Amitsur terms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action Terms.ring Terms.action

variable {p : ℕ} [Fact p.Prime] (X : Cover.{u} p)

/-- The right-to-left ordering of the n+1 tensor factors. -/
@[expose] public def amitsurLeg : (n : ℕ) → Fin (n+1) → X.S →+* (amitsur p n).T.B X
  | 0 => fun _ ↦ RingHom.id X.S
  | n+1 => consLeg X.R (amitsurLeg n)

/-- Each term in the Amitsur proof has the universal property of the
corresponding finite tensor power before completion. -/
public theorem amitsur_raw (n : ℕ) : RawPower X.R (amitsurLeg X n) := by
  induction n with
  | zero => exact RawPower.one X.R X.S
  | succ n ih => exact ih.cons


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
