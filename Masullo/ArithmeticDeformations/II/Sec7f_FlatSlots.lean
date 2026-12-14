module

public import Masullo.ArithmeticDeformations.II.Sec7f_SlotConnection
import Masullo.ArithmeticDeformations.II.Sec7f_Curvature
import Masullo.ArithmeticDeformations.II.Sec7f_CurvatureContinuous

/-! ADII v1, Proposition 7.2.2. Flatness of the last-factor connection. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open Crystalline ToricPresentation PDVertical
local notation "SmoothZ" => smoothRings.FullSubcategory

/-- Paper: Proposition 7.2.2, p. 15. Curvature is zero already on the ordinary
divided power envelope. Continuity extends this identity to the completion. -/
theorem slotConnection_isFlat (A : SmoothZ) (k : ℕ) : (slotConnection A k).IsFlat := by
  let E := DividedPowerEnvelope.object (envelope A k)
  letI : Algebra A.obj (pdCompletion E) := (star A k).toAlgebra
  letI : Algebra.Smooth ℤ A.obj := A.property
  apply Connection.isFlat_of_limitDerivation (D := E) (A := A.obj)
    (slotConnection A k) (slotEnvelopeDerivation A k) (slotConnection_eq_limitDerivation A k)
  exact Connection.curvature_limitDerivation_toPDCompletion (A := A) (k := k)
    (slotConnection A k) (fun _ => rfl) (slotBaseDerivation A k) (fun _ => rfl)

/-- Paper: Proposition 7.2.2, p. 15. The partial differentials in all degrees,
compatible with restriction on the old copies and with base change. -/
@[expose] def flatSlotConnections : SlotConnections := slotConnections slotConnection_isFlat

end Masullo.ADII.Affine.ClassicalCech
