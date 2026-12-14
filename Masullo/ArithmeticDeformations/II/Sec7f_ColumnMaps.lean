module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.ColumnProjectionD
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.ColumnSectionD
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.SubstitutionChain
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PolynomialConnection
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.FlatSlots

/-! Proposition I.1.7.2.1, p. 50. The smooth column is a retract
of the divided polynomial column in every exterior degree. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline PDPoly Connection
open scoped TensorProduct

local notation "SmoothZ" => smoothRings.FullSubcategory
variable (A : SmoothZ) (n : ℕ) {d : ℕ} (π : MvPolynomial (Fin d) ℤ →+* A.obj)
  (hπ : Function.Surjective π)
local notation "D" => DividedPowerEnvelope.object (envelope A n)
local notation "E" => DividedPowerEnvelope.object (envelope A (n+1))
local notation "B" => PDPoly D d
local notation "P" => MvPolynomial (Fin d) ℤ
local notation "T" => pdCompletion (polynomialPD D d)
local notation "V" => pdCompletion E
local notation "ΩV" => (V ⊗[A.obj] Ω[A.obj⁄ℤ])
local notation "ΩT" => (T ⊗[P] Ω[P⁄ℤ])

local instance slotAlg : Algebra A.obj V := (star A (n+1)).toAlgebra
attribute [local instance] polynomialConnectionAlgebra
local instance polyAlg : Algebra P T := polynomialConnectionAlgebra D d

/-- The section on one-forms, expressed in the polynomial frame. -/
def sectionForms : ΩV →ₛₗ[(toPolynomial A n π hπ).toRingHom] ΩT :=
  letI : Algebra B T := jointCompletionAlgebra D d
  { toFun x := (polynomialOneFormEquiv D d).symm (toPolynomialOneForm A n π hπ x)
    map_add' x y := by
      exact (congrArg (polynomialOneFormEquiv D d).symm
        ((toPolynomialOneForm A n π hπ).map_add x y)).trans
          ((polynomialOneFormEquiv D d).symm.map_add _ _)
    map_smul' r x := by
      exact (congrArg (polynomialOneFormEquiv D d).symm
        (map_smulₛₗ (toPolynomialOneForm A n π hπ) r x)).trans
          ((polynomialOneFormEquiv D d).symm.map_smul _ _) }

/-- The projection on one-forms, expressed in the polynomial frame. -/
def projectionForms : ΩT →ₛₗ[(fromPolynomial A n π).toRingHom] ΩV :=
  letI : Algebra B T := jointCompletionAlgebra D d
  { toFun x := fromPolynomialD A n π (polynomialOneFormEquiv D d x)
    map_add' x y := by
      exact (congrArg (fromPolynomialD A n π)
        ((polynomialOneFormEquiv D d).map_add x y)).trans
          ((fromPolynomialD A n π).map_add _ _)
    map_smul' r x := by
      exact (congrArg (fromPolynomialD A n π)
        ((polynomialOneFormEquiv D d).map_smul r x)).trans
          (map_smulₛₗ (fromPolynomialD A n π) _ _) }

theorem sectionForms_horizontal (x : V) :
    sectionForms A n π hπ ((slotConnection A (n+1)).toLinearMap x) =
      (polynomialConnection D d).toLinearMap ((toPolynomial A n π hπ).toRingHom x) := by
  let : Algebra B T := jointCompletionAlgebra D d
  apply (polynomialOneFormEquiv D d).injective
  exact ((polynomialOneFormEquiv D d).apply_symm_apply _).trans
    ((toPolynomialOneForm_slotPDDerivation A n π hπ x).trans
      (polynomialOneFormEquiv_polynomialConnection D d _).symm)

theorem projectionForms_horizontal (x : T) :
    projectionForms A n π ((polynomialConnection D d).toLinearMap x) =
      (slotConnection A (n+1)).toLinearMap ((fromPolynomial A n π).toRingHom x) := by
  let : Algebra B T := jointCompletionAlgebra D d
  exact (congrArg (fromPolynomialD A n π)
    (polynomialOneFormEquiv_polynomialConnection D d x)).trans
      (fromPolynomialD_completedPolynomialDerivation A n π x)

theorem column_leftInverse : Function.LeftInverse (fromPolynomial A n π).toRingHom (toPolynomial A n π hπ).toRingHom := by
  intro x
  exact congrArg (fun f : V ⟶ V => f x) (toPolynomial_fromPolynomial A n π hπ)

theorem column_forms_leftInverse (q : ℕ) :
    Function.LeftInverse (formSubstitution (projectionForms A n π) q)
      (formSubstitution (sectionForms A n π hπ) q) := by
  apply formSubstitution_leftInverse_of_one_tmul_D (column_leftInverse A n π hπ)
  intro a
  have h := slotConnection_star A (n+1) a
  change (slotConnection A (n+1)).toLinearMap (star A (n+1) a) =
    (1 : V) ⊗ₜ[A.obj] KaehlerDifferential.D ℤ A.obj a at h
  erw [← h, sectionForms_horizontal, projectionForms_horizontal,
    column_leftInverse A n π hπ (star A (n+1) a)]

end Masullo.ADII.Affine.ClassicalCech.Column
