module

public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialFrame
public import Masullo.ArithmeticDeformations.II.Sec7f_JointConstant
public import Masullo.ArithmeticDeformations.II.Sec7f_FormSubstitution

/-!
# Degree zero of the polynomial column comparison

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
The empty wedge in `Connection.formSubstitution_tmul_unitDegZero` identifies
the map from the old envelope with the inclusion of constant relative forms.
-/

public section

namespace Masullo.ADII.Affine.ClassicalCech.Column

open Crystalline
open scoped TensorProduct

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "P" => MvPolynomial (Fin d) ℤ
local notation "B" => PDPoly D d
local notation "W" => DividedPowerRing.of B _ (PDPoly.Mixed.jointPowers D d)
local notation "T" => pdCompletion W

/-- The empty wedge in the polynomial frame gives back its coefficient
under the degree-zero equivalence at the joint completion. -/
theorem jointZeroEquiv_polynomialFrameLimit_unit [Algebra P T] (x : T) :
    jointZeroEquiv D d (polynomialFrameLimit D d 0
      (x ⊗ₜ[P] exteriorPower.unitDegZero P Ω[P⁄ℤ])) = x := by
  have hunit : exteriorPower.unitDegZero P Ω[P⁄ℤ] = exteriorPower.ιMulti P 0
      (fun j ↦ KaehlerDifferential.D ℤ P (MvPolynomial.X (Fin.elim0 j))) :=
    congrArg (exteriorPower.ιMulti P 0) (Subsingleton.elim _ _)
  rw [hunit]
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have h := polynomialFrameLimit_tmul_ιMulti_val D d 0 x Fin.elim0 n
  rw [← hb, Module.Quotient.mk_smul_mk] at h
  have he := (jointZeroEquiv_val_iff D d _ n _).mpr h
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at he
  exact he.trans hb

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The polynomial frame carries
the completed coefficient inclusion tensored with the empty wedge to the
inclusion of constant relative zero-forms. -/
theorem polynomialFrameLimit_unit [Algebra P T] (a : pdCompletion D) :
    polynomialFrameLimit D d 0
      (completedJointInclusion D d a ⊗ₜ[P] exteriorPower.unitDegZero P Ω[P⁄ℤ]) =
        jointZeroInclusion D d a := by
  apply (jointZeroEquiv D d).injective
  rw [jointZeroEquiv_polynomialFrameLimit_unit, jointZeroEquiv_inclusion]

end Masullo.ADII.Affine.ClassicalCech.Column
