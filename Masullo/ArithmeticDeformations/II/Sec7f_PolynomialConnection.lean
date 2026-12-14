module

public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialDerivation
public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialFrame
public import Masullo.ArithmeticDeformations.II.Sec7f_Connection

/-!
# The coefficient connection in polynomial coordinates

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
Use the differences themselves as polynomial coordinates. Transport the completed
relative PD derivation through the one-form comparison, then check its restriction
to the ordinary polynomial ring on the coordinate generators.

For the polynomial action on the completion use `letI := polynomialConnectionAlgebra D d`.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.Column

open Crystalline
open scoped TensorProduct

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "P" => MvPolynomial (Fin d) ℤ
local notation "B" => PDPoly D d
local notation "W" => DividedPowerRing.of B _ (PDPoly.Mixed.jointPowers D d)
local notation "T" => pdCompletion W

/-- Evaluate the ordinary polynomial variables at the completed PD variables. -/
@[expose, instance_reducible] def polynomialConnectionAlgebra : Algebra P T :=
  (MvPolynomial.aeval (R := ℤ) fun i ↦ toPDCompletion W (PDPoly.X D d i)).toRingHom.toAlgebra

attribute [local instance] polynomialConnectionAlgebra

/-- The structure map sends each variable to the corresponding completed difference. -/
theorem polynomialConnectionAlgebra_X (i : Fin d) :
    algebraMap P T (MvPolynomial.X i) = toPDCompletion W (PDPoly.X D d i) :=
  MvPolynomial.aeval_X (R := ℤ) (fun j ↦ toPDCompletion W (PDPoly.X D d j)) i

section Construction

/-- Transport the relative derivation back to ordinary one-forms using the
linearity of the frame comparison over the entire completed ring. -/
private def polynomialCoeffDerivation : Derivation ℤ T (T ⊗[P] Ω[P⁄ℤ]) :=
  (polynomialOneFormEquiv D d).symm.toLinearMap.compDer
    (completedPolynomialDerivation D d).toDerivation

private theorem polynomialCoeffDerivation_algebraMap (p : P) :
    polynomialCoeffDerivation D d (algebraMap P T p) =
      (1 : T) ⊗ₜ[P] KaehlerDifferential.D ℤ P p := by
  have h : (polynomialCoeffDerivation D d).compAlgebraMap P =
      (TensorProduct.mk P T Ω[P⁄ℤ] 1).compDer (KaehlerDifferential.D ℤ P) := by
    apply MvPolynomial.derivation_ext
    intro i
    change (polynomialOneFormEquiv D d).symm
        (completedPolynomialDerivation D d (algebraMap P T (MvPolynomial.X i))) =
      (1 : T) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X i)
    rw [LinearEquiv.symm_apply_eq, polynomialConnectionAlgebra_X,
      completedPolynomialDerivation_of, polynomialOneFormEquiv_tmul]
  exact DFunLike.congr_fun h p

private theorem polynomialCoeffDerivation_smul (p : P) (x : T) :
    polynomialCoeffDerivation D d (p • x) =
      p • polynomialCoeffDerivation D d x + x ⊗ₜ[P] KaehlerDifferential.D ℤ P p := by
  rw [Algebra.smul_def, Derivation.leibniz, polynomialCoeffDerivation_algebraMap,
    IsScalarTower.algebraMap_smul T, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The relative coefficient
connection on the joint factorial completion in polynomial coordinates. -/
def polynomialConnection : Connection P T where
  toLinearMap := (polynomialCoeffDerivation D d).toLinearMap
  leibniz := polynomialCoeffDerivation_smul D d

end Construction

/-- Compute the coefficient derivative by the inverse one-form comparison. -/
theorem polynomialConnection_apply (x : T) :
    (polynomialConnection D d).toLinearMap x =
      (polynomialOneFormEquiv D d).symm (completedPolynomialDerivation D d x) := by rfl

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. In the relative PD frame the
coefficient derivative is the completed polynomial derivation. -/
theorem polynomialOneFormEquiv_polynomialConnection (x : T) :
    polynomialOneFormEquiv D d ((polynomialConnection D d).toLinearMap x) =
      completedPolynomialDerivation D d x :=
  (polynomialOneFormEquiv D d).apply_symm_apply _

/-- The product rule holds for arbitrary elements of the completed ring. -/
theorem polynomialConnection_mul (x y : T) :
    (polynomialConnection D d).toLinearMap (x * y) =
      x • (polynomialConnection D d).toLinearMap y +
        y • (polynomialConnection D d).toLinearMap x :=
  (polynomialCoeffDerivation D d).leibniz x y

/-- The connection Leibniz rule for an ordinary polynomial scalar. -/
theorem polynomialConnection_smul (p : P) (x : T) :
    (polynomialConnection D d).toLinearMap (p • x) =
      p • (show T ⊗[P] Ω[P⁄ℤ] from (polynomialConnection D d).toLinearMap x) +
        x ⊗ₜ[P] KaehlerDifferential.D ℤ P p :=
  (polynomialConnection D d).leibniz p x

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. On ordinary polynomials the
connection is the universal differential with unit coefficient. -/
theorem polynomialConnection_algebraMap (p : P) :
    (polynomialConnection D d).toLinearMap (algebraMap P T p) =
      (1 : T) ⊗ₜ[P] KaehlerDifferential.D ℤ P p :=
  polynomialCoeffDerivation_algebraMap D d p

/-- Each completed PD variable differentiates to its ordinary coordinate form. -/
theorem polynomialConnection_X (i : Fin d) :
    (polynomialConnection D d).toLinearMap (toPDCompletion W (PDPoly.X D d i)) =
      (1 : T) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X i) := by
  rw [← polynomialConnectionAlgebra_X, polynomialConnection_algebraMap]

/-- The connection kills the image of the completed old coefficient ring. -/
theorem polynomialConnection_completedCoeff (a : pdCompletion D) :
    (polynomialConnection D d).toLinearMap
      (pdCompletionFunctor.map (jointPolynomialCoeff D d) a) = 0 :=
  (congrArg (polynomialOneFormEquiv D d).symm
    (completedPolynomialDerivation_completedCoeff D d a)).trans (map_zero _)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The divided-power rule for the
coefficient connection on the completed joint ideal. -/
theorem polynomialConnection_dpow (n : ℕ) (x : T) (hx : x ∈ (T).ideal) :
    (polynomialConnection D d).toLinearMap ((T).dividedPowers.dpow (n + 1) x) =
      (T).dividedPowers.dpow n x • (polynomialConnection D d).toLinearMap x :=
  (congrArg (polynomialOneFormEquiv D d).symm
    (completedPolynomialDerivation_dpow D d n x hx)).trans (map_smul _ _ _)

/-- Precision at level `n + 1` determines the coefficient derivative at level `n`. -/
theorem polynomialConnection_congr (n : ℕ) {x y : T}
    (h : pdProjection W (n + 1) x = pdProjection W (n + 1) y) :
    (polynomialConnection D d).toLinearMap x ≡ (polynomialConnection D d).toLinearMap y
      [SMOD PDVertical.moduleLevel W (T ⊗[P] Ω[P⁄ℤ]) n] :=
  PDVertical.map_moduleLevel (polynomialOneFormEquiv D d).symm.toLinearMap
    (fun _ hz ↦ hz) (completedPolynomialDerivation_congr D d n h)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The coefficient connection is
continuous for the factorial filtrations. -/
theorem polynomialConnection_continuous :
    PDVertical.ModuleContinuous W W (polynomialConnection D d).toLinearMap :=
  fun n ↦ ⟨n + 1, fun _ _ ↦ polynomialConnection_congr D d n⟩

end Masullo.ADII.Affine.ClassicalCech.Column
