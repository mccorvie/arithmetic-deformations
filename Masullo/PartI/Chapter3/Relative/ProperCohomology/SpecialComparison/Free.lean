module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Substitution
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.ColumnComparison

/-! Transfer the joint contraction of ADII §7 to the relative connection
interface on the polynomial side. The ring of old coefficients is arbitrary. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline PDPoly
open Affine.ClassicalCech (pdCompletion toPDCompletion pdCompletionFunctor liftPD
  pdCompletion_hom_ext liftPD_continuous liftPD_apply_of FactorialContinuous)
open Affine.ClassicalCech.Column Affine.ClassicalCech.PDVertical
open scoped TensorProduct

attribute [local instance] polynomialConnectionAlgebra

variable (D : DividedPowerRing.{0}) (m : ℕ)
local notation "P" => MvPolynomial (Fin m) ℤ
local notation "B" => PDPoly D m
local notation "W" => DividedPowerRing.of B _ (Mixed.jointPowers D m)
local notation "T" => pdCompletion W
local notation "ΩT" => (T ⊗[P] Ω[P⁄ℤ])
local notation:max "formsP" q:arg => (T ⊗[P] (⋀[P]^q Ω[P⁄ℤ]))
local notation "coeff" => pdCompletionFunctor.map (polynomialCoeff D m)

/-- The relative PD derivative in the ordinary polynomial frame. -/
@[expose] def freeD : DividedPowerDerivation ℤ T (algebraMap ℤ T) ΩT :=
  let δ := Derivation.mk' (polynomialConnection D m).toLinearMap (polynomialConnection_mul D m)
  { toDerivation := δ
    map_ringHom' := δ.map_algebraMap
    map_dpow' k hk x hx := by
      cases k with
      | zero => exact (lt_irrefl _ hk).elim
      | succ k => exact polynomialConnection_dpow D m k x hx }

/-- The polynomial column differentiates only the difference variables. -/
@[expose] def free : Connection ℤ P T :=
  ⟨(polynomialConnection D m).toLinearMap, polynomialConnection_smul D m⟩

theorem free_d (q : ℕ) : (free D m).d q = (polynomialConnection D m).d q := by
  apply Connection.ext_ιMulti_D
  intro x a
  exact (Connection.d_tmul (free D m) q x _).trans
    (Affine.ClassicalCech.Connection.d_tmul (polynomialConnection D m) q x _).symm

theorem free_flat : (free D m).IsFlat := by
  rw [Connection.isFlat_iff, free_d, free_d]
  exact (Affine.ClassicalCech.Connection.isFlat_iff _).mp (polynomialConnection_flat D m)

theorem freeD_coeff (a : pdCompletion D) : freeD D m (coeff a) = 0 := by
  have he : polynomialCoeff D m = jointPolynomialCoeff D m :=
    DividedPowers.DPMorphism.ext (funext fun x => polynomialCoeff_apply D m x)
  rw [he]
  exact polynomialConnection_completedCoeff D m a

theorem freeD_continuous : ModuleContinuous W W (freeD D m) :=
  polynomialConnection_continuous D m

theorem coeff_eq (a : pdCompletion D) : coeff a = completedJointInclusion D m a := by
  have h : coeff = completedJointInclusion D m := by
    apply pdCompletion_hom_ext (liftPD_continuous (polynomialCoeff D m ≫ toPDCompletion W))
      (completedJointInclusion_continuous D m)
    apply ConcreteCategory.hom_ext
    intro x
    exact (liftPD_apply_of (polynomialCoeff D m ≫ toPDCompletion W) x).trans
      ((congrArg (toPDCompletion W).toRingHom (polynomialCoeff_apply D m x)).trans
        (completedJointInclusion_of D m x).symm)
  exact congrArg (fun f : pdCompletion D ⟶ T => f a) h

local notation:max "Ωj" q:arg => dividedPowerDifferentialForms (A := D) (gamma D m) q
local notation:max "limitForms" q:arg =>
  System.moduleLimit (pdSystem (R := B) (Mixed.jointPowers D m)) (Ωj q)
local notation:max "Ωhat" q:arg => RestrictScalars D B ↥(limitForms q)
local notation:max "family" q:arg => RestrictScalars.addEquiv D B ↥(limitForms q)

private def chart (q : ℕ) : formsP q ≃+ Ωhat q :=
  (polynomialFrameLimit D m q).toAddEquiv.trans (family q).symm

private theorem chart_d (q : ℕ) (x : formsP q) :
    chart D m (q+1) ((free D m).d q x) = jointDifferential D m q (chart D m q x) := by
  rw [free_d]
  exact polynomialFrameLimit_d D m _ (polynomialOneFormEquiv_polynomialConnection D m) q x

/-- Every closed zero-form comes from the completed old ring. -/
theorem free_constants (x : formsP 0) (hx : (free D m).d 0 x = 0) :
    ∃ a : pdCompletion D, (show T from coeff a) ⊗ₜ[P] exteriorPower.unitDegZero P Ω[P⁄ℤ] = x := by
  obtain ⟨a, ha, -⟩ := joint_zero_cycle D m (chart D m 0 x)
    (by rw [← chart_d, hx, map_zero])
  refine ⟨a, (chart D m 0).injective ((family 0).injective ?_)⟩
  rw [coeff_eq, ← ha]
  exact ((family 0).apply_symm_apply (polynomialFrameLimit D m 0 _)).trans
    (polynomialFrameLimit_unit D m a)

/-- The joint PD homotopy gives primitives in every positive degree. -/
theorem free_primitive (q : ℕ) (x : formsP (q+1)) (hx : (free D m).d (q+1) x = 0) :
    ∃ y : formsP q, (free D m).d q y = x := by
  refine ⟨(chart D m q).symm (jointHomotopy D m q (chart D m (q+1) x)),
    (chart D m (q+1)).injective ?_⟩
  rw [chart_d, AddEquiv.apply_symm_apply]
  exact joint_cycle_boundary D m q _ (by rw [← chart_d, hx, map_zero])

end Masullo.ADII.Scholze.SpecialComparison
