module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.ColumnMaps
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.JointRetract
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.OldColumn
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PolynomialDifferential
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PolynomialUnit

/-! Proposition I.1.7.2.1, p. 50. Exactness of the full relative column. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column
open CategoryTheory Crystalline PDPoly
open scoped TensorProduct Pointwise

attribute [local instance] polynomialConnectionAlgebra

section Frame

variable (D : DividedPowerRing.{0}) (d : ℕ)
local notation "P" => MvPolynomial (Fin d) ℤ
local notation "B" => PDPoly D d
local notation "W" => DividedPowerRing.of B _ (Mixed.jointPowers D d)
local notation "T" => pdCompletion W
local notation:max "formsP" q:arg => (T ⊗[P] (⋀[P]^q Ω[P⁄ℤ]))
local notation:max "Ω" q:arg => dividedPowerDifferentialForms (A := D) (gamma D d) q
local notation:max "limitForms" q:arg =>
  System.moduleLimit (pdSystem (R := B) (Mixed.jointPowers D d)) (Ω q)
local notation:max "Ωhat" q:arg => RestrictScalars D B ↥(limitForms q)
local notation:max "family" q:arg => RestrictScalars.addEquiv D B ↥(limitForms q)

/-- The completed polynomial connection is flat by the joint differential formula. -/
theorem polynomialConnection_flat : (polynomialConnection D d).IsFlat :=
  isFlat_of_polynomialOneFormEquiv D d _ (polynomialOneFormEquiv_polynomialConnection D d)

/-- A contraction on the completed divided power polynomial algebra proves
exactness for any retract preserving the map from the old coefficients. -/
theorem quasiIso_of_polynomial_retract {K : CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : (CochainComplex.single₀ (ModuleCat ℤ)).obj (ModuleCat.of ℤ (pdCompletion D)) ⟶ K)
    (i : ∀ q, K.X q →+ formsP q) (r : ∀ q, formsP q →+ K.X q)
    (split : ∀ q x, r q (i q x) = x)
    (hi : ∀ q x, i (q+1) (K.d q (q+1) x) = (polynomialConnection D d).d q (i q x))
    (hr : ∀ q y, r (q+1) ((polynomialConnection D d).d q y) = K.d q (q+1) (r q y))
    (ha : ∀ a : pdCompletion D, i 0 (f.f 0 a) =
      completedJointInclusion D d a ⊗ₜ[P] exteriorPower.unitDegZero P Ω[P⁄ℤ]) :
    QuasiIso f := by
  let e (q : ℕ) : formsP q ≃+ Ωhat q :=
    (polynomialFrameLimit D d q).toAddEquiv.trans (family q).symm
  have he (q : ℕ) (x : formsP q) :
      e (q+1) ((polynomialConnection D d).d q x) = jointDifferential D d q (e q x) :=
    polynomialFrameLimit_d D d _ (polynomialOneFormEquiv_polynomialConnection D d) q x
  apply quasiIso_of_joint_retract D d f
    (fun q => (e q).toAddMonoidHom.comp (i q)) (fun q => (r q).comp (e q).symm.toAddMonoidHom)
  · intro q x
    change r q ((e q).symm (e q (i q x))) = x
    rw [AddEquiv.symm_apply_apply, split]
  · intro q x
    exact (congrArg (e (q+1)) (hi q x)).trans (he q (i q x))
  · intro q y
    obtain ⟨x, rfl⟩ := (e q).surjective y
    change r (q+1) ((e (q+1)).symm (jointDifferential D d q (e q x))) =
      K.d q (q+1) (r q ((e q).symm (e q x)))
    erw [← he, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hr]
  · intro a
    change family 0 ((family 0).symm (polynomialFrameLimit D d 0 (i 0 (f.f 0 a)))) = _
    rw [AddEquiv.apply_symm_apply, ha, polynomialFrameLimit_unit]

private theorem completedCoeff_eq (a : pdCompletion D) :
    Series.completedCoeff D d a = completedJointInclusion D d a := by
  have h : Series.completedCoeff D d = completedJointInclusion D d := by
    apply pdCompletion_hom_ext (liftPD_continuous (polynomialCoeff D d ≫ toPDCompletion W))
      (completedJointInclusion_continuous D d)
    apply ConcreteCategory.hom_ext
    intro x
    exact (liftPD_apply_of (polynomialCoeff D d ≫ toPDCompletion W) x).trans
      ((congrArg (toPDCompletion W).toRingHom (polynomialCoeff_apply D d x)).trans
        (completedJointInclusion_of D d x).symm)
  exact congrArg (fun f : pdCompletion D ⟶ pdCompletion W => f a) h

end Frame

section Smooth

open Connection
local notation "SmoothZ" => smoothRings.FullSubcategory
variable (A : SmoothZ) (n : ℕ)
local notation "D" => DividedPowerEnvelope.object (envelope A n)
local notation "E" => DividedPowerEnvelope.object (envelope A (n+1))
local notation "V" => pdCompletion E

private theorem zeroForm_unit :
    zeroFormEquiv A 1 = exteriorPower.unitDegZero A.obj Ω[A.obj⁄ℤ] := by
  rw [zeroFormEquiv_apply A 1 Fin.elim0, one_smul]
  exact congrArg (exteriorPower.ιMulti A.obj 0) (Subsingleton.elim _ _)

/-- Paper: Proposition I.1.7.2.1, p. 50. The full relative de Rham column
is exact over the old envelope. The chosen presentation is used only
in the proof, so no natural choices of presentations are required. -/
theorem fullInclude_quasiIso :
    QuasiIso (flatSlotConnections.fullInclude slotConnection_oldSlot A n) := by
  obtain ⟨d, π, hπ, _⟩ := exists_polynomial_retraction A
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  let : Algebra (MvPolynomial (Fin d) ℤ) (pdCompletion (polynomialPD D d)) :=
    polynomialConnectionAlgebra D d
  let c : Connection A.obj V := slotConnection A (n+1)
  have hmul (x y : V) : c.toLinearMap (x * y) =
      x • c.toLinearMap y +
        y • c.toLinearMap x :=
    (slotPDDerivation A (n+1)).toDerivation.leibniz x y
  refine quasiIso_of_polynomial_retract D d (flatSlotConnections.fullInclude slotConnection_oldSlot A n)
    (fun q => (formSubstitution (sectionForms A n π hπ) q).toAddMonoidHom)
    (fun q => (formSubstitution (projectionForms A n π) q).toAddMonoidHom) ?_ ?_ ?_ ?_
  · exact column_forms_leftInverse A n π hπ
  · intro q x
    rw [SlotConnections.fullColumn_d]
    exact formSubstitution_d (sectionForms A n π hπ) c
      (polynomialConnection D d) hmul (polynomialConnection_mul D d)
      (polynomialConnection_flat D d) (sectionForms_horizontal A n π hπ) q x
  · intro q y
    rw [SlotConnections.fullColumn_d]
    exact formSubstitution_d (projectionForms A n π) (polynomialConnection D d)
      c (polynomialConnection_mul D d) hmul
      (slotConnection_isFlat A (n+1)) (projectionForms_horizontal A n π) q y
  · intro a
    erw [SlotConnections.fullInclude_apply, zeroForm_unit]
    exact (formSubstitution_tmul_unitDegZero (sectionForms A n π hπ) (oldSlot A n a)).trans
      (congrArg (fun t : pdCompletion (polynomialPD D d) =>
        t ⊗ₜ[MvPolynomial (Fin d) ℤ] exteriorPower.unitDegZero
          (MvPolynomial (Fin d) ℤ) Ω[MvPolynomial (Fin d) ℤ⁄ℤ]) ((toPolynomial_oldSlot A n π hπ a).trans (completedCoeff_eq D d a)))

end Smooth

end Masullo.ADII.Affine.ClassicalCech.Column
