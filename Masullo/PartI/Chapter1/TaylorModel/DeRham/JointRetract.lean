module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.JointConstant
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.JointContraction
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Rows

/-! Proposition I.1.7.2.1, p. 50. The relative Poincaré lemma for a column
that is a retract of the joint factorial polynomial completion. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline PDPoly
open scoped Pointwise

variable (D : DividedPowerRing.{0}) (d : ℕ)
local notation "B" => PDPoly D d
local notation:max "Ω" q:arg => dividedPowerDifferentialForms (A := D) (gamma D d) q
local notation:max "limitForms" q:arg =>
  System.moduleLimit (pdSystem (R := B) (Mixed.jointPowers D d)) (Ω q)
local notation:max "Ωhat" q:arg => RestrictScalars D B ↥(limitForms q)
local notation:max "family" q:arg => RestrictScalars.addEquiv D B ↥(limitForms q)
local notation "e₀" => exteriorPower.zeroEquiv B (dividedPowerDifferentials (A := D) (gamma D d))

private theorem zeroOf_eq (ω : Ω 0) :
    family 0 (toJointCompletion D d 0 ((RestrictScalars.addEquiv D B (Ω 0)).symm ω)) =
      jointZeroOf D d ω := by
  apply Subtype.ext
  funext n
  rw [← jointProjection_apply, jointProjection_toJointCompletion, AddEquiv.apply_symm_apply,
    jointZeroOf_val]

/-- The constant-term operator occurring in the homotopy formula is the
projection onto the completed coefficient ring, with its original filtration. -/
theorem jointConstantTerm_eq_projector (x : Ωhat 0) :
    family 0 (jointConstantTerm D d x) = jointZeroProjector D d (family 0 x) := by
  let f : Ωhat 0 → Ωhat 0 := fun y => (family 0).symm (jointZeroProjector D d (family 0 y))
  have hf : JointContinuous D d f := by
    intro n
    refine ⟨n, fun y z h => ?_⟩
    simp only [jointProjection_apply, f, AddEquiv.apply_symm_apply] at h ⊢
    exact jointZeroProjector_preserves_order D d n _ _ h
  suffices h : ⇑(jointConstantTerm D d) = f by
    rw [show jointConstantTerm D d x = f x from congrFun h x]
    exact (family 0).apply_symm_apply _
  refine (jointConstantTerm_continuous D d).ext hf ?_
  intro y
  apply (family 0).injective
  rw [jointConstantTerm_toJointCompletion, zeroOf_eq]
  let ω := RestrictScalars.addEquiv D B (Ω 0) y
  have hω : family 0 (toJointCompletion D d 0 y) = jointZeroOf D d ω := zeroOf_eq D d ω
  change _ = family 0 ((family 0).symm _)
  rw [AddEquiv.apply_symm_apply, hω]
  have hp := jointZeroProjector_of D d (e₀ ω)
  rw [LinearEquiv.symm_apply_apply] at hp
  exact hp.symm

/-- A degree-zero cycle has a unique completed coefficient. -/
theorem joint_zero_cycle (x : Ωhat 0) (hx : jointDifferential D d 0 x = 0) :
    ∃! a : pdCompletion D, jointZeroInclusion D d a = family 0 x := by
  apply (jointZeroProjector_eq_self_iff D d _).mp
  rw [← jointConstantTerm_eq_projector]
  have h := jointHomotopy_differential_zero D d x
  rw [hx, map_zero] at h
  exact congrArg (family 0) (sub_eq_zero.mp h.symm).symm

/-- Paper: Proposition I.1.7.2.1, p. 50. A degreewise retraction over the old
coefficients transfers exactness, without requiring the retractions to be
natural in the smooth algebra or in the horizontal cosimplicial degree. -/
theorem quasiIso_of_joint_retract {K : CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : (CochainComplex.single₀ (ModuleCat ℤ)).obj (ModuleCat.of ℤ (pdCompletion D)) ⟶ K)
    (i : ∀ q, K.X q →+ Ωhat q) (r : ∀ q, Ωhat q →+ K.X q)
    (split : ∀ q x, r q (i q x) = x)
    (hi : ∀ q x, i (q+1) (K.d q (q+1) x) = jointDifferential D d q (i q x))
    (hr : ∀ q y, r (q+1) (jointDifferential D d q y) = K.d q (q+1) (r q y))
    (ha : ∀ a : pdCompletion D, family 0 (i 0 (f.f 0 a)) = jointZeroInclusion D d a) :
    QuasiIso f := by
  have closed (q : ℕ) (x : K.X q) (hx : K.d q (q+1) x = 0) :
      jointDifferential D d q (i q x) = 0 := by rw [← hi, hx, map_zero]
  constructor
  intro q
  cases q with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine ⟨(ShortComplex.moduleCat_exact_iff _).2 ?_, (ModuleCat.mono_iff_injective _).2 ?_⟩
      · intro x hx
        obtain ⟨a, ha', _⟩ := joint_zero_cycle D d _ (closed 0 x hx)
        exact ⟨a, Function.LeftInverse.injective (split 0)
          ((family 0).injective ((ha a).trans ha'))⟩
      · intro a b h
        have e := (ha a).symm.trans ((congrArg (fun x => family 0 (i 0 x)) h).trans (ha b))
        exact (jointZeroConstant_inclusion D d a).symm.trans
          ((congrArg (jointZeroConstant D d) e).trans (jointZeroConstant_inclusion D d b))
    · rfl
    · rfl
    · exact K.shape _ _ (by decide)
  | succ q =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
    refine (K.exactAt_iff' q (q+1) (q+2) (by simp) (by simp)).2
      ((ShortComplex.moduleCat_exact_iff _).2 ?_)
    intro x hx
    refine ⟨r q (jointHomotopy D d q (i (q+1) x)), ?_⟩
    exact (hr q _).symm.trans ((congrArg (r (q+1))
      (joint_cycle_boundary D d q _ (closed (q+1) x hx))).trans (split (q+1) x))

end Masullo.ADII.Affine.ClassicalCech.Column
