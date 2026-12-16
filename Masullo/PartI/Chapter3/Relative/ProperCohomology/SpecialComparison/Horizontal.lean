module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Along
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Free

/-! Substitution out of the PD polynomial contraction and descent of
constants and primitives through a horizontal retraction. -/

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

variable {H : DividedPowerRing.{0}} {N : Type} [AddCommGroup N] [Module (pdCompletion H) N]
  [Module.Finite (pdCompletion H) N] [Module.Projective (pdCompletion H) N]

/-- The projection preserves derivatives. On variables this is the
Kähler prescription. The PD rule handles all divided monomials. -/
theorem from_free (r : T ⟶ pdCompletion H) (cr : FactorialContinuous r)
    (δ : DividedPowerDerivation ℤ (pdCompletion H) (algebraMap ℤ _) N)
    (cδ : ModuleContinuous H H δ)
    (hc : ∀ a : pdCompletion D, δ (r (coeff a)) = 0) :
    ∃ u : ΩT →ₛₗ[r.toRingHom] N, ∀ x, u (freeD D m x) = δ (r x) := by
  obtain ⟨u,hu⟩ := oneFormAlong (L := ℤ) (A := P) r.toRingHom δ.toDerivation
    (fun l => (congrArg δ.toDerivation (RingHom.congr_fun (RingHom.ext_int
      (r.toRingHom.comp ((algebraMap P T).comp (algebraMap ℤ P))) (algebraMap ℤ _)) l)).trans
      (δ.toDerivation.map_algebraMap l))
  refine ⟨u, fun x => continuous_semilinear_compare (projection_zero_of_continuous cr)
    u (freeD_continuous D m) cδ ?_ x⟩
  intro y
  refine Presentation.compare_on_polynomials D m (M := ΩT) (N := N)
    (toPDCompletion W) r u (freeD D m) δ ?_ ?_ y
  · intro a
    have he : toPDCompletion W (algebraMap D B a) = coeff (toPDCompletion D a) :=
      (completedJointInclusion_of D m a).symm.trans (coeff_eq D m _).symm
    erw [he, freeD_coeff, map_zero]
    exact (hc _).symm
  · intro i
    have he : toPDCompletion W (PDPoly.X D m i) = algebraMap P T (MvPolynomial.X i) :=
      (polynomialConnectionAlgebra_X D m i).symm
    have hd : freeD D m (algebraMap P T (MvPolynomial.X i)) =
        (1 : T) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X i) :=
      polynomialConnection_algebraMap D m _
    erw [he, hd]
    exact hu _

section Descent
open Connection
variable {L A C : Type} [CommRing L] [CommRing A] [Algebra L A] [CommRing C] [Algebra A C]
local notation "ΩC" => (C ⊗[A] Ω[A⁄L])
local notation:max "formsC" q:arg => (C ⊗[A] (⋀[A]^q Ω[A⁄L]))

/-- Pointwise transfer of the two Poincaré identities. Only the derivatives
of coefficients need to be intertwined by the maps of one-forms. -/
theorem descend_free (c : Connection L A C)
    (hc : ∀ x y, c.toLinearMap (x*y) = x • c.toLinearMap y + y • c.toLinearMap x)
    (hf : c.IsFlat) (v : pdCompletion D → C)
    (i : C →+* T) (r : T →+* C) (hi : Function.LeftInverse r i)
    (hv : ∀ a, i (v a) = coeff a)
    (u : ΩC →ₛₗ[i] ΩT) (w : ΩT →ₛₗ[r] ΩC)
    (hu : ∀ x, u (c.toLinearMap x) = freeD D m (i x))
    (hw : ∀ x, w (freeD D m x) = c.toLinearMap (r x)) :
    (∀ x : formsC 0, c.d 0 x = 0 →
      ∃ a, v a ⊗ₜ[A] exteriorPower.unitDegZero A Ω[A⁄L] = x) ∧
    ∀ q (x : formsC (q+1)), c.d (q+1) x = 0 → ∃ y, c.d q y = x := by
  have hs (q : ℕ) : Function.LeftInverse (formSubstitution w q) (formSubstitution u q) := by
    apply formSubstitution_leftInverse_of_one_tmul_D hi
    intro a
    have h1 : c.toLinearMap 1 = 0 := by
      have h := hc 1 1
      rw [one_mul, one_smul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have h : c.toLinearMap (algebraMap A C a) = (1 : C) ⊗ₜ[A] KaehlerDifferential.D L A a := by
      rw [Algebra.algebraMap_eq_smul_one, c.leibniz, h1, smul_zero, zero_add]
    rw [← h, hu, hw, hi _]
  have closed (q : ℕ) (x : formsC q) (hx : c.d q x = 0) :
      (free D m).d q (formSubstitution u q x) = 0 := by
    refine (formSubstitution_d u c (free D m) hc (polynomialConnection_mul D m)
      (free_flat D m) hu q x).symm.trans ?_
    rw [hx, _root_.map_zero]
  constructor
  · intro x hx
    obtain ⟨a,ha⟩ := free_constants D m _ (closed _ x hx)
    refine ⟨a, (hs 0).injective ?_⟩
    rw [formSubstitution_tmul_unitDegZero, hv]
    exact ha
  · intro q x hx
    obtain ⟨y,hy⟩ := free_primitive D m q _ (closed _ x hx)
    refine ⟨formSubstitution w q y, ?_⟩
    refine (formSubstitution_d w (free D m) c (polynomialConnection_mul D m) hc hf hw q y).symm.trans ?_
    rw [hy]
    exact hs (q+1) x

end Descent

end Masullo.ADII.Scholze.SpecialComparison
