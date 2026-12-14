module

public import Masullo.ArithmeticDeformations.II.Sec7f_ColumnSplit
public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialDerivation
public import Masullo.ArithmeticDeformations.II.Sec7f_FlatSlots

/-!
# The differential of the projection from the polynomial column

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–920).

The relative PD differential and the last-slot differential agree under
`fromPolynomialD` on the old coefficients and on the variables. The joint
divided-power rule and Leibniz give agreement on every divided monomial.
Continuity then gives agreement on the entire factorial completion.

The projection and its differential make sense for any `π`. The source
uses `jointCompletionAlgebra` and the target uses the last copy via `star`.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline PDPoly PDVertical
open scoped TensorProduct

section Semilinear

variable {R S M N ι : Type} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N] (σ : R →+* S) (b : Module.Basis ι R M) (v : ι → N)

/-- Extend prescribed values on a basis using restriction of scalars along `σ`. -/
private def semilinearOfBasis : M →ₛₗ[σ] N :=
  letI := Module.compHom N σ
  let f := b.constr R v
  { toFun := f
    map_add' := f.map_add
    map_smul' := f.map_smul }

private theorem semilinearOfBasis_apply (i : ι) :
    semilinearOfBasis σ b v (b i) = v i := by
  let _ := Module.compHom N σ
  exact b.constr_basis R v i

end Semilinear

section Polynomials

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "B" => PDPoly D d
local notation "P" => polynomialPD D d

/-- Expand in the divided monomial basis. It suffices to check positive
joint powers of the variables, coefficients, sums and products. -/
private theorem polynomial_induction (p : B → Prop)
    (hc : ∀ a : D, p (algebraMap D B a))
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hmul : ∀ x y, p x → p y → p (x * y))
    (hγ : ∀ i k, p ((P).dividedPowers.dpow (k + 1) (X D d i))) (x : B) : p x := by
  have h0 : p 0 := by simpa only [map_zero] using hc 0
  have h1 : p 1 := by simpa only [map_one] using hc 1
  rw [← (basis D d).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_induction _ p hadd h0 fun α _ ↦ ?_
  rw [Algebra.smul_def, basis_apply]
  refine hmul _ _ (hc _) (Finset.prod_induction _ p hmul h1 fun i _ ↦ ?_)
  rw [← polynomial_dpow_X]
  cases α i with
  | zero => rwa [(P).dividedPowers.dpow_zero (polynomial_X_mem D d i)]
  | succ k => exact hγ i k

/-- Two derivations related on coefficients and coordinates by a semilinear
map are related on the entire image of the joint PD polynomial ring. -/
private theorem compare_on_polynomials {S U : DividedPowerRing.{0}}
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module U N]
    (ι : P ⟶ S) (r : S ⟶ U) (u : M →ₛₗ[r.toRingHom] N)
    (f : DividedPowerDerivation ℤ S (algebraMap ℤ S) M)
    (g : DividedPowerDerivation ℤ U (algebraMap ℤ U) N)
    (hc : ∀ a : D, u (f (ι.toRingHom (algebraMap D B a))) =
      g (r.toRingHom (ι.toRingHom (algebraMap D B a))))
    (hX : ∀ i, u (f (ι.toRingHom (X D d i))) = g (r.toRingHom (ι.toRingHom (X D d i))))
    (x : B) : u (f (ι.toRingHom x)) = g (r.toRingHom (ι.toRingHom x)) := by
  refine polynomial_induction D d
    (fun y ↦ u (f (ι.toRingHom y)) = g (r.toRingHom (ι.toRingHom y))) hc ?_ ?_ ?_ x
  · intro a b ha hb
    erw [ι.toRingHom.map_add a b, f.map_add, u.map_add, ha, hb, map_add, g.map_add]
  · intro a b ha hb
    erw [ι.toRingHom.map_mul a b, f.leibniz, u.map_add, map_smulₛₗ, map_smulₛₗ, ha, hb,
      map_mul, g.leibniz]
  · intro i k
    have hi := polynomial_X_mem D d i
    have hs := ι.ideal_comp (Ideal.mem_map_of_mem _ hi)
    have hu := r.ideal_comp (Ideal.mem_map_of_mem _ hs)
    rw [ι.isDPMorphism.map_dpow hi, f.map_dpow _ (Nat.succ_pos k) _ hs,
      map_smulₛₗ, hX, r.isDPMorphism.map_dpow hs, r.isDPMorphism.map_dpow hs,
      g.map_dpow _ (Nat.succ_pos k) _ hu]

end Polynomials

section Continuity

/-- Write continuity of a PD morphism in terms of the projection kernels. -/
private theorem projection_zero_of_continuous {P Q : DividedPowerRing.{0}}
    {φ : pdCompletion P ⟶ pdCompletion Q} (h : FactorialContinuous φ) (n : ℕ) :
    ∃ m, ∀ z, pdProjection P m z = 0 → pdProjection Q n (φ.toRingHom z) = 0 := by
  obtain ⟨m, hm⟩ := h n
  refine ⟨m, fun z hz ↦ ?_⟩
  rw [← map_zero (pdProjection Q n), ← map_zero φ.toRingHom,
    pdProjection_apply, pdProjection_apply]
  apply hm
  rw [← pdProjection_apply, ← pdProjection_apply, hz, map_zero]

end Continuity

section Projection

open KaehlerDifferential

local notation "SmoothZ" => smoothRings.FullSubcategory
variable (A : SmoothZ) (n : ℕ) {d : ℕ} (π : MvPolynomial (Fin d) ℤ →+* A.obj)

local notation "D" => DividedPowerEnvelope.object (envelope A n)
local notation "E" => DividedPowerEnvelope.object (envelope A (n+1))
local notation "B" => PDPoly D d
local notation "P" => polynomialPD D d
local notation "T" => pdCompletion P
local notation "V" => pdCompletion E
local notation "ΩT" => (T ⊗[B] dividedPowerDifferentials (A := D) (gamma D d))
local notation "ΩV" => (V ⊗[A.obj] Ω[A.obj⁄ℤ])

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The map of completed relative
PD one-forms over the projection to the smooth column. Each coordinate
differential maps to the last-slot derivative of the projected coordinate. -/
def fromPolynomialD :
    letI : Algebra B T := jointCompletionAlgebra D d
    letI : Algebra A.obj V := (star A (n+1)).toAlgebra
    ΩT →ₛₗ[(fromPolynomial A n π).toRingHom] ΩV :=
  letI : Algebra B T := jointCompletionAlgebra D d
  letI : Algebra A.obj V := (star A (n+1)).toAlgebra
  semilinearOfBasis (M := ΩT) (N := ΩV) (fromPolynomial A n π).toRingHom
    (completedPolynomialDifferentialBasis D d)
    (fun i ↦ slotPDDerivation A (n+1) (fromPolynomial A n π (toPDCompletion P (X D d i))))

/-- The value on the extended basis of relative PD differentials. -/
theorem fromPolynomialD_basis (i : Fin d) :
    fromPolynomialD A n π (completedPolynomialDifferentialBasis D d i) =
      slotPDDerivation A (n+1) (fromPolynomial A n π (toPDCompletion P (X D d i))) := by
  let : Algebra B T := jointCompletionAlgebra D d
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  exact semilinearOfBasis_apply (M := ΩT) (N := ΩV) (fromPolynomial A n π).toRingHom
    (completedPolynomialDifferentialBasis D d)
    (fun j ↦ slotPDDerivation A (n+1) (fromPolynomial A n π (toPDCompletion P (X D d j)))) i

/-- The projection on old polynomial coefficients factors through the completed old slot. -/
private theorem fromPolynomial_of_coeff (a : D) :
    fromPolynomial A n π (toPDCompletion P (algebraMap D B a)) =
      oldSlot A n (toPDCompletion D a) := by
  have h : Series.completedCoeff D d (toPDCompletion D a) =
      toPDCompletion P (algebraMap D B a) :=
    (liftPD_apply_of (polynomialCoeff D d ≫ toPDCompletion P) a).trans
      (congrArg (toPDCompletion P).toRingHom (polynomialCoeff_apply D d a))
  rw [← h, fromPolynomial_coeff]

/-- The comparison on the canonical image of the ordinary PD polynomial ring. -/
private theorem fromPolynomialD_of (x : B) :
    fromPolynomialD A n π (completedPolynomialDerivation D d (toPDCompletion P x)) =
      slotPDDerivation A (n+1) (fromPolynomial A n π (toPDCompletion P x)) := by
  let : Algebra B T := jointCompletionAlgebra D d
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  refine compare_on_polynomials D d (M := ΩT) (N := ΩV) (toPDCompletion P)
    (fromPolynomial A n π) (fromPolynomialD A n π) (completedPolynomialDerivation D d)
    (slotPDDerivation A (n+1)) ?_ ?_ x
  · intro a
    erw [completedPolynomialDerivation_coeff, map_zero, fromPolynomial_of_coeff]
    exact (slotConnection_oldSlot A n (toPDCompletion D a)).symm
  · intro i
    erw [completedPolynomialDerivation_X]
    exact fromPolynomialD_basis A n π i

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Projection from the joint
factorial completion commutes with the relative PD differential on every
element, with the distinguished copy acting on the target one-forms. -/
theorem fromPolynomialD_completedPolynomialDerivation (x : T) :
    fromPolynomialD A n π (completedPolynomialDerivation D d x) =
      slotPDDerivation A (n+1) (fromPolynomial A n π x) := by
  let : Algebra B T := jointCompletionAlgebra D d
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  have : Algebra.Smooth ℤ A.obj := A.property
  exact continuous_semilinear_compare (M := ΩT) (N := ΩV)
    (projection_zero_of_continuous (fromPolynomial_continuous A n π)) (fromPolynomialD A n π)
    (completedPolynomialDerivation_continuous D d) (slotConnection_continuous A (n+1))
    (fromPolynomialD_of A n π) x

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The projection sends the
polynomial coordinate to the distinguished value minus the first old value. -/
theorem fromPolynomial_X (i : Fin d) :
    fromPolynomial A n π (toPDCompletion P (X D d i)) =
      toPDCompletion E (vertex A (Fin.last (n+1)) (π (MvPolynomial.X i))) -
        toPDCompletion E (vertex A (0 : Fin (n+1)).castSucc (π (MvPolynomial.X i))) := by
  let e := completedPolynomialColumnEquiv A n π (vertex_eq_tensorInclusion A)
  let M := (mixedEnvelope A n π).object
  have he : e.symm (toPDCompletion P (X D d i)) = toPDCompletion M (difference A n π i) :=
    e.symm_apply_eq.mpr
      (completedPolynomialColumnEquiv_difference A n π (vertex_eq_tensorInclusion A) i).symm
  have hv (j : Fin (n+2)) (a : A.obj) :
      toPDCompletion E (tensorVertex A j a) = toPDCompletion E (vertex A j a) :=
    congrArg (toPDCompletion E).toRingHom
      (RingHom.congr_fun (vertex_eq_tensorInclusion A (n+1) j) a).symm
  change completedProjection A n π (e.symm (toPDCompletion P (X D d i))) = _
  rw [he, difference]
  erw [(toPDCompletion M).toRingHom.map_sub, (completedProjection A n π).toRingHom.map_sub,
    completedProjection_presentationVertex, completedProjection_old, hv, hv]

/-- Only the distinguished term of the projected difference contributes to
the derivative, giving the differential of the chosen element of `A`. -/
theorem fromPolynomialD_basis_eq_tmul (i : Fin d) :
    letI : Algebra A.obj V := (star A (n+1)).toAlgebra
    fromPolynomialD A n π (completedPolynomialDifferentialBasis D d i) =
      (1 : V) ⊗ₜ[A.obj] KaehlerDifferential.D ℤ A.obj (π (MvPolynomial.X i)) := by
  let : Algebra A.obj V := (star A (n+1)).toAlgebra
  rw [fromPolynomialD_basis, fromPolynomial_X, map_sub, slotPDDerivation_vertex,
    ite_eq_left rfl, slotPDDerivation_vertex, ite_eq_right (Fin.castSucc_ne_last _), sub_zero]

end Projection

end Masullo.ADII.Affine.ClassicalCech.Column
