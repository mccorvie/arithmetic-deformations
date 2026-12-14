module

public import Masullo.ArithmeticDeformations.II.Sec7f_Connection
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange

/-!
# Relative forms in the distinguished column

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
In the column `W^{a,•}`, write `C` for the coefficient ring with the action of
the distinguished copy of `A`. Its partial derivation takes values in
`C ⊗[A] Ω[A⁄ℤ]`. Taking exterior powers over `C` lets us wedge such one-forms
without choosing a map between the distinguished copies of the presenting rings.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.Connection

open scoped TensorProduct
open KaehlerDifferential
open exteriorPower (ιMulti)
open Crystalline (leftWedge)

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]

local notation "V" q:arg => (C ⊗[A] (⋀[A]^q Ω[A⁄ℤ]))

variable (A C) in
/-- Paper: Proposition 7.2.2, p. 15. Identify the degree-`q` column term
with the exterior power over `C` of the extended module of one-forms. -/
@[expose] def formsBaseChange (q : ℕ) : V q ≃ₗ[C] ⋀[C]^q (C ⊗[A] Ω[A⁄ℤ]) :=
  exteriorPower.baseChangeEquiv A Ω[A⁄ℤ] C q

/-- Each factor in a decomposable form acquires coefficient one. -/
@[simp] theorem formsBaseChange_tmul_ιMulti (q : ℕ) (r : C) (η : Fin q → Ω[A⁄ℤ]) :
    formsBaseChange A C q (r ⊗ₜ[A] ιMulti A q η) =
      r • ιMulti C q (fun i => 1 ⊗ₜ[A] η i) :=
  exteriorPower.baseChangeEquiv_tmul_ιMulti r η

/-- The inverse collects all coefficients into a single product in `C`. -/
@[simp] theorem formsBaseChange_symm_ιMulti_tmul (q : ℕ) (r : Fin q → C) (η : Fin q → Ω[A⁄ℤ]) :
    (formsBaseChange A C q).symm (ιMulti C q fun i => r i ⊗ₜ[A] η i) =
      (∏ i, r i) ⊗ₜ[A] ιMulti A q η :=
  exteriorPower.baseChangeEquiv_symm_ιMulti_tmul r η

/-- Left multiplication by a relative one-form. For fixed `ω`, first extend
`η ↦ η ∧ ω` to `C`, then extend in `ω` and restore the argument order. -/
def relativeLeftWedge (q : ℕ) :
    C ⊗[A] Ω[A⁄ℤ] →ₗ[C] V q →ₗ[C] V (q+1) :=
  (((LinearMap.baseChangeHom A C _ _).comp (leftWedge q).flip).liftBaseChange C).flip

/-- With a simple tensor on the right, apply the base change of right
multiplication by its form factor to the relative one-form. -/
theorem relativeLeftWedge_tmul (q : ℕ) (ξ : C ⊗[A] Ω[A⁄ℤ]) (s : C) (ω : ⋀[A]^q Ω[A⁄ℤ]) :
    relativeLeftWedge q ξ (s ⊗ₜ[A] ω) = s • ((leftWedge q).flip ω).baseChange C ξ := by
  rfl

/-- On simple tensors the coefficients multiply and the one-form goes first. -/
@[simp] theorem relativeLeftWedge_tmul_tmul (q : ℕ) (r s : C) (η : Ω[A⁄ℤ]) (ω : ⋀[A]^q Ω[A⁄ℤ]) :
    relativeLeftWedge q (r ⊗ₜ[A] η) (s ⊗ₜ[A] ω) = (r * s) ⊗ₜ[A] leftWedge q η ω := by
  rw [relativeLeftWedge_tmul, LinearMap.baseChange_tmul, LinearMap.flip_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_comm]

/-- Under exterior base change, the relative wedge is ordinary left exterior
multiplication over `C`. -/
theorem formsBaseChange_relativeLeftWedge (q : ℕ) (ξ : C ⊗[A] Ω[A⁄ℤ]) (z : V q) :
    formsBaseChange A C (q+1) (relativeLeftWedge q ξ z) =
      leftWedge q ξ (formsBaseChange A C q z) := by
  suffices h : (relativeLeftWedge q).compr₂ (formsBaseChange A C (q+1)).toLinearMap =
      (leftWedge q).compl₂ (formsBaseChange A C q).toLinearMap from
    LinearMap.congr_fun₂ h ξ z
  -- In each variable it suffices to evaluate on tensors with coefficient one.
  apply (LinearMap.liftBaseChangeEquiv C).symm.injective
  refine LinearMap.ext fun η => ?_
  apply (LinearMap.liftBaseChangeEquiv C).symm.injective
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A q Ω[A⁄ℤ]) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap, relativeLeftWedge_tmul_tmul,
    Crystalline.leftWedge_ιMulti, formsBaseChange_tmul_ιMulti, one_smul, mul_one]
  apply congrArg (ιMulti C (q+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Express the coefficient term of the column differential as a relative wedge. -/
theorem d_tmul_relative (c : Connection A C) (q : ℕ) (s : C) (ω : ⋀[A]^q Ω[A⁄ℤ]) :
    c.d q (s ⊗ₜ[A] ω) = relativeLeftWedge q (c.toLinearMap s) (1 ⊗ₜ[A] ω) +
      s ⊗ₜ[A] deRhamDifferential (A := ℤ) q ω := by
  rw [d_tmul, relativeLeftWedge_tmul, one_smul]
  rfl

/-- Paper: Proposition 7.2.2, p. 15. If the partial derivative satisfies Leibniz
on the coefficient ring, the differential in every degree satisfies the product
rule for scalars from that ring. -/
theorem d_smul_coeff (c : Connection A C)
    (h : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r)
    (q : ℕ) (r : C) (z : V q) :
    c.d q (r • z) = r • c.d q z + relativeLeftWedge q (c.toLinearMap r) z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [smul_add, map_add, hu, hv, map_add, map_add, smul_add, add_add_add_comm]
  | tmul s ω =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, d_tmul_relative, h, d_tmul_relative]
    simp only [relativeLeftWedge_tmul, one_smul]
    rw [map_add, map_smul, map_smul, smul_add, TensorProduct.smul_tmul', smul_eq_mul,
      add_right_comm]

/-- Paper: Proposition 7.2.2, p. 15. For a flat connection whose coefficient
derivative satisfies Leibniz, left multiplication by an exact relative one-form
anticommutes with the column differential. Apply the product rule twice to
`d²(r • z) = 0`. -/
theorem d_relativeLeftWedge_exact (c : Connection A C)
    (h : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r)
    (hc : c.IsFlat) (q : ℕ) (r : C) (z : V q) :
    c.d (q+1) (relativeLeftWedge q (c.toLinearMap r) z) =
      -relativeLeftWedge (q+1) (c.toLinearMap r) (c.d q z) := by
  have hdd (x : V q) : c.d (q+1) (c.d q x) = 0 := LinearMap.congr_fun (c.d_comp_d hc q) x
  have hz := hdd (r • z)
  rw [c.d_smul_coeff h, map_add, c.d_smul_coeff h, hdd, smul_zero, zero_add] at hz
  exact eq_neg_of_add_eq_zero_right hz

end Masullo.ADII.Affine.ClassicalCech.Connection
