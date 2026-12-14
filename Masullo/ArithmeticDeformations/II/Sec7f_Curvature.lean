module

public import Masullo.ArithmeticDeformations.II.Sec7f_Connection
public import Masullo.ArithmeticDeformations.II.Sec7f_DerivationLimit
public import Masullo.ArithmeticDeformations.II.Sec7f_LastDerivation

/-!
# Curvature of a divided power derivation

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
The partial derivation in the last copy of `A` satisfies the divided power
chain rule. To check that the vertical differential squares to zero, we show
that curvature satisfies this rule as well. Antisymmetry cancels the product
cross terms, and alternation kills the square of a one-form over any base.

On the ordinary Čech envelope we can therefore test vanishing at the vertices,
even when the connection takes values in forms over the factorial completion.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech
namespace Connection

open Crystalline KaehlerDifferential
open exteriorPower (oneEquiv ιMulti)
open scoped TensorProduct

section Wedge

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
local notation "Ω²" => (⋀[A]^2 (Ω[A⁄ℤ]))

/-- Extend the wedge of one-forms to coefficients in `C`. Fixing the second
argument first matches the order of factors in `d_tmul`. -/
private def wedge : C ⊗[A] Ω[A⁄ℤ] →ₗ[C] C ⊗[A] Ω[A⁄ℤ] →ₗ[C] C ⊗[A] Ω² :=
  (LinearMap.liftBaseChange C (LinearMap.baseChangeHom A C _ _ ∘ₗ
    (leftWedge 1).flip ∘ₗ (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap)).flip

private theorem wedge_tmul (u : C ⊗[A] Ω[A⁄ℤ]) (y : C) (η : Ω[A⁄ℤ]) :
    wedge u (y ⊗ₜ[A] η) =
      y • ((leftWedge 1).flip ((oneEquiv A Ω[A⁄ℤ]).symm η)).baseChange C u :=
  rfl

private theorem wedge_pure (x y : C) (ξ η : Ω[A⁄ℤ]) :
    wedge (x ⊗ₜ[A] ξ) (y ⊗ₜ[A] η) =
      (y * x) ⊗ₜ[A] leftWedge 1 ξ (ιMulti A 1 (fun _ => η)) := by
  rw [wedge_tmul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    LinearMap.flip_apply, exteriorPower.oneEquiv_symm_apply]

private theorem wedge_swap_add (u v : C ⊗[A] Ω[A⁄ℤ]) :
    wedge u v + wedge v u = 0 := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [LinearMap.map_add₂, map_add, add_add_add_comm, ha, hb, add_zero]
  | tmul x ξ =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, LinearMap.map_add₂, add_add_add_comm, ha, hb, add_zero]
    | tmul y η =>
      rw [wedge_pure, wedge_pure, mul_comm y x, ← TensorProduct.tmul_add]
      suffices h : leftWedge 1 ξ (ιMulti A 1 fun _ => η) +
          leftWedge 1 η (ιMulti A 1 fun _ => ξ) = 0 by rw [h, TensorProduct.tmul_zero]
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_zero, leftWedge_coe, leftWedge_coe,
        coe_ιMulti_one, coe_ιMulti_one, ExteriorAlgebra.ι_add_mul_swap]

private theorem wedge_self (u : C ⊗[A] Ω[A⁄ℤ]) : wedge u u = 0 := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [LinearMap.map_add₂, map_add, map_add, ha, hb, zero_add, add_zero, wedge_swap_add]
  | tmul x ξ =>
    rw [wedge_pure]
    suffices h : leftWedge 1 ξ (ιMulti A 1 fun _ => ξ) = 0 by rw [h, TensorProduct.tmul_zero]
    apply Subtype.ext
    rw [Submodule.coe_zero, leftWedge_coe, coe_ιMulti_one, ExteriorAlgebra.ι_sq_zero]

variable (c : Connection A C)

/-- The degree-one differential with input written in Kähler differentials. -/
private def dOne : C ⊗[A] Ω[A⁄ℤ] →ₗ[ℤ] C ⊗[A] Ω² :=
  c.d 1 ∘ₗ ((oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap.baseChange C).restrictScalars ℤ

private theorem dOne_tmul (y : C) (η : Ω[A⁄ℤ]) :
    c.dOne (y ⊗ₜ[A] η) =
      ((leftWedge 1).flip ((oneEquiv A Ω[A⁄ℤ]).symm η)).baseChange C (c.toLinearMap y) +
        y ⊗ₜ[A] deRhamDifferential (A := ℤ) 1 ((oneEquiv A Ω[A⁄ℤ]).symm η) :=
  c.d_tmul 1 y _

private theorem curvature_eq_dOne (x : C) :
    c.curvature x = c.dOne (c.toLinearMap x) :=
  c.curvature_apply x

/-- For a derivation on the coefficients the extra term in the Leibniz rule
on one-forms is the wedge with the derivative of the multiplier. -/
private theorem dOne_smul
    (h : ∀ x y : C, c.toLinearMap (x * y) = x • c.toLinearMap y + y • c.toLinearMap x)
    (x : C) (u : C ⊗[A] Ω[A⁄ℤ]) :
    c.dOne (x • u) = x • c.dOne u + wedge (c.toLinearMap x) u := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [smul_add, map_add, ha, hb, map_add, smul_add, map_add, add_add_add_comm]
  | tmul y η =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, dOne_tmul, h, map_add, map_smul, map_smul,
      dOne_tmul, smul_add, TensorProduct.smul_tmul', smul_eq_mul, wedge_tmul, add_right_comm]

end Wedge

section Coefficients

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C] (c : Connection A C)

/-- Curvature satisfies the product rule when the connection is a derivation.
The two cross terms cancel by antisymmetry. -/
theorem curvature_mul
    (h : ∀ x y : C, c.toLinearMap (x * y) = x • c.toLinearMap y + y • c.toLinearMap x)
    (x y : C) : c.curvature (x * y) = x • c.curvature y + y • c.curvature x := by
  rw [curvature_eq_dOne, h, map_add, dOne_smul c h, dOne_smul c h, add_add_add_comm,
    wedge_swap_add, add_zero, curvature_eq_dOne, curvature_eq_dOne]

end Coefficients

/-- A horizontal coefficient has zero curvature. -/
theorem curvature_eq_zero_of_horizontal {A M : Type} [CommRing A] [AddCommGroup M]
    [Module A M] (c : Connection A M) {x : M} (hx : c.toLinearMap x = 0) :
    c.curvature x = 0 := by
  rw [curvature_apply, hx, map_zero, map_zero]

section DividedPowers

variable {A : Type} [CommRing A] {C : DividedPowerRing.{0}} [Algebra A C]
  (c : Connection A C)
  (δ : DividedPowerDerivation ℤ C (algebraMap ℤ C) (C ⊗[A] Ω[A⁄ℤ]))

section

private theorem pd_leibniz (h : ∀ x, c.toLinearMap x = δ x) (x y : C) :
    c.toLinearMap (x * y) = x • c.toLinearMap y + y • c.toLinearMap x := by
  rw [h, δ.leibniz, h, h]

end

/-- The distinguished copy of `A` has zero curvature, since curvature is
`A`-linear and the derivative kills the unit. -/
theorem curvature_algebraMap (h : ∀ x, c.toLinearMap x = δ x) (a : A) :
    c.curvature (algebraMap A C a) = 0 := by
  have h1 : c.toLinearMap 1 = 0 := (h 1).trans δ.toDerivation.map_one_eq_zero
  rw [Algebra.algebraMap_eq_smul_one, map_smul, c.curvature_eq_zero_of_horizontal h1, smul_zero]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Differentiating the divided
power rule again yields the same rule for curvature. The additional term
contains the wedge of the derivative of `x` with itself. -/
theorem curvature_map_dpow (h : ∀ x, c.toLinearMap x = δ x)
    (k : ℕ) (hk : 0 < k) (x : C) (hx : x ∈ C.ideal) :
    c.curvature (C.dividedPowers.dpow k x) =
      C.dividedPowers.dpow (k - 1) x • c.curvature x := by
  by_cases h1 : k = 1
  · rw [h1, C.dividedPowers.dpow_one hx, Nat.sub_self, C.dividedPowers.dpow_zero hx, one_smul]
  have hk' : 0 < k - 1 := Nat.sub_pos_of_lt (lt_of_le_of_ne hk (Ne.symm h1))
  rw [curvature_eq_dOne, h, δ.map_dpow k hk x hx, dOne_smul c (c.pd_leibniz δ h),
    h, δ.map_dpow _ hk' x hx, LinearMap.map_smul₂, wedge_self, smul_zero, add_zero,
    curvature_eq_dOne, h]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The curvature of a connection
given by a PD derivation is a PD derivation into coefficient-valued two-forms,
with the action of `C` through the first tensor factor. -/
def curvaturePDDerivation (h : ∀ x, c.toLinearMap x = δ x) :
    DividedPowerDerivation ℤ C (algebraMap ℤ C) (C ⊗[A] (⋀[A]^2 Ω[A⁄ℤ])) where
  toDerivation := Derivation.mk' (c.curvature.restrictScalars ℤ)
    (c.curvature_mul (c.pd_leibniz δ h))
  map_ringHom' n := c.curvature_eq_zero_of_horizontal ((h _).trans (δ.map_ringHom n))
  map_dpow' := c.curvature_map_dpow δ h

@[simp] theorem curvaturePDDerivation_apply (h : ∀ x, c.toLinearMap x = δ x) (x : C) :
    c.curvaturePDDerivation δ h x = c.curvature x := by rfl

end DividedPowers

section Envelope

open CategoryTheory

variable {A : smoothRings.FullSubcategory} {k : ℕ}
local notation "E" => DividedPowerEnvelope.object (envelope A k)
local notation "T" => pdCompletion (DividedPowerEnvelope.object (envelope A k))

section Restriction

/-- Restrict a PD derivation along a PD map, with scalars acting through that map. -/
private def restrictPD {B C : DividedPowerRing.{0}} {M : Type} [AddCommGroup M] [Module C M]
    (f : B ⟶ C) (δ : DividedPowerDerivation ℤ C (algebraMap ℤ C) M) :
    letI := Module.compHom M f.toRingHom
    DividedPowerDerivation ℤ B (algebraMap ℤ B) M :=
  letI := f.toRingHom.toAlgebra
  letI := Module.compHom M f.toRingHom
  letI : IsScalarTower B C M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let d := Derivation.compAlgebraMap B δ.toDerivation
  { toDerivation := d
    map_ringHom' := d.map_algebraMap
    map_dpow' k hk x hx := by
      have hf : f.toRingHom x ∈ C.ideal := f.ideal_comp (Ideal.mem_map_of_mem _ hx)
      change δ (f.toRingHom (B.dividedPowers.dpow k x)) =
        f.toRingHom (B.dividedPowers.dpow (k - 1) x) • δ (f.toRingHom x)
      rw [f.isDPMorphism.map_dpow hx, f.isDPMorphism.map_dpow hx, δ.map_dpow k hk _ hf] }

private theorem zero_on_envelope {M : Type} [AddCommGroup M] [Module T M]
    (δ : DividedPowerDerivation ℤ T (algebraMap ℤ T) M)
    (h : ∀ i a, δ (toPDCompletion E (vertex A i a)) = 0) (x : E) :
    δ (toPDCompletion E x) = 0 := by
  let _ := Module.compHom M (toPDCompletion E).toRingHom
  have h0 : restrictPD (toPDCompletion E) δ = 0 :=
    PDVertical.vertexDerivation_ext (A := A) (n := k) h
  exact congrArg (fun D : DividedPowerDerivation ℤ E (algebraMap ℤ E) M => D x) h0

end Restriction

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Curvature vanishes on the image
of the ordinary envelope if the last vertex acts as the base and all earlier
vertices are horizontal. Restrict the curvature derivation to the envelope
and test it on the vertices. -/
theorem curvature_toPDCompletion [Algebra A.obj T] (c : Connection A.obj T)
    (δ : DividedPowerDerivation ℤ T (algebraMap ℤ T) (T ⊗[A.obj] Ω[A.obj⁄ℤ]))
    (h : ∀ x, c.toLinearMap x = δ x)
    (hlast : ∀ a, toPDCompletion E (vertex A (Fin.last k) a) = algebraMap A.obj T a)
    (hold : ∀ i : Fin (k + 1), i ≠ Fin.last k → ∀ a,
      c.toLinearMap (toPDCompletion E (vertex A i a)) = 0)
    (x : E) : c.curvature (toPDCompletion E x) = 0 := by
  rw [← c.curvaturePDDerivation_apply δ h]
  refine zero_on_envelope _ (fun i a => ?_) x
  rw [curvaturePDDerivation_apply]
  by_cases hi : i = Fin.last k
  · rw [hi, hlast, c.curvature_algebraMap δ h]
  · exact c.curvature_eq_zero_of_horizontal (hold i hi a)

open PDVertical

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The extension of a derivation
in the last factor kills the earlier vertices. Its curvature therefore vanishes
on the image of the ordinary envelope. -/
theorem curvature_limitDerivation_toPDCompletion [Algebra A.obj T] (c : Connection A.obj T)
    [Module.Finite T (T ⊗[A.obj] Ω[A.obj⁄ℤ])]
    [Module.Projective T (T ⊗[A.obj] Ω[A.obj⁄ℤ])]
    (hlast : ∀ a, toPDCompletion E (vertex A (Fin.last k) a) = algebraMap A.obj T a) :
    letI := Module.compHom (T ⊗[A.obj] Ω[A.obj⁄ℤ]) (toPDCompletion E).toRingHom
    ∀ (d : letI := Module.compHom (T ⊗[A.obj] Ω[A.obj⁄ℤ]) (vertex A (Fin.last k))
           Derivation ℤ A.obj (T ⊗[A.obj] Ω[A.obj⁄ℤ])),
      (∀ x, c.toLinearMap x = limitDerivation E (lastDerivation A k d) x) →
        ∀ x : E, c.curvature (toPDCompletion E x) = 0 := by
  let _ := Module.compHom (T ⊗[A.obj] Ω[A.obj⁄ℤ]) (toPDCompletion E).toRingHom
  intro d h
  refine c.curvature_toPDCompletion (limitPDDerivation E (lastDerivation A k d)) h hlast ?_
  intro i hi a
  rw [h, limitDerivation_of, lastDerivation_vertex_ne_last A k d i hi]

end Envelope

end Connection
end Masullo.ADII.Affine.ClassicalCech
