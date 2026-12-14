module

public import Masullo.ArithmeticDeformations.II.Sec7f_FormSubstitution
public import Masullo.ArithmeticDeformations.II.Sec7f_RelativeForms
public import Masullo.ArithmeticDeformations.II.Sec7f_Connection

/-!
# ADII v1, Proposition 7.2.2, p. 15. Substitution and the column differential

In the distinguished column of `prop:classfun` (TeX lines 898–916), a substitution
on coefficients can send a distinguished variable to any target coefficient.
We prove the chain rule using the induced map of relative exterior powers.
Flatness on the target makes wedges of substituted exact forms closed.
-/

public section

namespace Masullo.ADII.Affine.ClassicalCech.Connection

open scoped TensorProduct
open KaehlerDifferential
open exteriorPower (ιMulti unitDegZero)
open ExteriorAlgebra (powMapₛₗ powMapₛₗ_coe)

local notation "Ω^[" R "," q "]" => (⋀[R]^q (Ω[R⁄ℤ]))

variable {A C B E : Type} [CommRing A] [CommRing C] [CommRing B] [CommRing E]
  [Algebra A C] [Algebra B E] {f : C →+* E}

/-- Substitution carries a relative left wedge to the wedge of the images.
In exterior coordinates this is multiplicativity of the exterior algebra map. -/
theorem formSubstitution_relativeLeftWedge (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ])
    (q : ℕ) (ξ : C ⊗[A] Ω[A⁄ℤ]) (z : C ⊗[A] Ω^[A,q]) :
    formSubstitution u (q+1) (relativeLeftWedge q ξ z) =
      relativeLeftWedge q (u ξ) (formSubstitution u q z) := by
  have hs (n : ℕ) (x : C ⊗[A] Ω^[A,n]) :
      formsBaseChange B E n (formSubstitution u n x) =
        powMapₛₗ n f u (formsBaseChange A C n x) :=
    baseChangeEquiv_formSubstitution u n x
  apply (formsBaseChange B E (q+1)).injective
  rw [hs, formsBaseChange_relativeLeftWedge, formsBaseChange_relativeLeftWedge, hs]
  apply Subtype.ext
  rw [powMapₛₗ_coe, Crystalline.leftWedge_coe, Crystalline.leftWedge_coe, powMapₛₗ_coe,
    map_mul, ExteriorAlgebra.mapₛₗ_ι]

section Generators

private theorem coeff_one_eq_zero (c : Connection A C)
    (h : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r) :
    c.toLinearMap 1 = 0 := by
  have h₁ := h 1 1
  rw [mul_one, one_smul] at h₁
  exact add_left_cancel (h₁.symm.trans (add_zero _).symm)

private theorem one_tmul_ιMulti_D_succ (q : ℕ) (a : Fin (q+1) → A) :
    (1 : C) ⊗ₜ[A] ιMulti A (q+1) (fun i => D ℤ A (a i)) =
      relativeLeftWedge q (1 ⊗ₜ[A] D ℤ A (a 0))
        (1 ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i.succ))) := by
  rw [relativeLeftWedge_tmul_tmul, one_mul, Crystalline.leftWedge_ιMulti]
  exact congrArg (fun v => (1 : C) ⊗ₜ[A] ιMulti A (q+1) v)
    (Fin.cons_self_tail (fun i => D ℤ A (a i))).symm

/-- The substituted empty wedge is closed. Each further exact factor
anticommutes with the target differential by flatness. -/
private theorem d_formSubstitution_one_tmul_ιMulti_D
    (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]) (c' : Connection B E)
    (hc' : ∀ r s : E, c'.toLinearMap (r * s) = r • c'.toLinearMap s + s • c'.toLinearMap r)
    (hflat : c'.IsFlat)
    (hu : ∀ a : A, u (1 ⊗ₜ[A] D ℤ A a) = c'.toLinearMap (f (algebraMap A C a)))
    (q : ℕ) (a : Fin q → A) :
    c'.d q (formSubstitution u q (1 ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i)))) = 0 := by
  induction q with
  | zero =>
    have he : ιMulti A 0 (fun i => D ℤ A (a i)) = unitDegZero A Ω[A⁄ℤ] :=
      congrArg (ιMulti A 0) (Subsingleton.elim _ _)
    rw [he, formSubstitution_tmul_unitDegZero, map_one, d_zero_tmul,
      coeff_one_eq_zero c' hc', map_zero]
  | succ q ih =>
    rw [one_tmul_ιMulti_D_succ, formSubstitution_relativeLeftWedge, hu,
      c'.d_relativeLeftWedge_exact hc' hflat, ih (fun i => a i.succ), map_zero, neg_zero]

end Generators

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A semilinear substitution
preserving the coefficient derivatives commutes with the column differential
in every degree. Only the target connection needs to be flat. -/
theorem formSubstitution_d (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ])
    (c : Connection A C) (c' : Connection B E)
    (hc : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r)
    (hc' : ∀ r s : E, c'.toLinearMap (r * s) = r • c'.toLinearMap s + s • c'.toLinearMap r)
    (hflat : c'.IsFlat) (hu : ∀ x, u (c.toLinearMap x) = c'.toLinearMap (f x))
    (q : ℕ) (z : C ⊗[A] Ω^[A,q]) :
    formSubstitution u (q+1) (c.d q z) = c'.d q (formSubstitution u q z) := by
  have hD (a : A) : u (1 ⊗ₜ[A] D ℤ A a) = c'.toLinearMap (f (algebraMap A C a)) := by
    rw [← hu, Algebra.algebraMap_eq_smul_one, c.leibniz, coeff_one_eq_zero c hc,
      smul_zero, zero_add]
  suffices h : (formSubstitution u (q+1)).toAddMonoidHom.toIntLinearMap ∘ₗ c.d q =
      c'.d q ∘ₗ (formSubstitution u q).toAddMonoidHom.toIntLinearMap from
    LinearMap.congr_fun h z
  refine ext_ιMulti_D fun x a => ?_
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
    LinearMap.toAddMonoidHom_coe]
  -- Separate the coefficient. The exact wedge is closed on both sides.
  have hx (ω : Ω^[A,q]) : x ⊗ₜ[A] ω = x • ((1 : C) ⊗ₜ[A] ω) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hx, c.d_smul_coeff hc, d_tmul_ιMulti_D, coeff_one_eq_zero c hc, map_zero,
    smul_zero, zero_add, formSubstitution_relativeLeftWedge, hu, map_smulₛₗ,
    c'.d_smul_coeff hc', d_formSubstitution_one_tmul_ιMulti_D u c' hc' hflat hD,
    smul_zero, zero_add]

end Masullo.ADII.Affine.ClassicalCech.Connection
