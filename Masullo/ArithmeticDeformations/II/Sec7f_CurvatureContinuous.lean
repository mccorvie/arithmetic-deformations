module

public import Masullo.ArithmeticDeformations.II.Sec7f_Connection
public import Masullo.ArithmeticDeformations.II.Sec7f_DerivationLimit
import Masullo.ArithmeticDeformations.II.Sec7f_CurvatureContinuous_Imports

/-!
# Curvature on the factorial completion

ADII v1, Proposition 7.2.2, pp. 15–16 (`prop:classfun`, TeX lines 898–920).
The vertical differential on forms loses at most one level of precision if
the coefficient derivative does. For curvature we apply this estimate twice.
Finite projectivity of the coefficient-valued one-forms gives separatedness
in degree two by base change for exterior powers.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech

open scoped TensorProduct
open KaehlerDifferential Crystalline PDVertical

variable {D : DividedPowerRing.{0}} {A : Type} [CommRing A] [Algebra A (pdCompletion D)]

namespace Connection

local notation "Ω^[" R "," q "]" => (⋀[R]^q (Ω[R⁄ℤ]))

section

/-- Applying a linear map on the form factor preserves the coefficient filtration. -/
private theorem tensor_map_mem_moduleLevel {M N : Type}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) {n : ℕ} {z : pdCompletion D ⊗[A] M}
    (hz : z ∈ moduleLevel D _ n) :
    TensorProduct.map LinearMap.id f z ∈ moduleLevel D _ n := by
  have h := map_moduleLevel (f.baseChange (pdCompletion D)) (n := n)
    (fun _ ha => ha) (SModEq.zero.mpr hz)
  rw [map_zero, SModEq.zero] at h
  exact h

private theorem d_tmul_mem_moduleLevel (c : Connection A (pdCompletion D)) {n : ℕ}
    (hc : ∀ x ∈ RingHom.ker (pdProjection D (n + 1)), c.toLinearMap x ∈ moduleLevel D _ n)
    {x : pdCompletion D} (hx : x ∈ RingHom.ker (pdProjection D (n + 1)))
    (q : ℕ) (ω : Ω^[A,q]) :
    c.d q (x ⊗ₜ[A] ω) ∈ moduleLevel D _ n := by
  rw [d_tmul]
  refine Submodule.add_mem _ (tensor_map_mem_moduleLevel _ (hc x hx)) ?_
  have hx' : x ∈ RingHom.ker (pdProjection D n) := by
    rw [RingHom.mem_ker, ← (pdProjection_isLimit D).τ_π, RingHom.mem_ker.mp hx, map_zero]
  rw [← mul_one x, ← smul_eq_mul, ← TensorProduct.smul_tmul']
  exact Submodule.smul_mem_smul hx' Submodule.mem_top

end

/-- Paper: ADII v1, Proposition 7.2.2, p. 16. The coefficient estimate extends to
every form degree. On a simple tensor absorb the scalar from the projection
kernel into the coefficient before applying the Leibniz formula. -/
theorem d_mem_moduleLevel (c : Connection A (pdCompletion D)) {n : ℕ}
    (hc : ∀ x ∈ RingHom.ker (pdProjection D (n + 1)), c.toLinearMap x ∈ moduleLevel D _ n)
    (q : ℕ) {z : pdCompletion D ⊗[A] Ω^[A,q]} (hz : z ∈ moduleLevel D _ (n + 1)) :
    c.d q z ∈ moduleLevel D _ n := by
  refine Submodule.smul_induction_on hz (fun a ha w hw => ?_) (fun x y hx hy => ?_)
  · clear hw
    induction w using TensorProduct.inductionOn with
    | tmul x ω =>
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      exact d_tmul_mem_moduleLevel c hc (Ideal.mul_mem_right x _ ha) q ω
    | add x y hx hy =>
      rw [smul_add, map_add]
      exact Submodule.add_mem _ hx hy
  · rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- If the coefficient derivative loses at most one level, curvature loses at
most two, including the identification of one-forms with exterior degree one. -/
theorem curvature_congr_of_mem (c : Connection A (pdCompletion D))
    (hc : ∀ n, ∀ x ∈ RingHom.ker (pdProjection D (n + 1)), c.toLinearMap x ∈ moduleLevel D _ n)
    (n : ℕ) {x y : pdCompletion D}
    (h : pdProjection D (n + 2) x = pdProjection D (n + 2) y) :
    c.curvature x ≡ c.curvature y [SMOD moduleLevel D _ n] := by
  rw [SModEq.sub_mem, ← map_sub, curvature_apply]
  refine c.d_mem_moduleLevel (hc n) 1 (tensor_map_mem_moduleLevel _ (hc (n + 1) _ ?_))
  rw [RingHom.mem_ker, map_sub, h, sub_self]

variable (c : Connection A (pdCompletion D))
  (d : letI := Module.compHom (pdCompletion D ⊗[A] Ω[A⁄ℤ]) (toPDCompletion D).toRingHom
       DividedPowerDerivation ℤ D (algebraMap ℤ D) (pdCompletion D ⊗[A] Ω[A⁄ℤ]))
  [Module.Finite (pdCompletion D) (pdCompletion D ⊗[A] Ω[A⁄ℤ])]
  [Module.Projective (pdCompletion D) (pdCompletion D ⊗[A] Ω[A⁄ℤ])]

/-- At order `n`, the curvature of the completed derivation depends only on
the residue of the coefficient at order `n + 2`. -/
theorem curvature_congr_of_limitDerivation
    (hc : c.toLinearMap = (limitDerivation D d).toLinearMap)
    (n : ℕ) {x y : pdCompletion D}
    (h : pdProjection D (n + 2) x = pdProjection D (n + 2) y) :
    c.curvature x ≡ c.curvature y [SMOD moduleLevel D _ n] := by
  refine c.curvature_congr_of_mem ?_ n h
  intro m a ha
  rw [hc]
  exact limitDerivation_mem D d m ha

/-- Paper: ADII v1, Proposition 7.2.2, pp. 15–16. Curvature of the connection
induced by the completed PD derivation is continuous for the projection kernels. -/
theorem curvature_continuous_of_limitDerivation
    (hc : c.toLinearMap = (limitDerivation D d).toLinearMap) :
    ModuleContinuous D D c.curvature :=
  fun n => ⟨n + 2, fun _ _ => c.curvature_congr_of_limitDerivation d hc n⟩

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. To obtain a flat connection on
the completion it suffices to check vanishing curvature on the original ring.
The target is the exterior square over the completion of the given finite
projective module of coefficient-valued one-forms. -/
theorem isFlat_of_limitDerivation
    (hc : c.toLinearMap = (limitDerivation D d).toLinearMap)
    (h : ∀ a : D, c.curvature (toPDCompletion D a) = 0) :
    c.IsFlat := by
  let e := (exteriorPower.baseChangeEquiv A Ω[A⁄ℤ] (pdCompletion D) 2).symm
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv' e
  exact continuous_semilinear_ext (c.curvature_continuous_of_limitDerivation d hc)
    (fun n => ⟨n, fun _ _ _ => SModEq.refl _⟩) h

end Connection
end Masullo.ADII.Affine.ClassicalCech
