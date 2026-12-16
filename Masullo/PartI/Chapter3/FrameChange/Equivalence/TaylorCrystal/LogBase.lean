module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Complete I.3.5.7. Scalar action after changing the coefficient
ring of the mixed pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
variable (S C B M : Type) [CommRing S] [CommRing C] [CommRing B]
  [Algebra S C] [Algebra S B] [AddCommGroup M] [Module S M] [Module B M] [IsScalarTower S B M]

def logAction : C ⊗[S] B →ₐ[C] Module.End C (C ⊗[S] M) :=
  AlgHom.liftEquiv S C B _
    ((Module.End.baseChangeHom S C M).comp (Algebra.lsmul S S M))

@[expose, instance_reducible] def logModule : Module (C ⊗[S] B) (C ⊗[S] M) :=
  Module.compHom _ (logAction S C B M).toRingHom

theorem logModule_smul (c : C) (b : B) (d : C) (v : M) :
    letI := logModule S C B M
    (c ⊗ₜ[S] b) • (d ⊗ₜ[S] v) = (c*d) ⊗ₜ[S] (b • v) := by
  let := logModule S C B M
  change (logAction S C B M (c ⊗ₜ[S] b)) (d ⊗ₜ[S] v) = _
  rw [logAction,AlgHom.liftEquiv_tmul]
  change c • ((Algebra.lsmul S S M b : M →ₗ[S] M).baseChange C (d ⊗ₜ[S] v)) = _
  rw [LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]
  rfl

end Masullo.ADII.Scholze.TaylorCrystal
