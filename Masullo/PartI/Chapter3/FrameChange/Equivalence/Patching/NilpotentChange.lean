module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Nilpotent.Basic

/-! Complete I.3.5.7. An additive correction divisible by h yields
an honest isomorphism over a truncation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct

variable {R B M : Type} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M] (h : R)
  (u : M →ₗ[R] B ⊗[R] M)

private theorem bijective (e : Module.End B (B ⊗[R] M))
    (hn : IsNilpotent (algebraMap R B h)) :
    Function.Bijective (1 + algebraMap R B h • e : Module.End B (B ⊗[R] M)) := by
  apply (Module.End.isUnit_iff _).mp
  apply IsNilpotent.isUnit_one_add
  obtain ⟨n,hn⟩ := hn
  exact ⟨n, by rw [smul_pow,hn,zero_smul]⟩

/-- The open change of lattice expressed in the chosen coordinates. -/
def change (nil : IsNilpotent (algebraMap R B h)) :
    B ⊗[R] M ≃ₗ[B] B ⊗[R] M :=
  LinearEquiv.ofBijective _ (bijective h (u.liftBaseChange B) nil)

theorem change_apply (nil : IsNilpotent (algebraMap R B h)) (v : M) :
    change h u nil (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] v + h • u v := by
  change (1 : B) ⊗ₜ[R] v + (algebraMap R B h) • (u.liftBaseChange B (1 ⊗ₜ[R] v)) = _
  rw [LinearMap.liftBaseChange_tmul,one_smul,IsScalarTower.algebraMap_smul]

end Masullo.ADII.Scholze.Patching
