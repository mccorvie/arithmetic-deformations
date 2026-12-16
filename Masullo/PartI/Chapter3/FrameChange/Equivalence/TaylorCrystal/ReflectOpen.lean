module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ReflectLattice
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Complete I.3.5.7. Test integrality through a localized
change of coordinates by extending the composite to the overlap. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct

variable {A B C L M : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing L]
    [Algebra A B] [Algebra A C] [Algebra A L] [AddCommGroup M] [Module A M]

theorem tensor_smul (k : B →ₐ[A] C) (a : B) (z : B ⊗[A] M) :
    k.toLinearMap.rTensor M (a • z) = k a • k.toLinearMap.rTensor M z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,map_add,smul_add,hx,hy]
  | tmul b v =>
    rw [TensorProduct.smul_tmul',LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul',smul_eq_mul,smul_eq_mul,AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply,map_mul]

private theorem tensor_operator (k : B →ₐ[A] C)
    (b : B ⊗[A] M ≃ₗ[B] B ⊗[A] M) (f : C ⊗[A] M →ₗ[C] C ⊗[A] M) :
    ∃ g : C ⊗[A] M →ₗ[C] C ⊗[A] M, ∀ x, g (k.toLinearMap.rTensor M x) =
      f (k.toLinearMap.rTensor M (b x)) := by
  let a := (f.restrictScalars A).comp ((k.toLinearMap.rTensor M).comp
    ((b.toLinearMap.restrictScalars A).comp (TensorProduct.mk A B M (1 : B))))
  refine ⟨a.liftBaseChange C,fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,hx,hy]
  | tmul r v =>
    rw [LinearMap.rTensor_tmul,LinearMap.liftBaseChange_tmul,
      TensorProduct.tmul_eq_smul_one_tmul r,map_smul b,tensor_smul,map_smul f]
    rfl

/-- Reflection of integrality in the chosen open coordinates. -/
theorem reflect_open (k : B →ₐ[A] C) (j : L →ₐ[A] C)
    (b : B ⊗[A] M ≃ₗ[B] B ⊗[A] M) (f : C ⊗[A] M →ₗ[C] C ⊗[A] M)
    (h : A) (n : ℕ) (hn : algebraMap A C (h ^ n) = 0)
    (hi : ∀ v : M, f (k.toLinearMap.rTensor M (b (1 ⊗ₜ[A] v))) ∈
      LinearMap.range (j.toLinearMap.rTensor M))
    (hf : ∀ v : M, ∃ w, f (k.toLinearMap.rTensor M (b (1 ⊗ₜ[A] v))) -
      1 ⊗ₜ[A] v = h • w)
    (x : B ⊗[A] M) (hx : f (k.toLinearMap.rTensor M (b x)) ∈
      LinearMap.range (j.toLinearMap.rTensor M)) :
    k.toLinearMap.rTensor M x ∈ LinearMap.range (j.toLinearMap.rTensor M) := by
  obtain ⟨g,hg⟩ := tensor_operator k b f
  have he (v : M) : g (1 ⊗ₜ[A] v) = f (k.toLinearMap.rTensor M (b (1 ⊗ₜ[A] v))) := by
    rw [← hg,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one]
  apply tensor_reflect j h n hn g
  · intro v
    rw [he]
    exact hi v
  · intro v
    rw [he]
    exact hf v
  · rw [hg]
    exact hx

end Masullo.ADII.Scholze.TaylorCrystal
