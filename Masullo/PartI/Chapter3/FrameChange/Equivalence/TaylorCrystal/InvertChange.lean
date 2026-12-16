module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ReflectOpen

/-! Complete I.3.5.7. Inverting compatible open changes on a common localization. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open scoped TensorProduct
variable {A B C T M : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra A B] [Algebra A C] [Algebra A T] [AddCommGroup M] [Module A M]

private theorem extend_change (a : B →ₐ[A] T) (b : B ⊗[A] M ≃ₗ[B] B ⊗[A] M) :
    ∃ g : T ⊗[A] M →ₗ[T] T ⊗[A] M, ∀ x, g (a.toLinearMap.rTensor M x) =
      a.toLinearMap.rTensor M (b x) := by
  let u := (a.toLinearMap.rTensor M).comp
    ((b.toLinearMap.restrictScalars A).comp (TensorProduct.mk A B M (1 : B)))
  refine ⟨u.liftBaseChange T,fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul r v =>
    rw [LinearMap.rTensor_tmul,LinearMap.liftBaseChange_tmul,
      TensorProduct.tmul_eq_smul_one_tmul r,map_smul b,tensor_smul]
    rfl

theorem invert_change (a : B →ₐ[A] T) (c : C →ₐ[A] T)
    (b : B ⊗[A] M ≃ₗ[B] B ⊗[A] M) (d : C ⊗[A] M ≃ₗ[C] C ⊗[A] M)
    (he : ∀ w : M, a.toLinearMap.rTensor M (b (1 ⊗ₜ[A] w)) =
      c.toLinearMap.rTensor M (d (1 ⊗ₜ[A] w)))
    (x : B ⊗[A] M) (y : C ⊗[A] M)
    (h : a.toLinearMap.rTensor M (b x) = c.toLinearMap.rTensor M (d y)) :
    a.toLinearMap.rTensor M x = c.toLinearMap.rTensor M y := by
  obtain ⟨u,hu⟩ := extend_change a b.symm
  have hc (z : C ⊗[A] M) : u (c.toLinearMap.rTensor M (d z)) = c.toLinearMap.rTensor M z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul r w =>
      rw [TensorProduct.tmul_eq_smul_one_tmul r,map_smul d,tensor_smul,tensor_smul,
        map_smul,← he,hu,b.symm_apply_apply,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,map_one,map_one]
  have t := congrArg u h
  rwa [hu,b.symm_apply_apply,hc] at t

end Masullo.ADII.Scholze.TaylorCrystal
