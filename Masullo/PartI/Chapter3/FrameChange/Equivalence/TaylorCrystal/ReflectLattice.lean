module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Complete I.3.5.7. An endomorphism congruent to the identity
modulo a nilpotent parameter reflects membership in every stable lattice. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct

theorem reflect_membership {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (h : A) (I : Submodule A V) (f : V →ₗ[A] V)
    (hi : ∀ x ∈ I, f x ∈ I) (hf : ∀ z, ∃ w, f z - z = h • w)
    (n : ℕ) (hn : ∀ x : V, h ^ n • x = 0) {x : V} (hx : f x ∈ I) : x ∈ I := by
  have step : ∀ m : ℕ, ∃ y ∈ I, ∃ z : V, x = y + h^m • z := by
    intro m
    induction m with
    | zero => exact ⟨0,I.zero_mem,x,by rw [pow_zero,one_smul,zero_add]⟩
    | succ m ih =>
      obtain ⟨y,hy,z,hz⟩ := ih
      obtain ⟨w,hw⟩ := hf z
      refine ⟨f x - (f y - y),I.sub_mem hx (I.sub_mem (hi y hy) hy),-w,?_⟩
      rw [hz,map_add,map_smul,pow_succ,mul_smul,smul_neg,smul_neg,← hw,smul_sub]
      abel
  obtain ⟨y,hy,z,hz⟩ := step n
  rwa [hz,hn,add_zero]

variable {A B C L M : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing L]
    [Algebra A B] [Algebra A C] [Algebra A L] [AddCommGroup M] [Module A M]

private theorem stable_range (j : L →ₐ[A] C) (f : C ⊗[A] M →ₗ[C] C ⊗[A] M)
    (hf : ∀ v : M, f (1 ⊗ₜ[A] v) ∈ LinearMap.range (j.toLinearMap.rTensor M))
    (z : C ⊗[A] M) (hz : z ∈ LinearMap.range (j.toLinearMap.rTensor M)) :
    f z ∈ LinearMap.range (j.toLinearMap.rTensor M) := by
  obtain ⟨y,rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ hx hy
  | tmul b v =>
    obtain ⟨y,hy⟩ := hf v
    refine ⟨b • y,?_⟩
    rw [LinearMap.rTensor_tmul,TensorProduct.tmul_eq_smul_one_tmul,map_smul f,← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | add z w hz hw => rw [smul_add,map_add,map_add,smul_add,hz,hw]
    | tmul a x =>
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        TensorProduct.smul_tmul',smul_eq_mul,smul_eq_mul]
      exact congrArg (fun t : C => t ⊗ₜ[A] x) (map_mul j b a)

private theorem correction (h : A) (f : C ⊗[A] M →ₗ[C] C ⊗[A] M)
    (hf : ∀ v : M, ∃ w, f (1 ⊗ₜ[A] v) - 1 ⊗ₜ[A] v = h • w)
    (z : C ⊗[A] M) : ∃ w, f z - z = h • w := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v+w, by rw [map_add,smul_add,← hv,← hw]; abel⟩
  | tmul b v =>
    obtain ⟨w,hw⟩ := hf v
    refine ⟨b • w,?_⟩
    rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,← smul_sub,hw,smul_comm b]

/-- If an operator is integral on generators and specializes to the
identity, any vector with integral image is itself integral. -/
theorem tensor_reflect (j : L →ₐ[A] C) (h : A) (n : ℕ) (hn : algebraMap A C (h ^ n) = 0)
    (f : C ⊗[A] M →ₗ[C] C ⊗[A] M)
    (hi : ∀ v : M, f (1 ⊗ₜ[A] v) ∈ LinearMap.range (j.toLinearMap.rTensor M))
    (hf : ∀ v : M, ∃ w, f (1 ⊗ₜ[A] v) - 1 ⊗ₜ[A] v = h • w)
    {x : C ⊗[A] M} (hx : f x ∈ LinearMap.range (j.toLinearMap.rTensor M)) :
    x ∈ LinearMap.range (j.toLinearMap.rTensor M) :=
  reflect_membership h _ (f.restrictScalars A) (stable_range j f hi) (correction h f hf)
    n (fun z => by rw [← IsScalarTower.algebraMap_smul C,hn,zero_smul]) hx

end Masullo.ADII.Scholze.TaylorCrystal
