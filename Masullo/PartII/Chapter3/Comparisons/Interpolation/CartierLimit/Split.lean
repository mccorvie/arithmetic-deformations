module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Arithmetic of the extension-restriction counit

After restriction, its kernel is the cokernel of the section m ↦ 1 ⊗ m.
Right exactness identifies the latter with (B / im A) ⊗ M.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u
variable {A B : Type u} [CommRing A] [CommRing B] (p : ℕ)

private theorem transfer_nsmul {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : M ≃ₗ[A] N)
    (h : Function.Bijective (fun m : M => p • m)) :
    Function.Bijective (fun n : N => p • n) := by
  have he : (fun n : N => p • n) = e ∘ (fun m : M => p • m) ∘ e.symm := by
    ext n
    simp only [Function.comp_apply, map_nsmul, LinearEquiv.apply_symm_apply]
  rw [he]
  exact e.bijective.comp (h.comp e.symm.bijective)

private theorem split_kernel {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (v : N →ₗ[A] M) (s : M →ₗ[A] N)
    (hs : ∀ m, v (s m) = m)
    (hq : Function.Bijective (fun x : N ⧸ s.range => p • x)) :
    Function.Bijective (fun x : v.ker => p • x) := by
  let f : v.ker →ₗ[A] N ⧸ s.range := s.range.mkQ.comp v.ker.subtype
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero s.range).mp
        (show Submodule.Quotient.mk x.val = 0 from hx)
      have he : m = 0 := (hs m).symm.trans ((congrArg v hm).trans x.property)
      apply Subtype.ext
      exact hm.symm.trans (by rw [he, map_zero]; rfl)
    · intro y
      obtain ⟨z, rfl⟩ := s.range.mkQ_surjective y
      refine ⟨⟨z - s (v z), by rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩, ?_⟩
      change s.range.mkQ (z - s (v z)) = _
      have h : s.range.mkQ (s (v z)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨v z, rfl⟩
      rw [map_sub, h, sub_zero]
  exact transfer_nsmul p (LinearEquiv.ofBijective f hf).symm hq

private theorem tensor_nsmul (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (h : Function.Bijective (fun m : M => p • m)) :
    Function.Bijective (fun z : M ⊗[A] N => p • z) := by
  let a : M →ₗ[A] M := p • LinearMap.id
  let e := LinearEquiv.ofBijective a h
  let b := TensorProduct.congr e (LinearEquiv.refl A N)
  have he : (b : M ⊗[A] N → M ⊗[A] N) = fun z => p • z := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      change (p • m) ⊗ₜ[A] n = _
      exact TensorProduct.smul_tmul' _ _ _
    | add z w hz hw => rw [map_add, hz, hw, smul_add]
  rw [← he]
  exact b.bijective

section
variable [Algebra A B]
private theorem section_range (N : Type u) [AddCommGroup N] [Module A N] :
    let U := (Algebra.linearMap A B).range
    LinearMap.range (TensorProduct.map U.subtype (LinearMap.id : N →ₗ[A] N)) =
      LinearMap.range (TensorProduct.mk A B N (1 : B)) := by
  intro U
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
    | tmul b n =>
      obtain ⟨a, ha⟩ := b.property
      refine ⟨a • n, ?_⟩
      change (1 : B) ⊗ₜ[A] (a • n) = b.val ⊗ₜ[A] n
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      exact congrArg (fun x : B => x ⊗ₜ[A] n) ha
  · rintro _ ⟨n, rfl⟩
    exact ⟨(⟨1, 1, map_one (algebraMap A B)⟩ : U) ⊗ₜ[A] n, rfl⟩
end

/-- If p is invertible on B modulo the image of A, it is invertible on
the kernel of the extension-restriction counit on every B-module. -/
public theorem kernel_counit_bijective (a : A →+* B)
    (hb : letI := a.toAlgebra
      Function.Bijective (fun x : B ⧸ (Algebra.linearMap A B).range => p • x))
    (M : ModuleCat.{u} B) :
    Function.Bijective (fun x : ((ModuleCat.extendRestrictScalarsAdj a).counit.app M).hom.ker =>
      p • x) := by
  let := a.toAlgebra
  let R := ModuleCat.restrictScalars.{u} a
  let S := (ModuleCat.extendRestrictScalarsAdj a)
  let N := R.obj M
  let v := (R.map (S.counit.app M)).hom
  let s := (S.unit.app N).hom
  have hs (m : N) : v (s m) = m := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (S.right_triangle_components M)) m
  have hc : Function.Bijective (fun x : (R.obj ((ModuleCat.extendScalars a).obj N)) ⧸ s.range => p • x) := by
    let U := (Algebra.linearMap A B).range
    let b := TensorProduct.quotientTensorEquiv N U
    have h := transfer_nsmul p b (tensor_nsmul (A := A) p _ N hb)
    dsimp only [U] at h
    rw [section_range] at h
    let e : (B ⊗[A] N) ≃ₗ[A] R.obj ((ModuleCat.extendScalars a).obj N) :=
      { toFun := fun z => z
        invFun := fun z => z
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r z => by
          change r • z = (algebraMap A B r) • z
          exact (IsScalarTower.algebraMap_smul B r z).symm }
    have he : (LinearMap.range (TensorProduct.mk A B N 1)).map e.toLinearMap = s.range := by
      rw [← LinearMap.range_comp]
      exact congrArg LinearMap.range (LinearMap.ext fun _ => rfl)
    exact transfer_nsmul p (Submodule.Quotient.equiv _ _ e he) h
  exact split_kernel p v s hs hc

/-- Surjectivity of the counit is witnessed by the unit at the underlying module. -/
public theorem epi_counit (a : A →+* B) (M : ModuleCat.{u} B) :
    Epi ((ModuleCat.extendRestrictScalarsAdj a).counit.app M) := by
  let S := (ModuleCat.extendRestrictScalarsAdj a)
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro m
  exact ⟨(S.unit.app ((ModuleCat.restrictScalars a).obj M)) m,
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (S.right_triangle_components M)) m⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
