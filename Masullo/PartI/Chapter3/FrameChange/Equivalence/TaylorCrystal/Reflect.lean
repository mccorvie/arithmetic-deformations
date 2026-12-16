module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.BaseChange

/-! Reflection of isomorphisms along a linearly split coefficient map.
Applied to the mixed cover of Complete I.3.5.7. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B]

private theorem reflect_aux [Algebra A B] (r : B →ₗ[A] A) (hr : r 1 = 1)
    {M N : ModuleCat.{0} A} (f : M ⟶ N)
    (h : Function.Bijective (f.hom.lTensor B)) : Function.Bijective f := by
  let π (P : ModuleCat.{0} A) := (TensorProduct.lid A P).toLinearMap.comp (r.rTensor P)
  have hπ (P : ModuleCat.{0} A) (x : P) : π P (1 ⊗ₜ[A] x) = x := by
    change r 1 • x = x
    rw [hr,one_smul]
  have hnat (x : B ⊗[A] M) : f (π M x) = π N (f.hom.lTensor B x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul b x => exact map_smul f.hom (r b) x
  constructor
  · intro x y he
    have ht : (1 : B) ⊗ₜ[A] x = 1 ⊗ₜ[A] y := h.1 (congrArg (fun z : N => (1 : B) ⊗ₜ[A] z) he)
    exact (hπ M x).symm.trans ((congrArg (π M) ht).trans (hπ M y))
  · intro y
    obtain ⟨x,hx⟩ := h.2 (1 ⊗ₜ[A] y)
    exact ⟨π M x,(hnat x).trans ((congrArg (π N) hx).trans (hπ N y))⟩

/-- If extension of a morphism along a linearly split map is invertible,
then the original morphism is invertible as well. -/
theorem reflect_iso (u : A →+* B)
    (hr : letI := u.toAlgebra
          ∃ r : B →ₗ[A] A, r 1 = 1)
    {M N : ModuleCat.{0} A} (f : M ⟶ N) (hf : IsIso ((extendScalars u).map f)) :
    IsIso f := by
  let := u.toAlgebra
  obtain ⟨r,hr⟩ := hr
  apply (ConcreteCategory.isIso_iff_bijective f).mpr
  apply reflect_aux r hr f
  exact (ConcreteCategory.isIso_iff_bijective _).mp hf

end Masullo.ADII.Scholze.TaylorCrystal
