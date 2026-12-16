module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CoordinateRange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorChange

public import Mathlib.RingTheory.Flat.Basic

/-! Complete I.3.5.7. Exactness of specialization through an injective localization. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
variable {A B L C : Type} [CommRing A] [CommRing B] [CommRing L] [CommRing C]
    [Algebra A L] [Algebra A C] {a : A →+* B} {l : A →+* L} {r : A →+* C}

private theorem tensor_factor [Algebra A B] (M : ModuleCat.{0} A)
    (t : B →ₐ[A] L) (j : L →ₐ[A] C) (z : B ⊗[A] M) :
    (j.comp t).toLinearMap.rTensor M z =
      j.toLinearMap.rTensor M (t.toLinearMap.rTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul b v => rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul]; rfl

theorem specialization_ker (M : ModuleCat.{0} A) [Module.Flat A M]
    (hl : l = algebraMap A L) (hr : r = algebraMap A C)
    (t : B →+* L) (ht : t.comp a = l) (hs : Function.Surjective t)
    (j : L →ₐ[A] C) (hj : Function.Injective j)
    (hj' : j.toRingHom.comp l = r) (q : A)
    (hq : l q = 0) (hk : ∀ z, t z = 0 → a q ∣ z)
    (x : (extendScalars a).obj M)
    (hx : moved (r := r) a (j.toRingHom.comp t) (by rw [RingHom.comp_assoc,ht,hj']) M x = 0) :
    ∃ y : (extendScalars a).obj M, x = a q • y := by
  let _ := a.toAlgebra
  let b : B →ₐ[A] L := { t with commutes' := RingHom.congr_fun (ht.trans hl) }
  let e := tensorIso a rfl M
  obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective x
  have hr' : (j.comp b).toRingHom.comp a = r :=
    (congrArg j.toRingHom.comp ht).trans hj'
  have he := tensor_change M (b := a) rfl hr (j.comp b) hr' z
  have hz : (j.comp b).toLinearMap.rTensor M z = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (tensorIso r hr M).hom).injective
    rw [map_zero,← he]
    exact hx
  rw [tensor_factor] at hz
  have hv : b.toLinearMap.rTensor M z = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
    rwa [map_zero]
  obtain ⟨w,hw⟩ := tensor_kernel M b hs q (hl ▸ hq) hk z hv
  refine ⟨e.hom w,?_⟩
  rw [hw,← IsScalarTower.algebraMap_smul B q w,map_smul]
  rfl

end Masullo.ADII.Scholze.TaylorCrystal
