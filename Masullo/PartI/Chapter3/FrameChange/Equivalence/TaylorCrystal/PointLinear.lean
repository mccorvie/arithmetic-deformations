module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TraceSection

/-! Complete I.3.5.7. Linearity on images of integral generators with variable coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] (M : ModuleCat.{0} A)
  (r : A →+* C) (hr : r = algebraMap A C) (k : B →ₐ[A] C)
  (b : B ⊗[A] M ≃ₗ[B] B ⊗[A] M)

theorem point_linear :
    ∃ u : M ⟶ (restrictScalars r).obj ((extendScalars r).obj M), ∀ v : M,
      u v = (tensorIso r hr M).hom (k.toLinearMap.rTensor M (b (1 ⊗ₜ[A] v))) := by
  let f := (k.toLinearMap.rTensor M).comp
    ((b.toLinearMap.restrictScalars A).comp (TensorProduct.mk A B M (1 : B)))
  refine ⟨ModuleCat.ofHom (X := M) (Y := (restrictScalars r).obj ((extendScalars r).obj M))
    { toFun v := (tensorIso r hr M).hom (f v)
      map_add' x y := by rw [map_add,map_add];rfl
      map_smul' a x := by
        rw [map_smul,← IsScalarTower.algebraMap_smul C a (f x),map_smul]
        change _ = r a • (tensorIso r hr M).hom (f x)
        rw [RingHom.congr_fun hr a] }, fun _ => rfl⟩

variable {P : ModuleCat.{0} B}

theorem from_points (a : A →+* B) (w : M → P)
    (hw : ∀ x y, w (x+y) = w x + w y)
    (hs : ∀ c v, w (c • v) = a c • w v) :
    ∃ k : (extendScalars a).obj M ⟶ P, ∀ v, k (gen a M v) = w v := by
  let u : M ⟶ (restrictScalars a).obj P := ModuleCat.ofHom (X := M)
    (Y := (restrictScalars a).obj P) { toFun := w, map_add' := hw, map_smul' := hs }
  exact ⟨extension a u,extension_gen a u⟩

end Masullo.ADII.Scholze.TaylorCrystal
