module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MatrixTransition

/-! Complete I.3.5.7. Maps of the source module commute with both specializations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {M N : ModuleCat.{0} A} (u : M →ₗ[A] N)

theorem moved_natural (a : A →+* B) (f : B →+* C) {r : A →+* C} (ha : f.comp a = r)
    (x : (extendScalars a).obj M) :
    moved a f ha N ((extendScalars a).map (ModuleCat.ofHom u) x) =
      (extendScalars r).map (ModuleCat.ofHom u) (moved a f ha M x) := by
  refine gen_induct a M (fun y =>
    moved a f ha N ((extendScalars a).map (ModuleCat.ofHom u) y) =
    (extendScalars r).map (ModuleCat.ofHom u) (moved a f ha M y)) ?_ ?_ x
  · intro y z hy hz
    rw [map_add,map_add,map_add,map_add,hy,hz]
  · intro b v
    rw [map_smul,moved_scalar,moved_scalar,map_smul,moved_gen]
    exact congrArg (fun z => f b • z) (moved_gen a f ha N (u v))

variable [Algebra A B] [Algebra A C]

theorem baseChange_natural (k : B →ₐ[A] C) (x : B ⊗[A] M) :
    k.toLinearMap.rTensor N (u.baseChange B x) =
    u.baseChange C (k.toLinearMap.rTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul b v =>
    rw [LinearMap.baseChange_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      LinearMap.baseChange_tmul]

theorem tensorIso_natural (r : A →+* C) (hr : r = algebraMap A C) (x : C ⊗[A] M) :
    (tensorIso r hr N).hom (u.baseChange C x) =
    (extendScalars r).map (ModuleCat.ofHom u) ((tensorIso r hr M).hom x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c v =>
    rw [TensorProduct.tmul_eq_smul_one_tmul c,map_smul,map_smul,map_smul,map_smul,
      LinearMap.baseChange_tmul,tensorIso_gen,tensorIso_gen]
    rfl

end Masullo.ADII.Scholze.TaylorCrystal
