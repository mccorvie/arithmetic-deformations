module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! ADII v1 (9.5.1), p. 30. The scalar extension used by the mixed
test and its evaluation in the ordinary tensor product on the overlap.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTriple
open CategoryTheory ModuleCat MixedTest
open scoped TensorProduct

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {a b : A →+* B} {a' b' : A →+* C}
  {M N : ModuleCat.{0} A}

/-- A generator identity for scalar extension of a comparison propagates
to all vectors, even for independent scalar maps on the two modules. -/
public theorem change_apply (f : B →+* C) (ha : f.comp a = a') (hb : f.comp b = b')
    (w : (extendScalars b).obj M ⟶ (extendScalars a).obj N)
    (u : (extendScalars b').obj M ⟶ (extendScalars a').obj N)
    (hu : ∀ v : M, u (gen b' M v) = changeScalars f ha N (w (gen b M v)))
    (x : (extendScalars b).obj M) :
    u (changeScalars f hb M x) = changeScalars f ha N (w x) := by
  have he : push f hb M ≫ (restrictScalars f).map u = w ≫ push f ha N := by
    apply ExtendScalars.hom_ext
    intro v
    change u (push f hb M (gen b M v)) = changeScalars f ha N (w (gen b M v))
    rw [push_gen]
    exact hu v
  exact congrArg (fun l => l x) he

/-- Pullback commutes with extension of every vector, in both directions. -/
public theorem pull_apply {I : Type 1} [Category.{0} I] {V W : I ⥤ ModuleCat.{0} A}
    (f : B →+* C) (ha : f.comp a = a') (hb : f.comp b = b')
    (e : V ⋙ extendScalars b ≅ W ⋙ extendScalars a) (X : I) :
    (∀ x : (extendScalars b).obj (V.obj X),
      (pull f ha hb e).hom.app X (changeScalars f hb _ x) =
        changeScalars f ha _ (e.hom.app X x)) ∧
    (∀ y : (extendScalars a).obj (W.obj X),
      (pull f ha hb e).inv.app X (changeScalars f ha _ y) =
        changeScalars f hb _ (e.inv.app X y)) :=
  ⟨change_apply f ha hb _ _ (pull_gen f ha hb e X),
    change_apply f hb ha _ _ (pull_inv_gen f ha hb e X)⟩

variable [Algebra A C]

private theorem tensor_ext (M : ModuleCat.{0} A) (L : ModuleCat.{0} C)
    {u v : ModuleCat.of C (C ⊗[A] M) ⟶ L}
    (h : ∀ x : M, u ((1 : C) ⊗ₜ[A] x) = v ((1 : C) ⊗ₜ[A] x)) : u = v := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h x]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem tensorIso_exists (r : A →+* C) (hr : r = algebraMap A C)
    (M : ModuleCat.{0} A) :
    ∃ u : ModuleCat.of C (C ⊗[A] M) ≅ (extendScalars r).obj M,
      ∀ v : M, u.hom ((1 : C) ⊗ₜ[A] v) = gen r M v := by
  subst r
  let r := algebraMap A C
  let L := (extendScalars r).obj M
  let W := ModuleCat.of C (C ⊗[A] M)
  let : Module A L := Module.compHom L r
  have : IsScalarTower A C L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let j : M →ₗ[A] L := ((extendRestrictScalarsAdj r).unit.app M).hom
  let u : W ⟶ L := ModuleCat.ofHom (X := W) (Y := L) (j.liftBaseChange C)
  have hu (x : M) : u ((1 : C) ⊗ₜ[A] x) = gen r M x := j.liftBaseChange_one_tmul C x
  let g : M ⟶ (restrictScalars r).obj W := ModuleCat.ofHom (X := M) (Y := (restrictScalars r).obj W)
    { toFun := fun x => (1 : C) ⊗ₜ[A] x
      map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
      map_smul' := fun s x => by
        change (1 : C) ⊗ₜ[A] (s • x) = (algebraMap A C s) • ((1 : C) ⊗ₜ[A] x)
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          TensorProduct.tmul_eq_smul_one_tmul] }
  let v : L ⟶ W := ((extendRestrictScalarsAdj r).homEquiv M W).symm g
  have hv (x : M) : v (gen r M x) = (1 : C) ⊗ₜ[A] x :=
    congrArg (fun z => z x) (((extendRestrictScalarsAdj r).homEquiv M W).apply_symm_apply g)
  refine ⟨⟨u, v, tensor_ext M W ?_, ExtendScalars.hom_ext ?_⟩, hu⟩
  · intro x
    exact (congrArg v (hu x)).trans (hv x)
  · intro x
    exact (congrArg u (hv x)).trans (hu x)

/-- The canonical identification between ordinary tensors and categorical
extension of scalars, with a prescribed structure map. -/
public def tensorIso (r : A →+* C) (hr : r = algebraMap A C) (M : ModuleCat.{0} A) :
    ModuleCat.of C (C ⊗[A] M) ≅ (extendScalars r).obj M :=
  (tensorIso_exists r hr M).choose

/-- Generator rule for the tensor identification. -/
public theorem tensorIso_gen (r : A →+* C) (hr : r = algebraMap A C) (M : ModuleCat.{0} A)
    (v : M) : (tensorIso r hr M).hom ((1 : C) ⊗ₜ[A] v) = gen r M v :=
  (tensorIso_exists r hr M).choose_spec v

variable [Algebra A B]

private theorem tensor_ext_apply (k : B →ₐ[A] C) (r : A →+* C) (hr : r = algebraMap A C)
    (M : ModuleCat.{0} A)
    (u : ModuleCat.of B (B ⊗[A] M) ⟶ (restrictScalars k.toRingHom).obj ((extendScalars r).obj M))
    (hu : ∀ x : M, u ((1 : B) ⊗ₜ[A] x) = gen r M x) (x : B ⊗[A] M) :
    u x = (tensorIso r hr M).hom (k.toLinearMap.rTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; rfl
  | tmul b x =>
    rw [LinearMap.rTensor_tmul, TensorProduct.tmul_eq_smul_one_tmul, map_smul, hu,
      TensorProduct.tmul_eq_smul_one_tmul, map_smul, tensorIso_gen]
    rfl

/-- A comparison on the overlap tested only on generators agrees on
all localized vectors, in both directions. -/
public theorem overlap_square (k : B →ₐ[A] C) (r : A →+* C) (hr : r = algebraMap A C)
    (e : (extendScalars r).obj M ≅ (extendScalars r).obj N)
    (t : (B ⊗[A] M) ≃ₗ[B] (B ⊗[A] N))
    (u : ModuleCat.of B (B ⊗[A] N) ⟶ (restrictScalars k.toRingHom).obj ((extendScalars r).obj N))
    (hu : ∀ x : N, u ((1 : B) ⊗ₜ[A] x) = gen r N x)
    (he : ∀ x : M, e.hom (gen r M x) = u (t ((1 : B) ⊗ₜ[A] x))) :
    (∀ x : B ⊗[A] M, e.hom ((tensorIso r hr M).hom (k.toLinearMap.rTensor M x)) =
      (tensorIso r hr N).hom (k.toLinearMap.rTensor N (t x))) ∧
    (∀ y : B ⊗[A] N, e.inv ((tensorIso r hr N).hom (k.toLinearMap.rTensor N y)) =
      (tensorIso r hr M).hom (k.toLinearMap.rTensor M (t.symm y))) := by
  suffices h : ∀ x : B ⊗[A] M, e.hom ((tensorIso r hr M).hom (k.toLinearMap.rTensor M x)) =
      (tensorIso r hr N).hom (k.toLinearMap.rTensor N (t x)) by
    refine ⟨h, fun y => ?_⟩
    have hx := h (t.symm y)
    rw [LinearEquiv.apply_symm_apply] at hx
    rw [← hx, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  intro x
  rw [← tensor_ext_apply k r hr N u hu]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]; rfl
  | tmul b x =>
    rw [LinearMap.rTensor_tmul, TensorProduct.tmul_eq_smul_one_tmul, map_smul, tensorIso_gen,
      map_smul, he, TensorProduct.tmul_eq_smul_one_tmul b, map_smul, map_smul]
    rfl

end
end Masullo.ADII.Scholze.MixedTriple
