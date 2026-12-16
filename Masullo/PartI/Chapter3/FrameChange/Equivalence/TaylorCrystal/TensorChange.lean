module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Scalars
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Complete I.3.5.7. Passage between the cartesian scalar changes and
the tensor products used in arithmetic patching. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest TensorProduct

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] (M : ModuleCat.{0} A)

theorem tensor_kernel (t : B →ₐ[A] C) (ht : Function.Surjective t) (a : A)
    (ha : algebraMap A C a = 0)
    (hk : ∀ x, t x = 0 → ∃ y, x = algebraMap A B a * y)
    (z : B ⊗[A] M) (hz : t.toLinearMap.rTensor M z = 0) :
    ∃ w, z = a • w := by
  have he : Function.Exact (a • (LinearMap.id : B →ₗ[A] B)) t.toLinearMap := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := hk x hx
      exact ⟨y, (Algebra.smul_def a y).trans hy.symm⟩
    · rintro ⟨y,rfl⟩
      change t (a • y) = 0
      rw [Algebra.smul_def,map_mul,t.commutes,ha,zero_mul]
  obtain ⟨w,hw⟩ := (rTensor_exact M he ht z).mp hz
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at hw
  exact ⟨w,hw.symm⟩

open MixedTriple

variable {b : A →+* B} {c : A →+* C}

theorem tensor_change (hb : b = algebraMap A B) (hc : c = algebraMap A C)
    (t : B →ₐ[A] C) (ht : t.toRingHom.comp b = c) (x : B ⊗[A] M) :
    changeScalars t.toRingHom ht M ((tensorIso b hb M).hom x) =
      (tensorIso c hc M).hom (t.toLinearMap.rTensor M x) := by
  let u := (tensorIso b hb M).hom ≫ push t.toRingHom ht M
  change u x = _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]; rfl
  | tmul z v =>
    rw [LinearMap.rTensor_tmul, TensorProduct.tmul_eq_smul_one_tmul, map_smul,
      TensorProduct.tmul_eq_smul_one_tmul (t.toLinearMap z), map_smul, tensorIso_gen]
    have hu : u ((1 : B) ⊗ₜ[A] v) = gen c M v := by
      unfold u
      rw [ModuleCat.comp_apply,tensorIso_gen,push_gen]
    rw [hu]
    rfl

/-- An ordinary isomorphism in the direction used to test integrality. -/
@[expose] def backward (hb : b = algebraMap A B)
    (e : (extendScalars b).obj M ≅ (extendScalars b).obj M) :
    B ⊗[A] M →ₗ[A] B ⊗[A] M :=
  let j := tensorIso b hb M
  let f : B ⊗[A] M →ₗ[B] B ⊗[A] M := (j.hom ≫ e.inv ≫ j.inv).hom
  f.restrictScalars A

theorem backward_apply (hb : b = algebraMap A B)
    (e : (extendScalars b).obj M ≅ (extendScalars b).obj M) (x : B ⊗[A] M) :
    (tensorIso b hb M).hom (backward M hb e x) =
      e.inv ((tensorIso b hb M).hom x) :=
  Iso.inv_hom_id_apply _ _

end Masullo.ADII.Scholze.TaylorCrystal
