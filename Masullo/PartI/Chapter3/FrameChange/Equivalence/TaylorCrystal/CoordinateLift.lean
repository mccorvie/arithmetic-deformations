module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Coordinates

/-! Complete I.3.5.7. A finite projective vector descends if every
linear coordinate does. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  (M : ModuleCat.{0} A)

private theorem vector_push [Algebra A B] [Algebra A C] (j : B →ₐ[A] C)
    (x : B ⊗[A] M) :
    changeScalars (a := algebraMap A B) (b := algebraMap A C) j.toRingHom
      (RingHom.ext j.commutes) M ((tensorIso _ rfl M).hom x) =
      (tensorIso _ rfl M).hom (j.toLinearMap.rTensor M x) := by
  let u := (tensorIso (algebraMap A B) rfl M).hom ≫
    push (a := algebraMap A B) (b := algebraMap A C) j.toRingHom (RingHom.ext j.commutes) M
  have hu (x : M) : u ((1 : B) ⊗ₜ[A] x) = gen (algebraMap A C) M x := by
    unfold u
    rw [ModuleCat.comp_apply,tensorIso_gen,push_gen]
  change u x = _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]; rfl
  | tmul b x =>
    rw [LinearMap.rTensor_tmul,TensorProduct.tmul_eq_smul_one_tmul,map_smul,hu,
      TensorProduct.tmul_eq_smul_one_tmul,map_smul,tensorIso_gen]
    rfl

theorem vector_lift [Module.Finite A M] [Module.Projective A M]
    (a : A →+* B) (b : A →+* C) (f : B →+* C) (hf : f.comp a = b)
    (z : (extendScalars b).obj M)
    (h : ∀ l : M →ₗ[A] A, ∃ w, f w = coordinate b M l z) :
    ∃ y, changeScalars f hf M y = z := by
  let := a.toAlgebra
  let := b.toAlgebra
  let j : B →ₐ[A] C := { f with commutes' := RingHom.congr_fun hf }
  let e := tensorIso b rfl M
  have hid : push (a := b) (b := b) (RingHom.id C) rfl M = 𝟙 ((extendScalars b).obj M) := by
    apply ExtendScalars.hom_ext
    exact push_gen _ _ _
  have hw : changeScalars (a := b) (b := b) (RingHom.id C) rfl M z = e.hom (e.inv z) :=
    (congrArg (fun u => u z) hid).trans (congrArg (fun u => u z) e.inv_hom_id).symm
  obtain ⟨y,hy⟩ := (lattice_iff b M (RingHom.id C) b rfl rfl j z (e.inv z) hw).mpr
    (fun l => (h l).imp fun _ he => he.symm)
  refine ⟨(tensorIso a rfl M).hom y,(vector_push M j y).trans ?_⟩
  rw [← hy]
  exact congrArg (fun u => u z) e.inv_hom_id

end Masullo.ADII.Scholze.TaylorCrystal
