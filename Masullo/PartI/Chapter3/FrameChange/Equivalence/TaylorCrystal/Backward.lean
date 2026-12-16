module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorChange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Evaluate

/-! Complete I.3.5.7. Arithmetic coordinates of a mixed isomorphism
commute with changes of the coefficient ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct

variable {A U B C : Type} [CommRing A] [CommRing U] [CommRing B] [CommRing C]
  {a d : A →+* U} {M : ModuleCat.{0} A}
  (e : (extendScalars d).obj M ≅ (extendScalars a).obj M)
  {b : A →+* B} {c : A →+* C}

private theorem change_chain {f : U →+* B} {g : U →+* C} (t : B →+* C)
    (hf : f.comp d = b) (hg : g.comp d = c)
    (ht : t.comp b = c) (hf' : t.comp f = g) (x : (extendScalars d).obj M) :
    changeScalars g hg M x = changeScalars t ht M (changeScalars f hf M x) := by
  subst g
  exact changeScalars_comp f t hf ht hg M x

private theorem backward_change (f : U →+* B) (g : U →+* C)
    (fa : f.comp a = b) (fd : f.comp d = b)
    (ga : g.comp a = c) (gd : g.comp d = c)
    (t : B →+* C) (ht : t.comp b = c) (hf : t.comp f = g)
    (x : (extendScalars b).obj M) :
    (evaluate g ga gd e).inv (changeScalars t ht M x) =
      changeScalars t ht M ((evaluate f fa fd e).inv x) := by
  refine change_apply t ht ht _ _ (fun v => ?_) x
  change (evaluate g gd ga e.symm).hom (gen c M v) =
    changeScalars t ht M ((evaluate f fd fa e.symm).hom (gen b M v))
  rw [evaluate_gen,evaluate_gen]
  exact change_chain t fd gd ht hf _

variable [Algebra A B] [Algebra A C]

/-- The comparison in tensor coordinates commutes with scalar change. -/
theorem backward_natural (hb : b = algebraMap A B) (hc : c = algebraMap A C)
    (f : U →+* B) (g : U →+* C) (fa : f.comp a = b) (fd : f.comp d = b)
    (ga : g.comp a = c) (gd : g.comp d = c)
    (t : B →ₐ[A] C) (ht : t.toRingHom.comp b = c) (hf : t.toRingHom.comp f = g)
    (x : B ⊗[A] M) :
    t.toLinearMap.rTensor M (backward M hb (evaluate f fa fd e) x) =
      backward M hc (evaluate g ga gd e) (t.toLinearMap.rTensor M x) := by
  apply (ModuleCat.mono_iff_injective (tensorIso c hc M).hom).mp inferInstance
  rw [backward_apply,← tensor_change M hb hc t ht,← tensor_change M hb hc t ht,backward_apply]
  exact (backward_change e f g fa fd ga gd _ ht hf _).symm

theorem backward_refl (hb : b = algebraMap A B) (x : B ⊗[A] M) :
    backward M hb (Iso.refl _) x = x := by
  apply (ModuleCat.mono_iff_injective (tensorIso b hb M).hom).mp inferInstance
  exact backward_apply M hb (Iso.refl _) x

end Masullo.ADII.Scholze.TaylorCrystal
