module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Evaluate

/-! Complete I.3.5.7. Express a mixed chart isomorphism in a chosen
coordinate module before specializing either endpoint. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest

variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
  {a : A →+* R} {b : R →+* B} {c d : A →+* B}
  {M : ModuleCat.{0} A} {N : ModuleCat.{0} R}

/-- The identification over the mixed envelope in the source coordinates. -/
@[expose] def inCoordinates (hd : b.comp a = d)
    (e : (extendScalars b).obj N ≅ (extendScalars c).obj M)
    (f : N ≅ (extendScalars a).obj M) :
    (extendScalars d).obj M ≅ (extendScalars c).obj M :=
  (through b hd M).symm ≪≫ (extendScalars b).mapIso f.symm ≪≫ e

theorem inCoordinates_gen (hd : b.comp a = d)
    (e : (extendScalars b).obj N ≅ (extendScalars c).obj M)
    (f : N ≅ (extendScalars a).obj M) (v : M) :
    (inCoordinates hd e f).hom (gen d M v) =
      e.hom (gen b N (f.inv (gen a M v))) := by
  have he : (through b hd M).inv (gen d M v) = gen b _ (gen a M v) := by
    rw [← through_gen b hd M v,Iso.hom_inv_id_apply]
  change e.hom ((extendScalars b).map f.inv ((through b hd M).inv (gen d M v))) = _
  rw [he]
  rfl

theorem inCoordinates_special (hd : b.comp a = d)
    (e : (extendScalars b).obj N ≅ (extendScalars c).obj M)
    (f : N ≅ (extendScalars a).obj M)
    {U : Type} [CommRing U] (π : R →+* U) (t : B →+* U) (ht : t.comp c = π.comp a)
    (hf : ∀ x : N, changeScalars π rfl M (f.hom x) =
      changeScalars t ht M (e.hom (gen b N x))) (v : M) :
    changeScalars t ht M ((inCoordinates hd e f).hom (gen d M v)) = gen (π.comp a) M v := by
  rw [inCoordinates_gen,← hf,Iso.inv_hom_id_apply]
  exact push_gen π rfl M v

end Masullo.ADII.Scholze.TaylorCrystal
