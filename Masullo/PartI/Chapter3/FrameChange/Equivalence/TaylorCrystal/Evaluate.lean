module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Cartesian

/-! Complete I.3.5.7. Evaluate an isomorphism on a mixed test when
the source and target use different ground rings. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest

variable {A R B U : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing U]
  {a : A →+* B} {b : R →+* B} (t : B →+* U) {a' : A →+* U} {b' : R →+* U}

/-- The canonical comparison from successive to direct scalar extension. -/
def through (ha : t.comp a = a') (M : ModuleCat.{0} A) :
    (extendScalars t).obj ((extendScalars a).obj M) ≅ (extendScalars a').obj M := by
  subst a'
  exact ((extendScalarsComp a t).app M).symm

theorem through_gen (ha : t.comp a = a') (M : ModuleCat.{0} A) (v : M) :
    (through t ha M).hom (gen t _ (gen a M v)) = gen a' M v := by
  subst a'
  have h : (extendScalarsComp a t).hom.app M (gen (t.comp a) M v) = gen t _ (gen a M v) :=
    extendScalarsComp_hom_app_one_tmul a t M v
  change (extendScalarsComp a t).inv.app M (gen t _ (gen a M v)) = _
  rw [← h,← ModuleCat.comp_apply,Iso.hom_inv_id_app]
  rfl

theorem through_apply (ha : t.comp a = a') (M : ModuleCat.{0} A) (v : (extendScalars a).obj M) :
    (through t ha M).hom (gen t _ v) = changeScalars t ha M v := by
  let e := (extendRestrictScalarsAdj t).homEquiv ((extendScalars a).obj M) ((extendScalars a').obj M)
  have he : e (through t ha M).hom = push t ha M := by
    exact ExtendScalars.hom_ext fun x => (through_gen t ha M x).trans (push_gen t ha M x).symm
  exact congrArg (fun z => z v) he

variable {M : ModuleCat.{0} A} {N : ModuleCat.{0} R}

/-- Evaluate a two-sided comparison after mapping the common coefficient ring. -/
@[expose] def evaluate (ha : t.comp a = a') (hb : t.comp b = b') (e : (extendScalars b).obj N ≅ (extendScalars a).obj M) :
    (extendScalars b').obj N ≅ (extendScalars a').obj M :=
  (through t hb N).symm ≪≫ (extendScalars t).mapIso e ≪≫ through t ha M

theorem evaluate_gen (ha : t.comp a = a') (hb : t.comp b = b')
    (e : (extendScalars b).obj N ≅ (extendScalars a).obj M) (v : N) :
    (evaluate t ha hb e).hom (gen b' N v) = changeScalars t ha M (e.hom (gen b N v)) := by
  have hv : (through t hb N).inv (gen b' N v) = gen t _ (gen b N v) := by
    rw [← through_gen t hb N v,Iso.hom_inv_id_apply]
  change (through t ha M).hom ((extendScalars t).map e.hom
    ((through t hb N).inv (gen b' N v))) = _
  rw [hv]
  exact through_apply t ha M _

end Masullo.ADII.Scholze.TaylorCrystal
