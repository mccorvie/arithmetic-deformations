module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ToFramed
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartLeg

/-! Complete I.3.5.7, p. 112. The integral extension isomorphism for
a single chart mapping to a framed test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (S : System F p)
  (C : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
  {X Y : (framed F p).FullSubcategory}

@[expose] def Chart.coeffMap {T : PDChart R p} (u : C.obj ⟶ T) : C.T.B →+* T.test.B :=
  u.map

namespace System

variable (u : C.obj ⟶ X.obj)
local notation "M" => S.fibre A E
local notation "V" => S.single C A E
local notation "r" => C.coeffMap u

/-- The actual evaluation on the labelled test. -/
def legIso : (extendScalars r).obj V ≅ S.obj X :=
  let f := C.projectionMap A ≫ u
  letI := S.toTest_cartesian A E (X := X) f
  let w := asIso (extension f.map (S.toTest A E (X := X) f))
  ((extendScalarsComp (C.project A) r).app M).symm ≪≫ w

@[expose] def legGen : V →+ S.obj X :=
  (S.legIso C A E (X := X) u).hom.hom.toAddMonoidHom.comp
    ((extendRestrictScalarsAdj r).unit.app V).hom.toAddMonoidHom

theorem legGen_reduce (x : M) :
    S.legGen C A E (X := X) u (S.reduce C A E x) =
      (show S.obj X from S.toTest A E (X := X) (C.projectionMap A ≫ u) x) := by
  let e := (extendScalarsComp (C.project A) r).app M
  have h : e.inv (gen r _ (gen (C.project A) M x)) = gen ((r).comp (C.project A)) M x := by
    have he : e.hom (gen ((r).comp (C.project A)) M x) = gen r _ (gen (C.project A) M x) :=
      extendScalarsComp_hom_app_one_tmul _ _ _ _
    rw [← he]
    rw [← ModuleCat.comp_apply,e.hom_inv_id]
    rfl
  let f := C.projectionMap A ≫ u
  exact (congrArg (extension f.map (S.toTest A E (X := X) f)) h).trans (extension_gen _ _ _)

theorem legGen_post (g : X ⟶ Y) (v : C.obj ⟶ Y.obj) (h : u ≫ g.hom = v) (x : V) :
    S.legGen C A E (X := Y) v x = S.go g (S.legGen C A E (X := X) u x) := by
  obtain ⟨x,rfl⟩ := S.reduce_surjective C A E x
  rw [legGen_reduce,legGen_reduce]
  exact S.toTest_post A E _ g _ (by rw [Category.assoc,h]) x

theorem legGen_shift (i : Fin e) (x : V) :
    S.legGen C A E (X := X) (C.dilate A i ≫ u) x =
      S.legGen C A E (X := X) u (S.shiftSingle C A E i x) := by
  obtain ⟨x,rfl⟩ := S.reduce_surjective C A E x
  have hs : S.shiftSingle C A E i (S.reduce C A E x) =
      S.reduce C A E (S.act A E (collapseRight A ≫ rightShift A i) x) := by
    rw [S.act_comp,← S.place_self_reduce C]
    rfl
  rw [hs,legGen_reduce,legGen_reduce]
  exact S.toTest_pre A E A E (X := X) (collapseRight A ≫ rightShift A i)
    (C.projectionMap A ≫ u) _ (by rw [← Category.assoc,← C.dial,Category.assoc]) x

end System
end Masullo.ADII.Scholze.TaylorCrystal
