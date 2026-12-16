module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SingleConnection

/-! Complete I.3.5.6.1. Naturality of extension of the second evaluation
along every arrow preserving the second lift. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e k l : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R} {J : ZFrame l R}
  (S : System F p) (C : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
  (B : MixedTest H G p) (D : MixedTriple F H G p)
  (U : MixedTest J G p) (W : MixedTriple F J G p)

theorem chart_change (f : pair B ⟶ pair U) (hf : f.map.comp B.right = U.right) :
    f.map.comp (C.right B) = C.right U := by
  let g : B.test.B →+* U.test.B := f.map
  change g.comp (C.right B) = C.right U
  apply C.ext (U := U.test)
  · rw [RingHom.comp_apply,C.right_q B (C.right_spec B).2]
    exact f.toric
  · rw [RingHom.comp_assoc,(C.right_spec B).2,(C.right_spec U).2]
    exact hf

theorem toRight_change (f : pair B ⟶ pair U) (hf : f.map.comp B.right = U.right) :
    toRight C A B ≫ f = toRight C A U :=
  PDChart.Hom.ext (congrArg (fun g : C.T.B →+* U.test.B => g.comp (C.project A))
    (chart_change C B U f hf))

theorem System.place_natural (f : pair B ⟶ pair U) (hf : f.map.comp B.right = U.right)
    (x : S.single C A E) :
    (show S.pairObj U W from S.restrict B D U W f (S.place C A E B D x)) =
      S.place C A E U W x := by
  obtain ⟨x,rfl⟩ := S.reduce_surjective C A E x
  rw [System.place_reduce,System.place_reduce]
  exact (S.restrict_comp A E B D U W (toRight C A B) f x).symm.trans
    (congrArg (fun a => (show S.pairObj U W from S.restrict A E U W a x))
      (toRight_change C A B U f hf))

/-- Dilation of the first lift only. -/
@[expose] def leftShift (i : Fin k) : pair B ⟶ pair B := by
  let h := shift_left B.endpoints i
  obtain ⟨hd,hi,hl,_⟩ := B.toTest_spec h
  refine ⟨B.toTest h,hd,hi,?_,?_⟩
  · exact (congrArg (B.toTest h) B.endpoints.first.symm).trans
      ((RingHom.congr_fun hl _).trans h.first)
  · intro x
    change B.toTest h (B.left x) - B.left x ∈ B.test.J
    rw [← RingHom.comp_apply,hl,← sub_sub_sub_cancel_right _ _ (B.right x)]
    exact B.test.J.sub_mem (h.agree x) (B.endpoints.agree x)

theorem leftShift_left (i : Fin k) :
    (leftShift B i).map.comp B.left = B.left.comp (H.lift.shift i).toRingHom :=
  (B.toTest_spec (shift_left B.endpoints i)).2.2.1

theorem leftShift_right (i : Fin k) : (leftShift B i).map.comp B.right = B.right :=
  (B.toTest_spec (shift_left B.endpoints i)).2.2.2

theorem System.place_leftShift (i : Fin k) (x : S.single C A E) :
    (show S.pairObj B D from S.restrict B D B D (leftShift B i) (S.place C A E B D x)) =
      S.place C A E B D x :=
  S.place_natural C A E B D B D _ (leftShift_right B i) x

end Masullo.ADII.Scholze.TaylorCrystal
