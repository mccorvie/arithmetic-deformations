module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LeftDescent
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Descent

/-! Complete I.3.5.7. Descend the two auxiliary lifts using the
mixed triple with repeated third frame. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)

theorem middle_compat (j : Fin e) :
    (E.moveMiddle j).comp (A.toTest E.bc) =
      (A.toTest E.bc).comp (A.toTest (shift_left A.endpoints j)) := by
  rw [E.moveMiddle_eq]
  obtain ⟨hd,hi,_,hm,hr⟩ := E.toTest_spec (shift_right E.ab j) (shift_left E.bc j)
  obtain ⟨ha,hb,hl,hu⟩ := A.toTest_spec E.bc
  exact (A.toTest_change E.bc (shift_left E.bc j) _ hd hi hm hr).symm.trans
    (A.toTest_change (shift_left A.endpoints j) (shift_left E.bc j) _ ha hb
      (by rw [← RingHom.comp_assoc,hl]) hu)

theorem left_compat (D : MixedTriple G H H p) (j : Fin e) :
    (D.moveLeft j).comp (A.toTest D.ab) =
      (A.toTest D.ab).comp (A.toTest (shift_left A.endpoints j)) := by
  rw [D.moveLeft_eq]
  obtain ⟨hd,hi,hm,hr,_⟩ := D.toTest_spec (shift_left D.ab j) D.bc
  obtain ⟨ha,hb,hl,hu⟩ := A.toTest_spec D.ab
  exact (A.toTest_change D.ab (shift_left D.ab j) _ hd hi hm hr).symm.trans
    (A.toTest_change (shift_left A.endpoints j) (shift_left D.ab j) _ ha hb
      (by rw [← RingHom.comp_assoc,hl]) hu)

theorem fixed_descends (B : MixedTest H H p) (z : E.test.B) (hz : E.Fixed z)
    (rr : Endpoints E.test H H E.right E.right) :
    ∃ w, B.toTest rr w = z := by
  let A := mixedTest G H p
  let D := mixedTriple G H H p
  obtain ⟨y,hy,hu⟩ := left_descends A E z hz.1
  have hs (j) : D.moveLeft j (A.toTest D.ab y) = A.toTest D.ab y := by
    have h : A.toTest (shift_left A.endpoints j) y = y := by
      apply hu
      rw [← RingHom.comp_apply,← middle_compat,RingHom.comp_apply,hy,hz.2]
    rw [← RingHom.comp_apply,left_compat,RingHom.comp_apply,h]
  obtain ⟨w,hw,_⟩ := left_descends B D _ hs
  obtain ⟨hd,hi,hl,hm,hr⟩ := D.toTest_spec E.bc rr
  refine ⟨w,?_⟩
  rw [B.toTest_change D.bc rr _ hd hi hm hr, RingHom.comp_apply,hw,
    ← RingHom.comp_apply,← A.toTest_change D.ab E.bc _ hd hi hl hm,hy]

theorem chart_descends (C : Chart H p) (z : E.test.B) (hz : E.Fixed z) :
    ∃ f : C.T.B →+* E.test.B, f.comp C.a = E.right ∧ ∃ w, f w = z := by
  let B := mixedTest H H p
  have rr : Endpoints E.test H H E.right E.right :=
    ⟨E.bc.second,E.bc.second,fun _ => by rw [sub_self]; exact E.test.J.zero_mem,E.bc.y,E.bc.y⟩
  obtain ⟨w,hw⟩ := fixed_descends E B z hz rr
  obtain ⟨f,hf,ha⟩ := C.exists_map (U := E.test) E.right E.bc.second E.bc.y
  have hq : f C.T.q = E.test.q :=
    (congrArg f C.point.first.symm).trans ((RingHom.congr_fun ha _).trans E.bc.second)
  have hi : C.T.J ≤ E.test.J.comap f := by
    rw [C.base,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_sub,hq,map_one]
    exact E.test.base
  exact ⟨f,ha,B.toTest C.point w,(RingHom.congr_fun
    (B.toTest_change C.point rr f hf hi ha ha).symm w).trans hw⟩

end Masullo.ADII.Scholze.TaylorCrystal
