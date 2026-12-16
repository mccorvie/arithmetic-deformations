module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Projection

/-! Complete I.3.5.6.1. Specialize both points of a self-pair at
the right point of any mixed pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory MixedTest
variable {p d k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {G : ZFrame d R} {H : ZFrame k R} (C : Chart G p)
  (A : MixedTest G G p) (B : MixedTest H G p)

@[expose] def toRight : pair A ⟶ pair B := by
  have hi : C.T.J ≤ B.test.J.comap (C.right B) := by
    rw [C.base,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_sub,map_one,
      C.right_q B (C.right_spec B).2]
    exact B.test.base
  refine ⟨(C.right B).comp (C.project A),(C.right_spec B).1.comp (A.toTest_spec C.point).1,
    fun _ hz => hi ((A.toTest_spec C.point).2.1 hz),?_,?_⟩
  · exact (congrArg (C.right B) (C.project_q A)).trans (C.right_q B (C.right_spec B).2)
  · intro x
    change C.right B (C.project A (A.left x)) - B.left x ∈ B.test.J
    rw [← RingHom.comp_apply (C.project A) A.left,C.project_left,← RingHom.comp_apply,(C.right_spec B).2,← neg_sub]
    exact neg_mem (B.endpoints.agree _)

theorem toRight_self : toRight C A A = collapseRight A :=
  PDChart.Hom.ext (C.projection A)

theorem toRight_comp : collapseRight A ≫ toRight C A B = toRight C A B := by
  apply PDChart.Hom.ext
  change ((C.right B).comp (C.project A)).comp (collapseRight A).map = (C.right B).comp _
  erw [← C.projection,RingHom.comp_assoc,← RingHom.comp_assoc (C.project A) (C.right A),
    C.split,RingHom.id_comp]

theorem toRight_shift (i : Fin d) :
    (collapseRight A ≫ rightShift A i) ≫ toRight C A B = toRight C A B ≫ rightShift B i := by
  let f := (C.right B).comp (C.project A)
  have hc : ((sigma B i).comp f).comp A.left =
      B.right.comp (G.lift.shift i).toRingHom := by
    rw [RingHom.comp_assoc,show f = (C.right B).comp (C.project A) from rfl,
      RingHom.comp_assoc,C.project_left,(C.right_spec B).2,sigma_right]
  have hd : ((sigma B i).comp f).comp A.right =
      B.right.comp (G.lift.shift i).toRingHom := by
    rw [RingHom.comp_assoc,show f = (C.right B).comp (C.project A) from rfl,
      RingHom.comp_assoc,C.project_right,(C.right_spec B).2,sigma_right]
  let r : A.test.B →+* A.test.B := (collapseRight A).map
  have hs {a} (ha : r.comp a = A.right) :
      (f.comp ((sigma A i).comp r)).comp a = B.right.comp (G.lift.shift i).toRingHom := by
    rw [RingHom.comp_assoc a _ f,RingHom.comp_assoc a r (sigma A i),ha,sigma_right,
      ← RingHom.comp_assoc _ A.right f]
    have hf : f.comp A.right = B.right :=
      (congrArg (C.right B).comp (C.project_right A)).trans (C.right_spec B).2
    rw [hf]
  have h : Endpoints B.test G G B.right B.right :=
    ⟨B.endpoints.second,B.endpoints.second,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,
      B.endpoints.y,B.endpoints.y⟩
  have h' := shift_left (shift_right h i) i
  apply PDChart.Hom.ext
  apply (A.universal _ _ _ h').unique
  · exact ⟨((collapseRight A ≫ rightShift A i) ≫ toRight C A B).delta,
      ((collapseRight A ≫ rightShift A i) ≫ toRight C A B).ideal,
      hs (collapse_right A).1,hs (collapse_right A).2⟩
  · exact ⟨(toRight C A B ≫ rightShift B i).delta,
      (toRight C A B ≫ rightShift B i).ideal,hc,hd⟩

end Masullo.ADII.Scholze.TaylorCrystal
