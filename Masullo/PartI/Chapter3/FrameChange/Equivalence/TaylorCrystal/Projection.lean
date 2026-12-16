module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Collapse

/-! Complete I.3.5.6.1. The right collapse is a split idempotent whose
image is stable under all right dilations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory MixedTest
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {G : ZFrame d R} (C : Chart G p) (A : MixedTest G G p)

theorem collapse_idempotent : collapseRight A ≫ collapseRight A = collapseRight A := by
  apply endo_ext A
  · exact (congrArg (collapseRight A).map.comp (collapse_right A).1).trans
      ((collapse_right A).2.trans (collapse_right A).1.symm)
  · exact congrArg (collapseRight A).map.comp (collapse_right A).2

theorem collapse_stable (i : Fin d) :
    collapseRight A ≫ rightShift A i ≫ collapseRight A = collapseRight A ≫ rightShift A i := by
  let r : A.test.B →+* A.test.B := (collapseRight A).map
  have hc : r.comp A.right = A.right := (collapse_right A).2
  have hu : r.comp ((sigma A i).comp A.right) = (sigma A i).comp A.right := by
    rw [sigma_right,← RingHom.comp_assoc,hc]
  have hs {a} (ha : r.comp a = A.right) :
      ((r.comp (sigma A i)).comp r).comp a = ((sigma A i).comp r).comp a := by
    rw [RingHom.comp_assoc,RingHom.comp_assoc,ha,RingHom.comp_assoc,ha]
    exact hu
  exact endo_ext A _ _ (hs (collapse_right A).1) (hs hc)

namespace Chart
@[expose] def project : A.test.B →+* C.T.B := A.toTest C.point

section
variable {l : ℕ} {H : ZFrame l R} (A : MixedTest H G p)

def right : C.T.B →+* A.test.B :=
  (C.exists_map A.right A.endpoints.second A.endpoints.y).choose

theorem right_spec : DeltaRing.IsDeltaMap p (C.right A) ∧ (C.right A).comp C.a = A.right :=
  (C.exists_map A.right A.endpoints.second A.endpoints.y).choose_spec

end

theorem project_left : (C.project A).comp A.left = C.a := (A.toTest_spec C.point).2.2.1
theorem project_right : (C.project A).comp A.right = C.a := (A.toTest_spec C.point).2.2.2

theorem project_q : C.project A A.test.q = C.T.q :=
  (congrArg (C.project A) A.endpoints.first.symm).trans
    ((RingHom.congr_fun (C.project_left A) _).trans C.point.first)

theorem split : (C.project A).comp (C.right A) = RingHom.id _ := by
  apply C.ext (U := C.T)
  · rw [RingHom.comp_apply,C.right_q A (C.right_spec A).2,C.project_q]
  · rw [RingHom.comp_assoc,(C.right_spec A).2,C.project_right,RingHom.id_comp]

theorem projection : (C.right A).comp (C.project A) = (collapseRight A).map := by
  have h : Endpoints A.test G G A.right A.right :=
    ⟨A.endpoints.second,A.endpoints.second,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,
      A.endpoints.y,A.endpoints.y⟩
  have hi : C.T.J ≤ A.test.J.comap (C.right A) := by
    rw [C.base,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_sub,map_one,
      C.right_q A (C.right_spec A).2]
    exact A.test.base
  apply (A.universal _ _ _ h).unique
  · refine ⟨(C.right_spec A).1.comp (A.toTest_spec C.point).1,
      fun _ hz => hi ((A.toTest_spec C.point).2.1 hz),?_,?_⟩
    · rw [RingHom.comp_assoc,C.project_left,(C.right_spec A).2]
    · rw [RingHom.comp_assoc,C.project_right,(C.right_spec A).2]
  · exact ⟨(collapseRight A).delta,(collapseRight A).ideal,collapse_right A⟩

end Chart
end Masullo.ADII.Scholze.TaylorCrystal
