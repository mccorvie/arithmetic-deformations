module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairDilation

/-! Complete I.3.5.6.1. Retractions to the two copies of the single
chart and their compatibility with right dilations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory MixedTest
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {G : ZFrame d R} (A : MixedTest G G p)

theorem endo_ext (f g : pair A ⟶ pair A)
    (h₁ : f.map.comp A.left = g.map.comp A.left)
    (h₂ : f.map.comp A.right = g.map.comp A.right) : f = g := by
  have h : Endpoints A.test G G (g.map.comp A.left) (g.map.comp A.right) := by
    have hd : DeltaRing.IsDeltaMap p (show A.test.B →+* A.test.B from g.map) := g.delta
    refine ⟨(congrArg g.map A.endpoints.first).trans g.toric,
      (congrArg g.map A.endpoints.second).trans g.toric,?_,?_,?_⟩
    · intro r
      erw [RingHom.comp_apply,RingHom.comp_apply,← map_sub]
      exact g.ideal (A.endpoints.agree r)
    · intro i
      erw [RingHom.comp_apply,← hd.map_delta,A.endpoints.x,map_zero]
    · intro i
      erw [RingHom.comp_apply,← hd.map_delta,A.endpoints.y,map_zero]
  apply PDChart.Hom.ext
  apply (A.universal _ _ _ h).unique
  · exact ⟨f.delta,f.ideal,h₁,h₂⟩
  · exact ⟨g.delta,g.ideal,rfl,rfl⟩

def collapseLeft : pair A ⟶ pair A := by
  have h : Endpoints A.test G G A.left A.left :=
    ⟨A.endpoints.first,A.endpoints.first,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,
      A.endpoints.x,A.endpoints.x⟩
  obtain ⟨hd,hi,hl,_⟩ := A.toTest_spec h
  refine ⟨A.toTest h,hd,hi,?_,?_⟩
  · exact (congrArg (A.toTest h) A.endpoints.first.symm).trans
      ((RingHom.congr_fun hl _).trans A.endpoints.first)
  · intro x
    change A.toTest h (A.left x) - A.left x ∈ A.test.J
    rw [← RingHom.comp_apply,hl,sub_self]
    exact Ideal.zero_mem _

def collapseRight : pair A ⟶ pair A := by
  have h : Endpoints A.test G G A.right A.right :=
    ⟨A.endpoints.second,A.endpoints.second,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,
      A.endpoints.y,A.endpoints.y⟩
  obtain ⟨hd,hi,hl,_⟩ := A.toTest_spec h
  refine ⟨A.toTest h,hd,hi,?_,?_⟩
  · exact (congrArg (A.toTest h) A.endpoints.first.symm).trans
      ((RingHom.congr_fun hl _).trans A.endpoints.second)
  · intro x
    change A.toTest h (A.left x) - A.left x ∈ A.test.J
    rw [← RingHom.comp_apply,hl,← neg_sub]
    exact neg_mem (A.endpoints.agree _)

theorem collapse_left :
    (collapseLeft A).map.comp A.left = A.left ∧ (collapseLeft A).map.comp A.right = A.left :=
  (A.toTest_spec (show Endpoints A.test G G A.left A.left from
    ⟨A.endpoints.first,A.endpoints.first,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,
      A.endpoints.x,A.endpoints.x⟩)).2.2

theorem collapse_right :
    (collapseRight A).map.comp A.left = A.right ∧ (collapseRight A).map.comp A.right = A.right :=
  (A.toTest_spec (show Endpoints A.test G G A.right A.right from
    ⟨A.endpoints.second,A.endpoints.second,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,
      A.endpoints.y,A.endpoints.y⟩)).2.2

theorem collapse_shift (i : Fin d) : collapseLeft A ≫ rightShift A i = collapseLeft A := by
  apply endo_ext A
  · exact (congrArg (sigma A i).comp (collapse_left A).1).trans
      ((sigma_left A i).trans (collapse_left A).1.symm)
  · exact (congrArg (sigma A i).comp (collapse_left A).2).trans
      ((sigma_left A i).trans (collapse_left A).2.symm)

theorem rightShift_comm (i j : Fin d) :
    rightShift A i ≫ rightShift A j = rightShift A j ≫ rightShift A i := by
  apply endo_ext A
  · change ((sigma A j).comp (sigma A i)).comp A.left =
      ((sigma A i).comp (sigma A j)).comp A.left
    rw [RingHom.comp_assoc,sigma_left,sigma_left,RingHom.comp_assoc,sigma_left,sigma_left]
  · change ((sigma A j).comp (sigma A i)).comp A.right =
      ((sigma A i).comp (sigma A j)).comp A.right
    have hs (i j : Fin d) :
        ((sigma A i).comp (sigma A j)).comp A.right =
          A.right.comp ((G.lift.shift i).toRingHom.comp (G.lift.shift j).toRingHom) := by
      rw [RingHom.comp_assoc,sigma_right,← RingHom.comp_assoc,sigma_right,RingHom.comp_assoc]
    rw [hs,hs]
    exact congrArg A.right.comp (RingHom.ext (G.lift.shift_commute j i))

end Masullo.ADII.Scholze.TaylorCrystal
