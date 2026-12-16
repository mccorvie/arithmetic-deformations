module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RightMap

/-! Complete I.3.5.7, p. 112. Arrows from the single lift into
labelled tests and the induced action of the dilations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Chart
open TauCeti CategoryTheory MixedTest
open scoped TensorProduct
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {G : ZFrame e R} {H : ZFrame d R} (C : Chart G p)
  (A : MixedTest G G p) (B : MixedTest H G p) {T : PDChart R p}
local notation "Z" => Polynomial ℤ
local notation "Ah" => AdicCompletion (Ideal.span {algebraMap Z (Z ⊗[ℤ] R) h}) (Z ⊗[ℤ] R)

@[expose] def obj : PDChart R p := ⟨C.T,C.a,C.point.first⟩

theorem leg (a : Ah →+* T.test.B) (hq : a (algebraMap Z Ah Polynomial.X) = T.test.q)
    (ht : ∀ i, DeltaRing.delta p (a (G.lift.t i)) = 0)
    (hl : ∀ r, a r - T.lift r ∈ T.test.J) :
    ∃! f : C.obj ⟶ T, f.map.comp C.a = a := by
  obtain ⟨f,hf,hfa⟩ := C.exists_map a hq ht
  have hqf : f C.T.q = T.test.q :=
    (congrArg f C.point.first.symm).trans ((RingHom.congr_fun hfa _).trans hq)
  have hj : C.T.J ≤ T.test.J.comap f := by
    rw [C.base,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_sub,map_one,hqf]
    exact T.test.base
  let u : C.obj ⟶ T := ⟨f,hf,hj,hqf,fun x => by
    change f (C.a x) - T.lift x ∈ T.test.J
    rw [← RingHom.comp_apply,hfa]
    exact hl x⟩
  exact ⟨u,hfa,fun g hg => PDChart.Hom.ext (C.ext (U := T.test) g.map _ g.toric
    (hg.trans hfa.symm))⟩

@[expose] def projectionMap : pair A ⟶ C.obj :=
  ⟨C.project A,(A.toTest_spec C.point).1,(A.toTest_spec C.point).2.1,
    C.project_q A,fun x => by
      change C.project A (A.left x) - C.a x ∈ C.T.J
      rw [← RingHom.comp_apply,C.project_left,sub_self]
      exact C.T.J.zero_mem⟩

@[expose] def rightMap : C.obj ⟶ pair B :=
  ⟨C.right B,(C.right_spec B).1,by
      change C.T.J ≤ B.test.J.comap (C.right B)
      rw [C.base, Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_sub,map_one,
        C.right_q B (C.right_spec B).2]
      exact B.test.base,
    C.right_q B (C.right_spec B).2,fun x => by
      change C.right B (C.a x) - B.left x ∈ B.test.J
      rw [← RingHom.comp_apply,(C.right_spec B).2,← neg_sub]
      exact neg_mem (B.endpoints.agree _)⟩

theorem from_pair : C.projectionMap A ≫ C.rightMap B = toRight C A B := PDChart.Hom.ext rfl

@[expose] def dilate (i : Fin e) : C.obj ⟶ C.obj :=
  C.rightMap A ≫ rightShift A i ≫ C.projectionMap A

theorem dilate_lift (i : Fin e) :
    (C.dilate A i).map.comp C.a = C.a.comp (G.lift.shift i).toRingHom := by
  change (((C.project A).comp (sigma A i)).comp (C.right A)).comp C.a = _
  rw [RingHom.comp_assoc,(C.right_spec A).2,RingHom.comp_assoc,sigma_right,
    ← RingHom.comp_assoc,C.project_right]

theorem dial (i : Fin e) :
    C.projectionMap A ≫ C.dilate A i =
      (collapseRight A ≫ rightShift A i) ≫ C.projectionMap A := by
  rw [dilate,← Category.assoc,from_pair,toRight_self,Category.assoc]

end Masullo.ADII.Scholze.TaylorCrystal.Chart
