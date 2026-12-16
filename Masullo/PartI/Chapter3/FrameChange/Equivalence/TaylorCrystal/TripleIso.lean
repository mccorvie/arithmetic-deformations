module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Retraction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TripleMap

/-! Complete I.3.5.7, p. 112. The actual mixed triple represents
adjoining the missing chart to the universal pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MixedTest
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
local notation "c(" F "," A ")" => (fun i => MixedTest.left A (EtaleFrame.t (ZFrame.lift F) i))
local notation "x(" E ")" => (fun i => MixedTriple.left E (F.lift.t i))
local notation "f(" A "," E ")" => MixedTest.toTest A (MixedTriple.bc E)
local notation "L(" T "," c ")" => integral (PDTest.preg T) (PDTest.q T) c
local notation "Q(" T "," c ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T) ⧸ L(T,c)
local notation "D(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))

private theorem comparison (M : EnvelopePoint (f(A,E)) (c(F,A)) (x(E)))
    (hu : ∀ v : M.V.B →+* M.V.B, IsDeltaMap p v → v.comp M.j = M.j →
      (∀ i, v (M.t i) = M.t i) → v = RingHom.id _) :
    Function.Bijective M.g := by
  obtain ⟨hd,hi,ha,hb⟩ := A.toTest_spec E.bc
  have hq : A.toTest E.bc A.test.q = E.test.q := (includePair A E).toric
  have ha' : Endpoints E.test F G E.left ((A.toTest E.bc).comp A.left) := by
    rw [ha]; exact E.ab
  have hg : Endpoints A.test G G A.left A.left :=
    ⟨A.endpoints.first,A.endpoints.first,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,
      A.endpoints.x,A.endpoints.x⟩
  obtain ⟨l,hl,hgl,ht⟩ := lift_endpoint (A.toTest E.bc) hq A.left hg E.left ha' M
  have ji : A.test.J ≤ M.V.J.comap M.j := fun z hz => M.ji z hz (hi hz)
  have hj : Endpoints M.V G H (M.j.comp A.left) (M.j.comp A.right) := by
    refine ⟨hl.second,?_,?_,hl.y,?_⟩
    · rw [RingHom.comp_apply,A.endpoints.second,M.jq]
    · intro z
      rw [RingHom.comp_apply,RingHom.comp_apply,← map_sub]
      exact ji (A.endpoints.agree z)
    · intro i
      rw [RingHom.comp_apply,← M.jd.map_delta,A.endpoints.y,map_zero]
  obtain ⟨v,⟨vd,vi,vl,vm,vr⟩,_⟩ := E.universal _ _ _ _ hl hj
  have vg : (v.comp (A.toTest E.bc)) = M.j := by
    apply (A.universal _ _ _ hj).unique
    · refine ⟨vd.comp hd,fun _ hz => vi (hi hz),?_,?_⟩
      · rw [RingHom.comp_assoc,ha,vm]
      · rw [RingHom.comp_assoc,hb,vr]
    · exact ⟨M.jd,ji,rfl,rfl⟩
  have hvg : v.comp M.g = RingHom.id _ := by
    apply hu _ (vd.comp M.gd)
    · rw [RingHom.comp_assoc,M.gj,vg]
    · intro i
      rw [RingHom.comp_apply,M.gt]
      exact (RingHom.congr_fun vl _).trans (ht i)
  have hgv : M.g.comp v = RingHom.id _ := by
    apply (E.universal _ _ _ _ E.ab E.bc).unique
    · refine ⟨M.gd.comp vd,fun _ hz => M.gi _ (vi hz),?_,?_,?_⟩
      · rw [RingHom.comp_assoc,vl,hgl]
      · rw [RingHom.comp_assoc,vm,← RingHom.comp_assoc,M.gj,ha]
      · rw [RingHom.comp_assoc,vr,← RingHom.comp_assoc,M.gj,hb]
    · exact ⟨⟨fun _ => rfl⟩,le_rfl,rfl,rfl,rfl⟩
  exact Function.bijective_iff_has_inverse.mpr
    ⟨v,RingHom.congr_fun hvg,RingHom.congr_fun hgv⟩

/-- The integral comparison is an isomorphism, with the prescribed
values on every polynomial, prior to any reduction. -/
theorem triple_iso :
    ∃ e : D(A.test,c(F,A)) ≃+* E.test.B, e.toRingHom.comp (poly A.test (c(F,A))) =
      tripleEval A E := by
  have hq : A.toTest E.bc A.test.q = E.test.q := (includePair A E).toric
  have hc (i) : E.left (F.lift.t i) - A.toTest E.bc (A.left (F.lift.t i)) ∈ E.test.J := by
    rw [← RingHom.comp_apply,(A.toTest_spec E.bc).2.2.1]
    exact E.ab.agree _
  obtain ⟨M,hu⟩ := envelope_point (A.toTest E.bc) (c(F,A)) (x(E)) (pair_bound A)
    (A.toTest_spec E.bc).1 hq E.ab.x hc
  exact ⟨M.ring.trans (RingEquiv.ofBijective M.g (comparison A E M hu)),M.eval⟩

end Masullo.ADII.Scholze.TaylorCrystal.Relative
