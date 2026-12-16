module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Chart
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Retraction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FinitePresentation

/-! Complete I.3.5.6.1. Relative presentation of the actual mixed pair
over the second chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  (C : Chart G p) (A : MixedTest F G p)
local notation "c(" F "," C ")" => (fun i => Chart.a C (EtaleFrame.t (ZFrame.lift F) i))
local notation "x(" F "," A ")" => (fun i => MixedTest.left A (EtaleFrame.t (ZFrame.lift F) i))
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "Q(" T "," c ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T) ⧸
  integral (PDTest.preg T) (PDTest.q T) c
local notation "D(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))

theorem Chart.right_q {f : C.T.B →+* A.test.B} (hf : f.comp C.a = A.right) :
    f C.T.q = A.test.q :=
  (congrArg f C.point.first.symm).trans ((RingHom.congr_fun hf _).trans A.endpoints.second)

theorem Chart.pair_iso (f : C.T.B →+* A.test.B) (hf : IsDeltaMap p f)
    (hfa : f.comp C.a = A.right) :
    ∃ e : D(C.T,c(F,C)) ≃+* A.test.B, e.toRingHom.comp (poly C.T (c(F,C))) =
      evaluate f (c(F,C)) (x(F,A)) := by
  have hq := C.right_q A hfa
  have ha : Endpoints A.test F G A.left (f.comp C.a) := hfa.symm ▸ A.endpoints
  have := C.noeth
  obtain ⟨M,hu⟩ := envelope_point f (c(F,C)) (x(F,A))
    (divisionBound_noetherian _ _ C.T.regular) hf hq ha.x (fun i => ha.agree _)
  obtain ⟨l,hl,hgl,ht⟩ := lift_endpoint f hq C.a C.point A.left ha M
  obtain ⟨v,⟨vd,vi,vl,vr⟩,_⟩ := A.universal _ _ _ hl
  have vq : v A.test.q = M.V.q :=
    (congrArg v A.endpoints.first.symm).trans ((RingHom.congr_fun vl _).trans hl.first)
  have vf : v.comp f = M.j := by
    apply C.ext (U := M.V) _ _ ((congrArg v hq).trans vq)
    rw [RingHom.comp_assoc,hfa,vr]
  have hvg : v.comp M.g = RingHom.id _ := by
    apply hu _ (vd.comp M.gd)
    · rw [RingHom.comp_assoc,M.gj,vf]
    · intro i
      rw [RingHom.comp_apply,M.gt]
      exact (RingHom.congr_fun vl _).trans (ht i)
  have hgv : M.g.comp v = RingHom.id _ := by
    apply (A.universal _ _ _ A.endpoints).unique
    · refine ⟨M.gd.comp vd, fun _ hx => M.gi _ (vi hx), ?_, ?_⟩
      · rw [RingHom.comp_assoc,vl,hgl]
      · rw [RingHom.comp_assoc,vr,← RingHom.comp_assoc,M.gj,hfa]
    · exact ⟨⟨fun _ => rfl⟩,le_rfl,rfl,rfl⟩
  have bij := Function.bijective_iff_has_inverse.mpr
    (show ∃ g, Function.LeftInverse g M.g ∧ Function.RightInverse g M.g from
      ⟨v,RingHom.congr_fun hvg,RingHom.congr_fun hgv⟩)
  exact ⟨M.ring.trans (RingEquiv.ofBijective M.g bij),M.eval⟩

end Masullo.ADII.Scholze.TaylorCrystal
