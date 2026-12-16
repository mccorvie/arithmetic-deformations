module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.EnvelopePoint
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.EtalePoint
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SingleTest

/-! Complete I.3.5.7, p. 112. The universal mixed pair inherits
the division bound from a completed extension of a single chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MixedTest
open scoped TensorProduct
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- Lift the missing endpoint and compare its specialization using étale uniqueness. -/
theorem lift_endpoint {T U : PDTest p}
    (f : T.B →+* U.B) (hq : f T.q = U.q)
    (b : Ah(R) →+* T.B) (hb : Endpoints T G G b b)
    (a : Ah(R) →+* U.B) (ha : Endpoints U F G a (f.comp b))
    (M : EnvelopePoint f (fun i => b (F.lift.t i)) (fun i => a (F.lift.t i))) :
    ∃ l : Ah(R) →+* M.V.B, Endpoints M.V F G l (M.j.comp b) ∧
      M.g.comp l = a ∧ ∀ i, l (F.lift.t i) = M.t i := by
  have hq' : (M.j.comp b) (algebraMap S Ah(R) Polynomial.X) = M.V.q :=
    (congrArg M.j hb.first).trans M.jq
  obtain ⟨l,hl,ht,hb'⟩ := point_lift F M.V (M.j.comp b) hq' M.t M.ti
  have hd (i) : delta p (l (F.lift.t i)) = 0 := by rw [ht,M.td]
  have hy (i) : delta p ((M.j.comp b) (G.lift.t i)) = 0 := by
    rw [RingHom.comp_apply, ← M.jd.map_delta,hb.x,map_zero]
  refine ⟨l,⟨hl,hq',hb',hd,hy⟩,?_,ht⟩
  have hgg : M.g M.V.q = U.q := by
    rw [← M.jq, ← RingHom.comp_apply, M.gj,hq]
  have hc (i) : (M.g.comp l) (F.lift.t i) = a (F.lift.t i) := by
    rw [RingHom.comp_apply,ht,M.gt]
  apply Endpoints.eq_of_coordinates _ hc
  refine ⟨(congrArg M.g hl).trans hgg,ha.first,?_,fun i => by rw [hc,ha.x],ha.x⟩
  intro x
  have h := M.gi _ (hb' x)
  rw [map_sub,RingHom.comp_apply,← RingHom.comp_apply M.g M.j,M.gj] at h
  exact (show M.g (l x) - a x ∈ U.J from by
    rw [← sub_sub_sub_cancel_right _ _ (f (b x))]
    exact U.J.sub_mem h (ha.agree x))

theorem pair_bound (A : MixedTest F G p) :
    DivisionBound (I(A.test)) (QCrys.qInteger A.test.q p) := by
  obtain ⟨T,b,f,hT,hb,hf,hfb⟩ := single_test G A.test A.right A.endpoints.second A.endpoints.y
  have hq : f T.q = A.test.q := by
    rw [← hb.first, ← RingHom.comp_apply,hfb,A.endpoints.second]
  have ha : Endpoints A.test F G A.left (f.comp b) := hfb.symm ▸ A.endpoints
  obtain ⟨M,_⟩ := envelope_point f (fun i => b (F.lift.t i))
    (fun i => A.left (F.lift.t i)) hT hf hq ha.x (fun i => ha.agree _)
  obtain ⟨l,hl,hgl,_⟩ := lift_endpoint f hq b hb A.left ha M
  obtain ⟨v,⟨vd,vi,vl,vr⟩,_⟩ := A.universal _ _ _ hl
  have vq : v A.test.q = M.V.q := by
    rw [← A.endpoints.first, ← RingHom.comp_apply, vl, hl.first]
  apply divisionBound_retract v M.g vq _ M.bound
  apply (A.universal _ _ _ A.endpoints).unique
  · refine ⟨M.gd.comp vd, fun _ hx => M.gi _ (vi hx), ?_, ?_⟩
    · rw [RingHom.comp_assoc,vl,hgl]
    · rw [RingHom.comp_assoc,vr,← RingHom.comp_assoc,M.gj,hfb]
  · exact ⟨⟨fun _ => rfl⟩,le_rfl,rfl,rfl⟩

end Masullo.ADII.Scholze.TaylorCrystal.Relative
