module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RestrictionIdeal

/-! Complete I.3.5.7, p. 112. Relative envelope with a prescribed
specialization to a mixed test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {p d : ℕ} [Fact p.Prime] {T U : PDTest p}
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "Q(" T "," c ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T) ⧸
  integral (PDTest.preg T) (PDTest.q T) c
local notation "D(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))

/-- The completed test, restricted along the evaluation at the specified new point. -/
structure EnvelopePoint (f : T.B →+* U.B) (c : Fin d → T.B) (x : Fin d → U.B) where
  V : PDTest p
  bound : DivisionBound (I(V)) (QCrys.qInteger V.q p)
  j : T.B →+* V.B
  jd : IsDeltaMap p j
  jq : j T.q = V.q
  ji : ∀ z ∈ T.J, f z ∈ U.J → j z ∈ V.J
  g : V.B →+* U.B
  gd : IsDeltaMap p g
  gi : ∀ z ∈ V.J, g z ∈ U.J
  gj : g.comp j = f
  t : Fin d → V.B
  td : ∀ i, delta p (t i) = 0
  gt : ∀ i, g (t i) = x i
  ti : ∀ i, t i - j (c i) ∈ V.J
  ring : D(T,c) ≃+* V.B
  eval : (g.comp ring.toRingHom).comp (poly T c) = evaluate f c x

/-- The lifted test may be chosen so that there are no nontrivial
δ-endomorphisms fixing the coefficients and toric coordinates. -/
theorem envelope_point (f : T.B →+* U.B) (c : Fin d → T.B) (x : Fin d → U.B)
    (h : DivisionBound (I(T)) (QCrys.qInteger T.q p))
    (hf : IsDeltaMap p f) (hq : f T.q = U.q) (hx : ∀ i, delta p (x i) = 0)
    (hc : ∀ i, x i - f (c i) ∈ U.J) :
    ∃ M : EnvelopePoint f c x,
      ∀ v : M.V.B →+* M.V.B, IsDeltaMap p v → v.comp M.j = M.j →
        (∀ i, v (M.t i) = M.t i) → v = RingHom.id _ := by
  let := completedDelta T c
  obtain ⟨g,hg,he⟩ := extension c f x hf hq hx hc
  have gj : g.comp (base T c) = f := RingHom.ext fun b =>
    (RingHom.congr_fun he (C b)).trans (evaluate_coeff f c x b)
  have gt (i) : g (poly T c (X (i,0))) = x i :=
    (RingHom.congr_fun he (X (i,0))).trans (evaluate_zero f c x i)
  let W := test T c h
  have gq : g W.q = U.q := (RingHom.congr_fun gj T.q).trans hq
  let V := restricted (T := W) (U := U) g hg gq
  have ji (z) (hz : z ∈ T.J) (hz' : f z ∈ U.J) : base T c z ∈ V.J := by
    refine ⟨preimage_map (U := W) (base T c) (base_delta T c) rfl hz, ?_⟩
    change g (base T c z) ∈ U.J
    rw [← RingHom.comp_apply,gj]
    exact hz'
  have ti (i) : poly T c (X (i,0)) - base T c (c i) ∈ V.J := by
    have heq : poly T c (X (i,0)) - base T c (c i) ∈
        QCrys.frobeniusPreimageIdeal p (base T c T.q) :=
      QCrys.mem_frobeniusPreimageIdeal.mpr ⟨_,(new_relation T c i).symm⟩
    refine ⟨heq,?_⟩
    change g (_ - _) ∈ U.J
    rw [map_sub,gt,← RingHom.comp_apply,gj]
    exact hc i
  refine ⟨⟨V,divisionBound_qInteger T c h,base T c,base_delta T c,rfl,ji,
    g,hg,fun _ hz => hz.2,gj,fun i => poly T c (X (i,0)),new_toric T c,gt,ti,
    RingEquiv.refl _, he⟩, ?_⟩
  intro v hv hb ht
  exact endo_eq T c v hv (RingHom.congr_fun hb) ht

end Masullo.ADII.Scholze.TaylorCrystal.Relative
