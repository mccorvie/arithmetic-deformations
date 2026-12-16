module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Prime

/-! Complete I.3.5.3.1, p. 102. Lift substitutions to the uncompleted
delta envelopes. Only preservation of the ideal enlarged by h is needed. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory TauCeti TauCeti.DeltaRing PeriodEnvelope
local notation "S" => Polynomial ℤ

variable (p : Nat.Primes)
local instance factLift : Fact p.val.Prime := ⟨p.property⟩
variable {P R : Type} [CommRing P] [Algebra S P] [CommRing R] [Algebra S R] (V : Setup P R)
  {P' R' : Type} [CommRing P'] [Algebra S P'] [CommRing R'] [Algebra S R'] (W : Setup P' R')
local notation "VtoW" => PresentationMap (Presentation.toAmbient (Setup.toPresentation V)) (Presentation.J (Setup.toPresentation V))
  (Presentation.toAmbient (Setup.toPresentation W)) (Presentation.J (Setup.toPresentation W))

private theorem divides_adams {x : P} (hx : x ∈ V.toPresentation.J ⊔
    Ideal.span {algebraMap S P h}) :
    algebraMap P (V.E p) (algebraMap S P (qInt p.val)) ∣
      algebraMap P (V.E p) (V.lambda.adams p.val x) := by
  let φ := V.special.adamsRingHom (n := p.val) p.property.ne_zero
  let g := (algebraMap P (V.E p)).comp φ
  let b := algebraMap P (V.E p) (algebraMap S P (qInt p.val))
  have he (a : P) : φ a = V.lambda.adams p.val a :=
    congrFun (V.special.coe_adamsRingHom p.property.ne_zero) a
  rw [← he]
  change b ∣ g x
  suffices hh : V.toPresentation.J ⊔ Ideal.span {algebraMap S P h} ≤
      (Ideal.span {b}).comap g from Ideal.mem_span_singleton.mp (hh hx)
  refine sup_le ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [← show Ideal.span (Set.range V.x) = V.toPresentation.J from V.generates]
    apply Ideal.span_le.mpr
    rintro _ ⟨s, rfl⟩
    apply Ideal.mem_span_singleton.mpr
    exact ⟨V.generator p s, (congrArg (algebraMap P (V.E p)) (he _)).trans
      (V.mul_generator p s).symm⟩
  · have hm : h * qInt p.val = Polynomial.X ^ p.val - 1 := by
      rw [h, qInt_eq_sum, mul_geom_sum]
    have hφ : φ (algebraMap S P h) = algebraMap S P (h * qInt p.val) := by
      rw [hm, h, map_sub, map_one, map_sub φ, map_one φ, he, V.adams_q _ p.property.ne_zero,
        map_sub, map_one, map_pow]
    apply Ideal.mem_span_singleton.mpr
    change b ∣ algebraMap P (V.E p) (φ (algebraMap S P h))
    rw [hφ, map_mul, map_mul]
    exact dvd_mul_left _ _

/-- Uncompleted delta lifts exist even for substitutions that only
preserve the special fibre. -/
theorem exists_lift (f : VtoW) :
    ∃ g : V.E p →+* W.E p, IsDeltaMap p.val g ∧
      g.comp (algebraMap P (V.E p)) = (algebraMap P' (W.E p)).comp f.toRingHom := by
  let := V.toAmbient.deltaRing p
  let := W.toAmbient.deltaRing p
  let a := (algebraMap P' (W.E p)).comp f.toRingHom
  let := a.toAlgebra
  have ha : IsDeltaMap p.val (algebraMap P (W.E p)) :=
    (W.coeff_isDeltaMap p).comp (presentation_delta p f)
  have hd (s : V.indices) : algebraMap P (W.E p) (algebraMap S P (qInt p.val)) ∣
      algebraMap P (W.E p) (V.lambda.adams p.val (V.x s)) := by
    have hx : V.x s ∈ V.toPresentation.J := by
      rw [← show Ideal.span (Set.range V.x) = V.toPresentation.J from V.generates]
      exact Ideal.subset_span ⟨s, rfl⟩
    change algebraMap P' (W.E p) (f.toRingHom _) ∣
      algebraMap P' (W.E p) (f.toRingHom (V.lambda.adams p.val (V.x s)))
    rw [f.over]
    have ht : f.toRingHom (V.lambda.adams p.val (V.x s)) =
        W.lambda.adams p.val (f.toRingHom (V.x s)) := f.toPreLambdaHom.map_adams _ _
    rw [ht]
    exact divides_adams p W (f.carries (Ideal.mem_sup_left hx))
  choose u hu using hd
  obtain ⟨g, ⟨hg, _⟩, _⟩ := V.existsUnique_deltaLift p (W.E p) ha u (fun s => (hu s).symm)
  exact ⟨g.toRingHom, hg, RingHom.ext g.commutes⟩

/-- Two delta maps agreeing on coefficients agree on the free quotient
as soon as the target q-integer acts regularly. -/
theorem lift_unique {T : Type} [CommRing T] [DeltaRing p.val T]
    (f g : V.E p →+* T) (hf : IsDeltaMap p.val f) (hg : IsDeltaMap p.val g)
    (he : f.comp (algebraMap P (V.E p)) = g.comp (algebraMap P (V.E p)))
    (hr : IsRegular (f (algebraMap P (V.E p) (algebraMap S P (qInt p.val))))) : f = g := by
  let := V.toAmbient.deltaRing p
  let := (f.comp (algebraMap P (V.E p))).toAlgebra
  let a : V.E p →ₐ[P] T := { f with commutes' := fun _ => rfl }
  let b : V.E p →ₐ[P] T := { g with commutes' := RingHom.congr_fun he.symm }
  have hd : IsDeltaMap p.val (algebraMap P T) := hf.comp (V.coeff_isDeltaMap p)
  have hm (u : V.E p →ₐ[P] T) (s : V.indices) :
      algebraMap P T (algebraMap S P (qInt p.val)) * u (V.generator p s) =
      algebraMap P T (V.lambda.adams p.val (V.x s)) := by
    rw [← u.commutes, ← map_mul, V.mul_generator, u.commutes]
  have hab : a = b := (V.existsUnique_deltaLift p T hd _ (hm a)).unique
    ⟨hf, fun _ => rfl⟩ ⟨hg, fun s => hr.left ((hm b s).trans (hm a s).symm)⟩
  exact congrArg AlgHom.toRingHom hab

local notation "EV" => CommAlgCat.of P (V.E p)
local notation "EW" => CommAlgCat.of P' (W.E p)
local notation "FV" => primeCompletion p EV
local notation "FW" => primeCompletion p EW
/-- The dense map from the free delta envelope to its p-factor. -/
@[expose] def inclusion : V.E p →+* FV :=
  algebraMap EV (AdicCompletion (primeIdeal p EV) EV)
local notation "ιV" => inclusion p V
local notation "ιW" => inclusion p W

/-- The lift agrees with the canonical completed substitution on
the dense image of the free delta envelope. -/
theorem lift_complete (hv : V.indices.Finite) (hw : W.indices.Finite)
    (f : VtoW) (g : V.E p →+* W.E p) (hg : IsDeltaMap p.val g)
    (hc : g.comp (algebraMap P (V.E p)) = (algebraMap P' (W.E p)).comp f.toRingHom) :
    (factorSubstitution p V W hv hw f).comp ιV = (ιW).comp g := by
  let := primeCompletionDelta p EV
  let := primeCompletionDelta p EW
  have hi : IsDeltaMap p.val ιV :=
    delta_of (show (p.val : EV) ∈ primeIdeal p EV from Ideal.subset_span (Set.mem_insert _ _))
  have hj : IsDeltaMap p.val ιW :=
    delta_of (show (p.val : EW) ∈ primeIdeal p EW from Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨hd, _, he, _⟩ := factorSubstitution_spec p V W hv hw f
  have hV : (ιV).comp (algebraMap P (V.E p)) = algebraMap P FV :=
    (IsScalarTower.algebraMap_eq P EV (AdicCompletion (primeIdeal p EV) EV)).symm
  have hW : (ιW).comp (algebraMap P' (W.E p)) = algebraMap P' FW :=
    (IsScalarTower.algebraMap_eq P' EW (AdicCompletion (primeIdeal p EW) EW)).symm
  refine lift_unique p V _ _ (hd.comp hi) (hj.comp hg) ?_ ?_
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, hV, hc, ← RingHom.comp_assoc, hW, he]
  · have hq := RingHom.congr_fun ((RingHom.comp_assoc (algebraMap P (V.E p)) ιV (factorSubstitution p V W hv hw f)).trans
        ((congrArg (factorSubstitution p V W hv hw f).comp hV).trans he)) (algebraMap S P (qInt p.val))
    rw [RingHom.comp_apply (algebraMap P' FW), f.over] at hq
    rw [← RingHom.comp_apply, hq]
    have ht : algebraMap P' FW (algebraMap S P' (qInt p.val)) =
        QCrys.qInteger (algebraMap P' FW (algebraMap S P' Polynomial.X)) p.val := by
      rw [qInt_eq_sum, QCrys.qInteger_eq_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow]
    rw [ht]
    exact (W.primeFactor_qPD p hw).1

end Masullo.ADII.Scholze.ToricNerve
