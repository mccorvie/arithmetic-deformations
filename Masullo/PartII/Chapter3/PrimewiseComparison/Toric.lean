module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
public import Masullo.Bridges.Stacks.Envelope
import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeFunctoriality
import TauCeti.RingTheory.AdicCompletion.AlgHom
import Masullo.PartII.Chapter3.Prismatic.FrobeniusDivisibility
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! §II.3.7.1. Maps out of the completed toric and free crystalline envelopes.
Regularity of factorials on the target permits testing equality on polynomials. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline TauCeti TauCeti.DeltaRing

universe u

section

variable {p : ℕ} [Fact p.Prime] {S : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {f : S →+* P} {J : Ideal P} {hJ : S.ideal.map f ≤ J}
    (D : DividedPowerEnvelope S f J hJ)

local notation "R" => D.object.carrier
local notation:max "pI" T:arg => Ideal.span {(p : T)}
local notation "L" => AdicCompletion (pI R) R
local notation "k" => algebraMap R L

variable {T : Type u} [CommRing T] [hc : IsAdicComplete (Ideal.span {(p : T)}) T]
include hc

private theorem sec5_factorial_regular (hr : IsLeftRegular (p : T)) (n : ℕ) :
    IsSMulRegular T (n.factorial : T) :=
  IsSMulRegular.natCast_of_coprime_isUnit hr.isSMulRegular primeToUnit (Nat.factorial_ne_zero _)

/-- Any two ring maps to a p-complete, p-torsion-free ring are equal if
they agree on the presenting algebra. No PD structure on the target is required. -/
theorem completedPD_ext (hr : IsLeftRegular (p : T)) {g h : L →+* T}
    (he : (g.comp (k)).comp D.algebraMap.toRingHom = (h.comp (k)).comp D.algebraMap.toRingHom) :
    g = h := by
  have le (m : L →+* T) : (pI R).map (k) ≤ (pI T).comap m := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast]
  apply AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (le g) (le h)
  let A := DividedPowerRing.of T (factorialDvdPowIdeal T)
    (dividedPowersFactorialDvdPowIdeal (sec5_factorial_regular hr))
  have dp (m : R →+* T) : D.object.dividedPowers.IsDPMorphism A.dividedPowers m :=
    DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal _ _ m
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext D A (.mk' (dp (g.comp (k)))) (.mk' (dp (h.comp (k)))) ?_ he)
  apply DividedPowers.DPMorphism.ext
  funext x
  exact (congrArg (g.comp (k)) (RingHom.congr_fun D.algebraMap_comp x).symm).trans
    ((RingHom.congr_fun he (f x)).trans (congrArg (h.comp (k))
      (RingHom.congr_fun D.algebraMap_comp x)))

variable [DeltaRing p T]

/-- The precise test for extension to the completed envelope in a p-regular,
p-complete δ-ring. In the relative Frobenius construction the right hand
condition is a calculation on the twisted residue point. -/
theorem completedPD_lift_iff (hr : IsLeftRegular (p : T)) (b : P →+* T) :
    (∃! g : L →+* T, (g.comp (k)).comp D.algebraMap.toRingHom = b) ↔
      ∀ z ∈ J, (p : T) ∣ DeltaRing.frobenius p T (b z) := by
  constructor
  · rintro ⟨g, he, _⟩ z hz
    have hm := dp_pow_mem_prime (p := p) D.object.dividedPowers
      (D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz))
    have hp := Ideal.mem_map_of_mem (g.comp (k)) hm
    rw [Ideal.map_span, Set.image_singleton, map_natCast, map_pow, Ideal.mem_span_singleton] at hp
    rw [frobenius_apply, ← he]
    exact dvd_add hp (dvd_mul_right _ _)
  · intro hb
    let A := DividedPowerRing.of T (factorialDvdPowIdeal T)
      (dividedPowersFactorialDvdPowIdeal (sec5_factorial_regular hr))
    have hj : J.map b ≤ A.ideal := Ideal.map_le_iff_le_comap.mpr fun z hz =>
      mem_factorialDvdPowIdeal_of_dvd_frobenius hr primeToUnit (hb z hz)
    have ha : S.dividedPowers.IsDPMorphism A.dividedPowers (b.comp f) :=
      DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal _ _ _
    let a := DividedPowers.DPMorphism.mk' ha
    let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom f hJ) (IdealPair.Hom.ofDPMorphism a) :=
      ⟨IdealPair.Hom.ofRingHom b hj, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
    let q := (D.homEquiv A a).symm t
    have hq : q.val.toRingHom.comp D.algebraMap.toRingHom = b := by
      have h := congrArg Subtype.val ((D.homEquiv A a).apply_symm_apply t)
      rw [D.homEquiv_apply] at h
      exact congrArg IdealPair.Hom.toRingHom h
    let r : R →+* T := q.val.toRingHom
    have hl : (pI R).map r ≤ pI T := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
    let l := AdicCompletion.liftOfComplete r hl
    have he : (l.comp (k)).comp D.algebraMap.toRingHom = b := by
      rw [show l.comp (k) = r from RingHom.ext (AdicCompletion.liftOfComplete_algebraMap r hl)]
      exact hq
    exact ⟨l, he, fun m hm => completedPD_ext D hr (hm.trans he.symm)⟩

end

section

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : DividedPowerRing.{u}} {ι : Type u} [DeltaRing p S]
    {J : Ideal (MvPolynomial ι S)} {hJ : S.ideal.map MvPolynomial.C ≤ J}
    (D : DividedPowerEnvelope S MvPolynomial.C J hJ)
local notation "R" => D.object.carrier
local notation "L" => AdicCompletion (Ideal.span {(p : R)}) R
local notation "k" => algebraMap R L

/-- A test for δ-compatibility of maps from either completed envelope. It suffices
to check the base and the δ-values on the polynomial coordinates. -/
theorem completedPD_isDeltaMap [DeltaRing p L] {T : Type u} [CommRing T]
    [DeltaRing p T] [IsAdicComplete (Ideal.span {(p : T)}) T] (hr : IsLeftRegular (p : T))
    (g : L →+* T) (hb : IsDeltaMap p ((k).comp D.structureMap.toRingHom))
    (hg : IsDeltaMap p (g.comp ((k).comp D.structureMap.toRingHom)))
    (hx : ∀ j, let a := k (D.algebraMap.toRingHom (X j))
      g (delta p a) = delta p (g a)) : IsDeltaMap p g := by
  rw [isDeltaMap_iff_comp_frobenius (isLeftRegular_iff_isRegular.mp hr)]
  apply completedPD_ext D hr
  apply MvPolynomial.ringHom_ext
  · intro s
    have h : k (D.algebraMap.toRingHom (C s)) = ((k).comp D.structureMap.toRingHom) s :=
      congrArg (k) (RingHom.congr_fun D.algebraMap_comp s)
    exact (congrArg (g.comp (DeltaRing.frobenius p L)) h).trans
      (((congrArg g (hb.map_frobenius s)).symm.trans (hg.map_frobenius s)).trans
        (congrArg ((DeltaRing.frobenius p T).comp g) h.symm))
  · intro j
    simp only [RingHom.comp_apply, frobenius_apply, map_add, map_pow, map_mul, map_natCast, hx j]

end

section

variable (p : ℕ) (S : DividedPowerRing.{u}) {V : Type u} (J : Ideal (MvPolynomial V S))
local notation:max "hat" T:arg => AdicCompletion (Ideal.span {(p : T)}) T
local notation "r" => MvPolynomial.rename (R := S.carrier) (fun i : V => (i, (0 : ℕ)))
local notation "t" => MvPolynomial.rename (R := S.carrier) (id : V → V)
local notation "tor" => ambientEnvelope S MvPolynomial.C (J.map (AlgHom.toRingHom t))
local notation "free" => ambientEnvelope S MvPolynomial.C (J.map (AlgHom.toRingHom r))
local notation "Dt" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor)
local notation "Df" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)
local notation "kt" => algebraMap Dt (hat Dt)
local notation "kf" => algebraMap Df (hat Df)

private theorem sec5_prime_completion_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) :
    ∃ g : hat A →+* hat B, g.comp (algebraMap A (hat A)) = (algebraMap B (hat B)).comp f := by
  have hf : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap f.toIntAlgHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact (map_natCast f p).symm ▸ Ideal.mem_span_singleton_self (p : B)
  exact ⟨(AdicCompletion.mapₐ f.toIntAlgHom hf).toRingHom,
    RingHom.ext fun a => AdicCompletion.mapₐ_of f.toIntAlgHom hf a⟩

private theorem sec5_completion_retract {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) (s : B →+* A) (u : hat A →+* hat B) (v : hat B →+* hat A)
    (hu : u.comp (algebraMap A _) = (algebraMap B _).comp q)
    (hv : v.comp (algebraMap B _) = (algebraMap A _).comp s)
    (h : q.comp s = RingHom.id B) : u.comp v = RingHom.id (hat B) := by
  let I := Ideal.span {(p : B)}
  have hfg : I.FG := Submodule.fg_span_singleton _
  have hc : IsAdicComplete (I.map (algebraMap B (hat B))) (hat B) :=
    (IsAdicComplete.map_algebraMap_iff I (hat B)).mpr (AdicCompletion.isAdicComplete hfg)
  have le (l : hat B →+* hat B) :
      I.map (algebraMap B (hat B)) ≤ (I.map (algebraMap B (hat B))).comap l := by
    simp only [← Ideal.map_le_iff_le_comap, I, Ideal.map_span, Set.image_singleton, map_natCast,
      le_refl]
  apply AdicCompletion.ringHom_ext hfg (le _) (le _)
  rw [RingHom.comp_assoc, hv, ← RingHom.comp_assoc, hu, RingHom.comp_assoc, h,
    RingHom.comp_id, RingHom.id_comp]

/-- Specialization to the toric variables and its section, before and after
completion. The section is a ring map and is used only on underlying modules. -/
theorem toric_specialization :
    let σ : MvPolynomial (V × ℕ) S →ₐ[S] MvPolynomial V S :=
      MvPolynomial.aeval fun ij => if ij.2 = 0 then MvPolynomial.X ij.1 else 0
    ∃ (q : Df →+* Dt) (qhat : hat Df →+* hat Dt) (s : Dt →+* Df) (shat : hat Dt →+* hat Df),
      DividedPowers.IsDPMorphism (free).object.dividedPowers (tor).object.dividedPowers q ∧
      q.comp (free).algebraMap.toRingHom = (tor).algebraMap.toRingHom.comp σ.toRingHom ∧
      qhat.comp (kf) = (kt).comp q ∧
      s.comp (tor).algebraMap.toRingHom = (free).algebraMap.toRingHom.comp (r).toRingHom ∧
      shat.comp (kt) = (kf).comp s ∧
      q.comp s = RingHom.id Dt ∧ qhat.comp shat = RingHom.id (hat Dt) := by
  intro σ
  have hr : σ.toRingHom.comp (r).toRingHom = (t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (congrArg σ ((r).commutes a)).trans ((σ.commutes a).trans ((t).commutes a).symm)
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, σ, MvPolynomial.aeval_X, ite_true, id_eq]
  have ht : (t).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · exact MvPolynomial.rename_C _
    · exact MvPolynomial.rename_X _
  have hC : σ.toRingHom.comp MvPolynomial.C = MvPolynomial.C := RingHom.ext σ.commutes
  have hrC : (r).toRingHom.comp MvPolynomial.C = MvPolynomial.C := RingHom.ext (r).commutes
  let K := S.ideal.map (MvPolynomial.C (σ := V))
  let H := S.ideal.map (MvPolynomial.C (σ := V × ℕ))
  have hj : ((J.map (r).toRingHom) ⊔ H).map σ.toRingHom ≤ J.map (t).toRingHom ⊔ K := by
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map, hr, hC]
  have hk : ((J.map (t).toRingHom) ⊔ K).map (r).toRingHom ≤ J.map (r).toRingHom ⊔ H := by
    rw [ht, Ideal.map_id, Ideal.map_sup, Ideal.map_map, hrC]
  let m := envelopeIdealMap (free) (tor) σ.toRingHom hj hC
  let n := envelopeIdealMap (tor) (free) (r).toRingHom hk hrC
  have hm : m.val.toRingHom.comp (free).algebraMap.toRingHom =
      (tor).algebraMap.toRingHom.comp σ.toRingHom :=
    RingHom.ext (envelopeIdealMap_algebraMap (free) (tor) σ.toRingHom hj hC)
  have hn : n.val.toRingHom.comp (tor).algebraMap.toRingHom =
      (free).algebraMap.toRingHom.comp (r).toRingHom :=
    RingHom.ext (envelopeIdealMap_algebraMap (tor) (free) (r).toRingHom hk hrC)
  obtain ⟨qhat, hq⟩ := sec5_prime_completion_map p m.val.toRingHom
  obtain ⟨shat, hs⟩ := sec5_prime_completion_map p n.val.toRingHom
  have he : m.val.toRingHom.comp n.val.toRingHom = RingHom.id Dt := by
    refine congrArg DividedPowers.DPMorphism.toRingHom
      (envelopeHom_ext (tor) (tor).object (m.val.comp n.val) (.id _) ?_ ?_)
    · apply DividedPowers.DPMorphism.ext
      funext a
      exact (congrArg m.val.toRingHom (envelopeIdealMap_structureMap _ _ _ hk hrC a)).trans
        (envelopeIdealMap_structureMap _ _ _ hj hC a)
    · apply RingHom.ext
      intro a
      exact (congrArg m.val.toRingHom (RingHom.congr_fun hn a)).trans
        ((RingHom.congr_fun hm ((r) a)).trans
          (congrArg (tor).algebraMap.toRingHom (RingHom.congr_fun (hr.trans ht) a)))
  refine ⟨_, qhat, _, shat, m.val.isDPMorphism, hm, hq, hn, hs, he, ?_⟩
  exact sec5_completion_retract p _ _ qhat shat hq hs he

variable [Fact p.Prime] [DeltaRing p S]

/-- The free shift and toric prescriptions are compatible with the completed
specialization. In particular the first jet term disappears on specialization. -/
theorem toric_specialization_delta (hf : IsLeftRegular (p : hat Df))
    (ht : IsLeftRegular (p : hat Dt)) (q : Df →+* Dt) (qhat : hat Df →+* hat Dt)
    (hq : qhat.comp (kf) = (kt).comp q) :
    let σ : MvPolynomial (V × ℕ) S →ₐ[S] MvPolynomial V S :=
      MvPolynomial.aeval fun ij => if ij.2 = 0 then MvPolynomial.X ij.1 else 0
    let xf := fun i j => kf ((free).algebraMap.toRingHom (MvPolynomial.X (i,j)))
    let xt := fun i => kt ((tor).algebraMap.toRingHom (MvPolynomial.X i))
    q.comp (free).algebraMap.toRingHom = (tor).algebraMap.toRingHom.comp σ.toRingHom →
    ∃ (δf : DeltaRing p (hat Df)) (δt : DeltaRing p (hat Dt)),
      letI := δf
      letI := δt
      IsDeltaMap p ((kf).comp (free).structureMap.toRingHom) ∧
      IsDeltaMap p ((kt).comp (tor).structureMap.toRingHom) ∧
      (∀ i j, δf.delta (xf i j) = xf i (j+1)) ∧ (∀ i, δt.delta (xt i) = 0) ∧
      IsDeltaMap p qhat ∧ ∀ i, qhat ((xf i 0) ^ p + p * xf i 1) = (xt i) ^ p := by
  intro σ xf xt hp
  obtain ⟨δf, hbf, hxf, _⟩ := pdEnvelope_delta (free) hf (fun ij => xf ij.1 (ij.2+1))
  obtain ⟨δt, hbt, hxt, _⟩ := pdEnvelope_delta (tor) ht (fun _ => 0)
  let := δf
  let := δt
  have he (z) : qhat (kf ((free).algebraMap.toRingHom z)) =
      kt ((tor).algebraMap.toRingHom (σ z)) :=
    (RingHom.congr_fun hq _).trans (congrArg (kt) (RingHom.congr_fun hp z))
  have hc : qhat.comp ((kf).comp (free).structureMap.toRingHom) =
      (kt).comp (tor).structureMap.toRingHom := by
    rw [← (free).algebraMap_comp, ← (tor).algebraMap_comp]
    apply RingHom.ext
    intro b
    exact (he (MvPolynomial.C b)).trans
      (congrArg ((kt).comp (tor).algebraMap.toRingHom) (σ.commutes b))
  have hz (i j) : qhat (xf i j) = if j = 0 then xt i else 0 := by
    have e := he (MvPolynomial.X (i,j))
    by_cases hj : j = 0 <;> simpa only [xf, xt, σ, MvPolynomial.aeval_X, hj, ite_true,
      ite_false, map_zero] using e
  have hδ (i j) : delta p (xf i j) = xf i (j+1) := hxf (i,j)
  refine ⟨δf, δt, hbf, hbt, hδ, hxt, ?_, fun i => ?_⟩
  · let I := Ideal.span {(p : Dt)}
    have h : IsAdicComplete (I.map (kt)) (hat Dt) :=
      (IsAdicComplete.map_algebraMap_iff I (hat Dt)).mpr
        (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
    apply completedPD_isDeltaMap (free) ht qhat hbf (hc.symm ▸ hbt)
    rintro ⟨i,j⟩
    have hw (i) : delta p (xt i) = 0 := hxt i
    exact (congrArg qhat (hδ i j)).trans (by
      rw [hz, ite_eq_right (Nat.succ_ne_zero _), hz]
      split
      · exact (hw i).symm
      · exact delta_zero.symm)
  · rw [map_add, map_mul, map_pow, hz, hz, ite_eq_left rfl, ite_eq_right one_ne_zero, mul_zero, add_zero]

end

end Masullo.ADIV.PrimeComparison
