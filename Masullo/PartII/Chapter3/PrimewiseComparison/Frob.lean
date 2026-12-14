module

public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.DividedPowers.Padic.Canonical.Basic
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! §II.3.7.1. Frobenius on the completed crystalline envelopes. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open Crystalline TauCeti TauCeti.DeltaRing

universe u

section

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

/-- All integers prime to p become units after p-adic completion. -/
theorem primeToUnit [IsAdicComplete (Ideal.span {(p : R)}) R]
    (n : ℕ) (hn : p.Coprime n) : IsUnit (n : R) := by
  have h : IsCoprime (p : R) (n : R) := by
    simpa only [map_natCast] using hn.isCoprime.map (Int.castRingHom R)
  obtain ⟨a, b, h⟩ := h
  apply isUnit_of_mul_isUnit_right (x := b)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (Ideal.span {(p : R)})
  rw [← h, sub_add_cancel_right]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- Modulo p the p-th power of every element of a PD ideal vanishes. -/
theorem dp_pow_mem_prime {I : Ideal R} (γ : DividedPowers I) {x : R} (hx : x ∈ I) :
    x ^ p ∈ Ideal.span {(p : R)} := by
  rw [← γ.factorial_mul_dpow_eq_pow hx, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (Nat.dvd_factorial hp.out.pos le_rfl)) _

end

section

variable {p : ℕ} [Fact p.Prime] {S : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {f : S →+* P} {J : Ideal P} {hJ : S.ideal.map f ≤ J}
    (D : DividedPowerEnvelope S f J hJ)

local notation "R" => D.object.carrier
local notation:max "pI" T:arg => Ideal.span {(p : T)}
local notation "C" => AdicCompletion (pI R) R
local notation "i" => algebraMap R C

/-- A map of the presenting algebra sending the equations into pT extends
uniquely to a map taking the whole divided power ideal into pT, provided
T is p-complete and p-torsion-free. -/
theorem pdEnvelope_lift_prime {T : Type u} [CommRing T] [IsAdicComplete (pI T) T]
    (hr : IsLeftRegular (p : T)) (b : P →+* T) (hb : J.map b ≤ pI T) :
    ∃! g : R →+* T, g.comp D.algebraMap.toRingHom = b ∧ D.object.ideal.map g ≤ pI T := by
  have hu : ∀ n : ℕ, p.Coprime n → IsUnit (n : T) := primeToUnit
  let L := DividedPowerRing.of T (pI T) (TauCeti.DividedPowers.spanNatCast p hu)
  have hreg (n : ℕ) : IsSMulRegular T (n.factorial : T) :=
    IsSMulRegular.natCast_of_coprime_isUnit hr.isSMulRegular hu (Nat.factorial_ne_zero _)
  have ha : S.dividedPowers.IsDPMorphism L.dividedPowers (b.comp f) :=
    DividedPowers.isDPMorphism_of_isSMulRegular_factorial _ _ (by
      rw [← Ideal.map_map]; exact (Ideal.map_mono hJ).trans hb) hreg
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom f hJ) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (D.homEquiv L a).symm t
  have hq : q.val.toRingHom.comp D.algebraMap.toRingHom = b := by
    have h := congrArg Subtype.val ((D.homEquiv L a).apply_symm_apply t)
    rw [D.homEquiv_apply] at h
    exact congrArg IdealPair.Hom.toRingHom h
  refine ⟨q.val.toRingHom, ⟨hq, q.val.ideal_comp⟩, fun g hg => ?_⟩
  have hd : D.object.dividedPowers.IsDPMorphism L.dividedPowers g :=
    DividedPowers.isDPMorphism_of_isSMulRegular_factorial _ _ hg.2 hreg
  have he := hg.1.trans hq.symm
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext D L (.mk' hd) q.val ?_ he)
  apply DividedPowers.DPMorphism.ext
  funext x
  exact (congrArg g (RingHom.congr_fun D.algebraMap_comp x).symm).trans
    ((RingHom.congr_fun he (f x)).trans (congrArg q.val.toRingHom
      (RingHom.congr_fun D.algebraMap_comp x)))

/-- Raising to the p-th power after reduction modulo p, also for a zero ring. -/
@[expose] def powerModPrime (p : ℕ) [hp : Fact p.Prime] (T : Type*) [CommRing T] :
    T →+* T ⧸ Ideal.span {(p : T)} where
  toFun a := Ideal.Quotient.mk _ a ^ p
  map_zero' := by rw [map_zero, zero_pow hp.out.ne_zero]
  map_one' := by rw [map_one, one_pow]
  map_mul' a b := by rw [map_mul, mul_pow]
  map_add' a b := by
    let π := Ideal.Quotient.mk (Ideal.span {(p : T)})
    have hz : (p : T ⧸ Ideal.span {(p : T)}) = 0 := (map_natCast π p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    rw [map_add]
    obtain ⟨r, hr⟩ := (Commute.all (π a) (π b)).exists_add_pow_prime_eq hp.out
    simpa only [hz, zero_mul, add_zero] using hr

theorem powerModPrime_apply {T : Type*} [CommRing T] (a : T) :
    powerModPrime p T a = Ideal.Quotient.mk (pI T) (a ^ p) := (map_pow _ _ _).symm

private theorem sec5_mod_prime_ext {T : Type u} [CommRing T] (r s : R →+* T)
    (hr : D.object.ideal ≤ RingHom.ker r) (hs : D.object.ideal ≤ RingHom.ker s)
    (he : r.comp D.algebraMap.toRingHom = s.comp D.algebraMap.toRingHom) :
    r = s := by
  obtain ⟨_, π, hπ, _, _, hk, _⟩ := dividedPowerEnvelope_factorization S f J hJ D
  apply RingHom.ext
  intro a
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (π a)
  have hz : a - D.algebraMap.toRingHom b ∈ D.object.ideal := by
    apply hk.le
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, ← hb]
    exact (RingHom.congr_fun hπ b).symm
  have eq (m : R →+* T) (hm : D.object.ideal ≤ RingHom.ker m) :
      m a = m (D.algebraMap.toRingHom b) :=
    sub_eq_zero.mp ((map_sub m _ _).symm.trans (RingHom.mem_ker.mp (hm hz)))
  exact (eq r hr).trans ((RingHom.congr_fun he b).trans (eq s hs).symm)

private theorem sec5_frobenius_of_pd (hfg : (pI R).FG) (φ : C →+* C)
    (hb : ∀ z, (p : C) ∣ ((φ.comp (i)).comp D.algebraMap.toRingHom) z -
      i (D.algebraMap.toRingHom z) ^ p)
    (hI : D.object.ideal.map (φ.comp (i)) ≤ pI C) : IsFrobeniusLift p φ := by
  let π := Ideal.Quotient.mk (pI C)
  let r := π.comp φ
  let s := powerModPrime p C
  have he : r.comp (i) = s.comp (i) := by
    apply sec5_mod_prime_ext D
    · intro a ha
      exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
        (hI (Ideal.mem_map_of_mem _ ha)))
    · intro a ha
      have hm := Ideal.mem_map_of_mem (i) (dp_pow_mem_prime (p := p) D.object.dividedPowers ha)
      rw [map_pow, Ideal.map_span, Set.image_singleton, map_natCast] at hm
      exact RingHom.mem_ker.mpr ((powerModPrime_apply _).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
    · apply RingHom.ext
      intro z
      exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hb z))).trans
        (powerModPrime_apply _).symm
  have hv (m : C →+* C ⧸ pI C) : (pI R).map (i) ≤ (⊥ : Ideal _).comap m := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem, map_natCast, Ideal.mem_bot, ← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have eq := AdicCompletion.ringHom_ext hfg (hv r) (hv s) he
  exact ⟨fun z => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    ((RingHom.congr_fun eq z).trans (powerModPrime_apply _)))⟩

/-- A Frobenius prescription on the presenting algebra extends to the p-completed
PD envelope. Modulo p it kills the entire PD ideal by the factorial identity. -/
theorem pdEnvelope_frobenius (hr : IsLeftRegular (p : C)) (b : P →+* C)
    (hb : ∀ z, (p : C) ∣ b z - i (D.algebraMap.toRingHom z) ^ p) :
    ∃ φ : C →+* C, IsFrobeniusLift p φ ∧
      (φ.comp (i)).comp D.algebraMap.toRingHom = b ∧
      D.object.ideal.map (φ.comp (i)) ≤ pI C := by
  have hfg : (pI R).FG := Submodule.fg_span_singleton _
  have hc : IsAdicComplete (pI C) C := by
    have h : IsAdicComplete ((pI R).map (i)) C :=
      (IsAdicComplete.map_algebraMap_iff (pI R) C).mpr (AdicCompletion.isAdicComplete hfg)
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
    exact h
  have hp (z : R) (hz : z ∈ D.object.ideal) : i z ^ p ∈ pI C := by
    have hm := Ideal.mem_map_of_mem (i) (dp_pow_mem_prime (p := p) D.object.dividedPowers hz)
    rwa [map_pow, Ideal.map_span, Set.image_singleton, map_natCast] at hm
  have hJb : J.map b ≤ pI C := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    exact ((pI C).sub_mem_iff_left (hp _ (D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz)))).mp
      (Ideal.mem_span_singleton.mpr (hb z))
  obtain ⟨g, ⟨hg, hgI⟩, _⟩ := pdEnvelope_lift_prime D hr b hJb
  have hgp : (pI R).map g ≤ pI C := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let φ := AdicCompletion.liftOfComplete g hgp
  have hφ : φ.comp (i) = g := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap g hgp)
  refine ⟨φ, ?_, by rw [hφ, hg], by rw [hφ]; exact hgI⟩
  exact sec5_frobenius_of_pd D hfg φ (by rw [hφ, hg]; exact hb) (by rw [hφ]; exact hgI)

end

section

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {A T : Type*} [CommRing A] [CommRing T] {V : Type*}

/-- Two homomorphisms from a polynomial algebra agree after applying Frobenius
modulo p if they do so on the coefficients and indeterminates. -/
theorem frobenius_congruence (a b : MvPolynomial V A →+* T)
    (hc : ∀ s, (p : T) ∣ b (C s) - a (C s) ^ p)
    (hx : ∀ v, (p : T) ∣ b (X v) - a (X v) ^ p) :
    ∀ z, (p : T) ∣ b z - a z ^ p := by
  let π := Ideal.Quotient.mk (Ideal.span {(p : T)})
  have eq (z) : (p : T) ∣ b z - a z ^ p ↔
      (π.comp b) z = ((powerModPrime p T).comp a) z := by
    rw [RingHom.comp_apply, RingHom.comp_apply, powerModPrime_apply,
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have he : π.comp b = (powerModPrime p T).comp a :=
    MvPolynomial.ringHom_ext (fun s => (eq _).mp (hc s)) (fun v => (eq _).mp (hx v))
  exact fun z => (eq _).mpr (RingHom.congr_fun he z)

variable {S : DividedPowerRing.{u}} {ι : Type u} [DeltaRing p S]
    {J : Ideal (MvPolynomial ι S)} {hJ : S.ideal.map MvPolynomial.C ≤ J}
    (D : DividedPowerEnvelope S MvPolynomial.C J hJ)
local notation "R" => D.object.carrier
local notation "L" => AdicCompletion (Ideal.span {(p : R)}) R
local notation "k" => algebraMap R L

/-- Prescribe δ of each polynomial coordinate in the completed PD envelope.
This includes both the free shift on the iterates and the toric zero prescription. -/
theorem pdEnvelope_delta (hr : IsLeftRegular (p : L)) (v : ι → L) :
    let a := (k).comp D.algebraMap.toRingHom
    let c := (k).comp D.structureMap.toRingHom
    ∃ δ : DeltaRing p L, letI := δ
      IsDeltaMap p c ∧ (∀ j, δ.delta (a (X j)) = v j) ∧
        D.object.ideal.map ((DeltaRing.frobenius p L).comp (k)) ≤ Ideal.span {(p : L)} := by
  intro a c
  let b := eval₂Hom (c.comp (DeltaRing.frobenius p S)) (fun j => a (X j) ^ p + p * v j)
  have hC (s : S) : a (C s) = c s := congrArg (k) (RingHom.congr_fun D.algebraMap_comp s)
  have hbc (s : S) : b (C s) = c (DeltaRing.frobenius p S s) := eval₂Hom_C _ _ _
  have hbx (j) : b (X j) = a (X j) ^ p + p * v j := eval₂Hom_X' _ _ _
  have hb := frobenius_congruence (p := p) a b (fun s => by
    rw [hbc, hC, frobenius_apply, map_add, map_pow, map_mul, map_natCast,
      add_sub_cancel_left]; exact dvd_mul_right _ _) (fun j => by
    rw [hbx, add_sub_cancel_left]; exact dvd_mul_right _ _)
  obtain ⟨φ, hφ, he, hi⟩ := pdEnvelope_frobenius D hr b hb
  have hreg := isLeftRegular_iff_isRegular.mp hr
  let δ := ofFrobeniusLift hreg φ hφ
  let := δ
  have hδ : DeltaRing.frobenius p L = φ := frobenius_ofFrobeniusLift hreg φ hφ
  refine ⟨δ, ?_, fun j => ?_, by rw [hδ]; exact hi⟩
  · rw [isDeltaMap_iff_comp_frobenius hreg, hδ]
    apply RingHom.ext
    intro s
    exact (hbc s).symm.trans ((RingHom.congr_fun he (C s)).symm.trans (congrArg φ (hC s)))
  · apply hr
    exact (natCast_mul_delta_ofFrobeniusLift hreg φ hφ _).trans
      (by rw [show φ (a (X j)) = b (X j) from RingHom.congr_fun he _, hbx, add_sub_cancel_left])

end

end Masullo.ADIV.PrimeComparison
