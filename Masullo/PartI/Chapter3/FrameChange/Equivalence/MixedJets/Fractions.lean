module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope
public import TauCeti.RingTheory.DeltaRing.QDividedPower
import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Basic
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob

/-!
# Ordinary envelopes as targets for the mixed fractions

ADII v1 Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
The two substitutions give different divisibility arguments. With h unscaled,
only the last binomial coefficient presents a problem, and it multiplies a
vanishing power of h at good primes.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedJets

open Crystalline TauCeti TauCeti.QCrys
open Masullo.ADIV.PrimeComparison

local notation "pI(" p "," R ")" => Ideal.span {((p : ℕ) : R)}
local notation "padic(" p "," R ")" => AdicCompletion (pI(p, R)) R

section Units

variable {B : Type*} [CommRing B] {p m : ℕ}

private theorem qInteger_sub (b : B) (n : ℕ) : b ∣ qInteger (1 + b) n - n := by
  rw [qInteger_eq_sum, ← nsmul_one, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  simpa only [add_sub_cancel_left] using sub_one_dvd_pow_sub_one (1 + b) k

/-- At any rational jet, the q-integer is a unit by reduction modulo q-1. -/
public theorem qInteger_unit_of_nilpotent (hp : IsUnit (p : B)) {q : B}
    (hq : IsNilpotent (q - 1)) : IsUnit (qInteger q p) := by
  have hd := qInteger_sub (q - 1) p
  rw [add_sub_cancel] at hd
  have hn : IsNilpotent (qInteger q p - p) := by
    obtain ⟨a, ha⟩ := hd
    obtain ⟨k, hk⟩ := hq
    exact ⟨k, by rw [ha, mul_pow, hk, zero_mul]⟩
  simpa only [sub_add_cancel] using hn.isUnit_add_right_of_commute hp (Commute.all _ _)

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. In the rescaled envelope, the divided
power relation `p ∣ t^p` puts t in the radical and makes `[p]_{1+pt}/p` a unit. -/
public theorem scaled_unit [IsAdicComplete (pI(p, B)) B] (t : B)
    (ht : (p : B) ∣ t ^ p) :
    ∃ u : B, IsUnit u ∧ qInteger (1 + p * t) p = p * u := by
  obtain ⟨a, ha⟩ := qInteger_sub ((p : B) * t) p
  have hj : t ∈ Ring.jacobson B :=
    Ring.isRadical_jacobson B ⟨p, IsAdicComplete.le_jacobson (pI(p, B))
      (Ideal.mem_span_singleton.mpr ht)⟩
  refine ⟨1 + t * a, Ideal.isUnit_of_sub_one_mem_jacobson _ ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ hj
  · rw [mul_add, mul_one, ← mul_assoc, ← ha, add_sub_cancel]

private theorem qInteger_expansion (v : B) (n : ℕ) :
    qInteger (1 + v) n = ∑ i ∈ Finset.range n, (n.choose (i + 1) : B) * v ^ i := by
  have h := Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := ℤ) n
  simp only [Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp] at h
  have e := congrArg (Polynomial.aeval v) h
  rw [qInteger_eq_sum, add_comm (1 : B)]
  simpa only [map_sum, map_pow, map_add, Polynomial.aeval_X, map_one, map_mul, map_natCast] using e

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. The unscaled calculation works as soon as
`m < p`, hence both for `p > m + 1` and for `m = 1` at every prime. -/
public theorem unscaled_unit (hp : p.Prime) (v : B) (hv : v ^ m = 0) (hm : m < p) :
    ∃ u : B, IsUnit u ∧ qInteger (1 + v) p = p * u := by
  have hd : (p : B) * v ∣ qInteger (1 + v) p - p := by
    rw [qInteger_expansion]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Finset.sum_range_succ', zero_add, Nat.choose_one_right, pow_zero, mul_one,
      add_sub_cancel_right]
    apply Finset.dvd_sum
    intro i _
    by_cases h : m ≤ i + 1
    · rw [pow_eq_zero_of_le h hv, mul_zero]
      exact dvd_zero _
    exact mul_dvd_mul (Nat.cast_dvd_cast (hp.dvd_choose_self (by omega) (by omega)))
      (dvd_pow_self _ (Nat.succ_ne_zero i))
  obtain ⟨a, ha⟩ := hd
  have hn : IsNilpotent v := ⟨m, hv⟩
  refine ⟨1 + v * a, ((Commute.all _ _).isNilpotent_mul_right hn).isUnit_one_add, ?_⟩
  rw [mul_add, mul_one, ← mul_assoc, ← ha, add_sub_cancel]

end Units

section Frobenius

variable {p : ℕ} [hp : Fact p.Prime] {P B : Type} [CommRing P] [CommRing B]

/-- The q-fraction for every element of a PD ideal exists when the
q-integer is p times a unit. The target need not be torsion-free. -/
public theorem fraction_dvd {J : Ideal P} (γ : DividedPowers J) (i : P →+* B)
    {q : B} (hu : ∃ u : B, IsUnit u ∧ qInteger q p = p * u)
    {φ : B →+* B} (hφ : DeltaRing.IsFrobeniusLift p φ) (z : P) (hz : z ∈ J) :
    qInteger q p ∣ φ (i z) := by
  obtain ⟨u, hu, he⟩ := hu
  rw [he, hu.mul_right_dvd]
  have hd := map_dvd i (Ideal.mem_span_singleton.mp (dp_pow_mem_prime (p := p) γ hz))
  rw [map_natCast, map_pow] at hd
  simpa only [sub_add_cancel] using dvd_add (hφ.dvd_sub_pow (i z)) hd

private theorem frobenius_poly (a b : Polynomial P →+* B)
    (hc : ∀ x : P, (p : B) ∣ b (Polynomial.C x) - a (Polynomial.C x) ^ p)
    (hx : (p : B) ∣ b Polynomial.X - a Polynomial.X ^ p) :
    ∀ x, (p : B) ∣ b x - a x ^ p := by
  let π := Ideal.Quotient.mk (pI(p, B))
  have eq (x) : (p : B) ∣ b x - a x ^ p ↔
      (π.comp b) x = ((powerModPrime p B).comp a) x := by
    rw [RingHom.comp_apply, RingHom.comp_apply, powerModPrime_apply,
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have he : π.comp b = (powerModPrime p B).comp a :=
    Polynomial.ringHom_ext (fun x => (eq _).mp (hc x)) ((eq _).mp hx)
  exact fun x => (eq x).mpr (RingHom.congr_fun he x)

variable {A : DividedPowerRing.{0}} {R : Type} [CommRing R] {f : A →+* R} {J : Ideal R}

/-- The common Frobenius calculation for a polynomial presentation and its
truncation. Write `v = cx`, with `c = p` or `1`. Prescribing `φ(x) = [p]_{1+v} x`
makes `1+v` toric. -/
private theorem delta_of_presentation {hf : A.ideal.map f ≤ J}
    (D : DividedPowerEnvelope A f J hf)
    (σ : Polynomial P →+* R) (hs : Function.Surjective σ) (c : ℕ)
    (φ : P →+* P) (hφ : DeltaRing.IsFrobeniusLift p φ)
    (hr : IsRegular (p : padic(p, D.object))) :
    let B := padic(p, D.object)
    let i := (algebraMap D.object B).comp D.algebraMap.toRingHom
    let j := (i.comp σ).comp Polynomial.C
    let x := i (σ Polynomial.X)
    let q := 1 + c * x
    (p : B) ∣ x ^ p →
    (∃ u : B, IsUnit u ∧ qInteger q p = p * u) →
    (∃ b : R →+* B, b.comp σ = Polynomial.eval₂RingHom (j.comp φ) (qInteger q p * x)) →
    ∃ δ : DeltaRing p B, letI := δ
      DeltaRing.delta p q = 0 ∧ IsRegular (qInteger q p) ∧
      (DeltaRing.frobenius p B).comp j = j.comp φ ∧
      D.object.ideal.map (algebraMap D.object B) ≤ frobeniusPreimageIdeal p q := by
  intro B i j x q hx hu hb
  obtain ⟨b, hb⟩ := hb
  have hbX : b (σ Polynomial.X) = qInteger q p * x :=
    (RingHom.congr_fun hb _).trans (Polynomial.eval₂_X _ _)
  have hbC (y : P) : b (σ (Polynomial.C y)) = j (φ y) :=
    (RingHom.congr_fun hb _).trans (Polynomial.eval₂_C _ _)
  obtain ⟨u, hu', hu⟩ := hu
  have hb' (z : R) : (p : B) ∣ b z - i z ^ p := by
    obtain ⟨y, rfl⟩ := hs z
    refine frobenius_poly (i.comp σ) (b.comp σ) ?_ ?_ y
    · intro a
      have h := map_dvd j (hφ.dvd_sub_pow a)
      rw [map_natCast, map_sub, map_pow] at h
      rw [RingHom.comp_apply, hbC]
      exact h
    · rw [RingHom.comp_apply, hbX, hu]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hx
  obtain ⟨F, hF, he, hI⟩ := pdEnvelope_frobenius D hr.left b hb'
  have hex (z : R) : F (i z) = b z := RingHom.congr_fun he z
  have hq : F q = q ^ p := by
    have ht : F x = qInteger q p * x := (hex _).trans hbX
    have h := qInteger_mul_sub_one q p
    rw [show q - 1 = c * x by rw [show q = 1 + c * x from rfl, add_sub_cancel_left]] at h
    change F (1 + c * x) = _
    rw [map_add, map_one, map_mul, map_natCast, ht, mul_left_comm, h, add_sub_cancel]
  let δ := DeltaRing.ofFrobeniusLift hr F hF
  let := δ
  have hd : DeltaRing.frobenius p B = F := DeltaRing.frobenius_ofFrobeniusLift hr F hF
  refine ⟨δ, ?_, ?_, ?_, ?_⟩
  · apply hr.left
    exact (DeltaRing.natCast_mul_delta_ofFrobeniusLift hr F hF q).trans
      (by beta_reduce; rw [hq, sub_self, mul_zero])
  · rw [hu]
    exact hr.mul hu'.isRegular
  · rw [hd]
    exact RingHom.ext fun y => (hex _).trans (hbC y)
  · rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, mem_frobeniusPreimageIdeal, hd, hu, hu'.mul_right_dvd]
    exact Ideal.mem_span_singleton.mp (hI (Ideal.mem_map_of_mem _ hz))

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Extend the given Frobenius on the
coefficient ring over the rescaled ordinary PD envelope. The last clause
puts all ordinary PD generators in the domain of the q-fraction. -/
public theorem exists_scaled_delta (I : Ideal P) {f : A →+* Polynomial P}
    {hf : A.ideal.map f ≤ Ideal.span {Polynomial.X} ⊔ I.map Polynomial.C}
    (D : DividedPowerEnvelope A f _ hf) (φ : P →+* P)
    (hφ : DeltaRing.IsFrobeniusLift p φ) (hr : IsRegular (p : padic(p, D.object))) :
    let B := padic(p, D.object)
    let i := (algebraMap D.object B).comp D.algebraMap.toRingHom
    let j := i.comp Polynomial.C
    let q := 1 + p * i Polynomial.X
    ∃ δ : DeltaRing p B, letI := δ
      DeltaRing.delta p q = 0 ∧ IsRegular (qInteger q p) ∧
      (DeltaRing.frobenius p B).comp j = j.comp φ ∧
      D.object.ideal.map (algebraMap D.object B) ≤ frobeniusPreimageIdeal p q := by
  intro B i j q
  have : IsAdicComplete (pI(p, B)) B := padic_complete _ _
  have ht : D.algebraMap.toRingHom Polynomial.X ∈ D.object.ideal :=
    D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  have hx : (p : B) ∣ i Polynomial.X ^ p := by
    have h := map_dvd (algebraMap D.object B) (Ideal.mem_span_singleton.mp
      (dp_pow_mem_prime (p := p) D.object.dividedPowers ht))
    rw [map_natCast, map_pow] at h
    exact h
  exact delta_of_presentation D (RingHom.id (Polynomial P)) Function.surjective_id p φ hφ hr
    hx (scaled_unit _ hx) ⟨_, RingHom.comp_id _⟩

local notation "cut(" P "," m ")" => Polynomial P ⧸ Ideal.span {(Polynomial.X : Polynomial P) ^ m}
local notation "trunc(" P "," m ")" =>
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial P) ^ m})

/-- Paper: ADII Lemma 9.5.1, p. 30, Complete Lemma I.3.5.7.1, p. 113.
With h unscaled and `m < p`, the same construction works directly on the
completed PD envelope over the truncated polynomial ring. -/
public theorem exists_unscaled_delta {m : ℕ} (hm : m < p)
    {f : A →+* cut(P, m)} {I : Ideal (cut(P, m))} {hf : A.ideal.map f ≤ I}
    (D : DividedPowerEnvelope A f I hf) (φ : P →+* P)
    (hφ : DeltaRing.IsFrobeniusLift p φ) (hr : IsRegular (p : padic(p, D.object))) :
    let B := padic(p, D.object)
    let i := ((algebraMap D.object B).comp D.algebraMap.toRingHom).comp (trunc(P, m))
    let j := i.comp Polynomial.C
    let q := 1 + i Polynomial.X
    ∃ δ : DeltaRing p B, letI := δ
      DeltaRing.delta p q = 0 ∧ IsRegular (qInteger q p) ∧
      (DeltaRing.frobenius p B).comp j = j.comp φ ∧
      D.object.ideal.map (algebraMap D.object B) ≤ frobeniusPreimageIdeal p q := by
  intro B i j q
  have hx : i Polynomial.X ^ m = 0 := by
    rw [← map_pow, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have ht : (p : B) ∣ i Polynomial.X ^ p := by
    rw [pow_eq_zero_of_le hm.le hx]
    exact dvd_zero _
  let b := Polynomial.eval₂RingHom (j.comp φ) (qInteger q p * i Polynomial.X)
  have hb : Ideal.span {(Polynomial.X : Polynomial P) ^ m} ≤ RingHom.ker b := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow,
      show b Polynomial.X = _ from Polynomial.eval₂_X _ _, mul_pow, hx, mul_zero]
  have hu := unscaled_unit hp.out _ hx hm
  have he := delta_of_presentation D (trunc(P, m)) Ideal.Quotient.mk_surjective 1 φ hφ hr ht
  simp only [Nat.cast_one, one_mul] at he
  exact he hu ⟨Ideal.Quotient.lift _ b hb, RingHom.ext fun _ => Ideal.Quotient.lift_mk _ b hb⟩

end Frobenius

end Masullo.ADII.Scholze.MixedJets
