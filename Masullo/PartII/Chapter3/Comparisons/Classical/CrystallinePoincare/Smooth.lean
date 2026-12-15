module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Integration
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD

/-! Smooth sections in the mod p envelope and divided power lifts of the
resulting endomorphisms. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open Crystalline DividedPowers
open scoped Classical

universe u

attribute [local instance] dpMorphismRingHomClass
open HodgeTateZero

variable {A : DividedPowerRing.{u}} {ι : Type u}
    {J : Ideal (MvPolynomial ι A)}
    {hJ : A.ideal.map (algebraMap A (MvPolynomial ι A)) ≤ J}
    (E : DividedPowerEnvelope A (algebraMap A (MvPolynomial ι A)) J hJ)
    (p : ℕ)
local notation "R" => DividedPowerRing.carrier (DividedPowerEnvelope.object E)
local notation "γ" => E.object.dividedPowers
local notation:max "P" M:arg => Ideal.span {(p : M)}
local notation "T" => R ⧸ P R
local notation:max "π" M:arg => Ideal.Quotient.mk (P M)
local notation "Y" => envelopeCoord E

private theorem lift_end (hP : (γ).IsSubDPIdeal (P R))
    (g : R →+* T) (hg : E.object.ideal ≤ RingHom.ker g)
    (ha : ∀ a, g (E.structureMap a) = π R (E.structureMap a))
    (hm : ∀ x, g x - π R x ∈ E.object.ideal.map (π R)) :
    ∃ U : DPMorphism (γ) (γ), U.comp E.structureMap = E.structureMap ∧
      (∀ i, U (Y i) - Y i ∈ E.object.ideal) ∧ ∀ x, π R (U x) = g x := by
  have hd : (γ).IsSubDPIdeal (P R ⊓ E.object.ideal) :=
    (inf_eq_left.mpr hP.isSubideal).symm ▸ hP
  let M := DividedPowerRing.of _ _ (DividedPowers.Quotient.dividedPowers (γ) hd)
  let φ := DPMorphism.mk' (pd_vanish E.object M g hg)
  let q : DPMorphism (γ) M.dividedPowers := DPMorphism.mk' (DividedPowers.Quotient.isDPMorphism (γ) hd)
  choose w hw he using fun i => (Ideal.mem_map_iff_of_surjective (π R)
    Ideal.Quotient.mk_surjective).mp (hm (Y i))
  let z i := w i + Y i
  have hz (i) : z i - Y i ∈ E.object.ideal := by unfold z; rw [add_sub_cancel_right]; exact hw _
  obtain ⟨U,hU,hu⟩ := exists_envelope_dpMorphism E E.object E.structureMap z
    (envelope_eval₂Hom_map_le_of_sub_mem E E.object (.id _) _ hz)
  have hf : q.comp U = φ := by
    apply envelope_dpMorphism_ext E
    · exact (congrArg (q.comp ·) hU).trans (DPMorphism.ext (funext fun a => (ha a).symm))
    · intro i
      change π R (U (Y i)) = g (Y i)
      rw [hu, show z i = w i + Y i from rfl, map_add, he, sub_add_cancel]
  exact ⟨U,hU,fun i => by rw [hu]; exact hz _,fun x => DFunLike.congr_fun hf x⟩

variable {L : Type u} [CommRing L] [Algebra A L] [Algebra.Smooth A L]
local notation "B" => L ⧸ P L

/-- Smoothness supplies a section of the reduced augmentation. Its composite
with the augmentation lifts to a PD endomorphism of the original envelope. -/
public theorem smooth_section [Fact p.Prime] (hA : A.ideal = P A)
    (ε : R →+* L) (hs : Function.Surjective ε)
    (ha : ∀ a, ε (E.structureMap a) = algebraMap A L a)
    (hk : RingHom.ker ((π L).comp ε) = E.object.ideal) :
    letI := E.structureMap.toRingHom.toAlgebra
    ∃ e : T →ₐ[A] B, (∀ x, e (π R x) = π L (ε x)) ∧
      ∃ b : B →ₐ[A] T, (∀ z, e (b z) = z) ∧
      ∃ U : DPMorphism (γ) (γ), U.comp E.structureMap = E.structureMap ∧
        (∀ i, U (Y i) - Y i ∈ E.object.ideal) ∧
        ∀ x, π R (U x) = b (e (π R x)) := by
  let := E.structureMap.toRingHom.toAlgebra
  let g := (π L).comp ε
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hs
  have hP : (γ).IsSubDPIdeal (P R) := by
    have h := DividedPowers.isSubDPIdeal_map E.structureMap.isDPMorphism
    have he : A.ideal.map E.structureMap.toRingHom = P R := by
      have hh := congrArg (Ideal.map E.structureMap.toRingHom) hA
      simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using hh
    exact he ▸ h
  have h (a : A) : g (E.structureMap a) = π L (algebraMap A L a) := congrArg (π L) (ha a)
  obtain ⟨l,hl,hm⟩ := pd_section p (π L) E.object g Ideal.Quotient.mk_surjective
    Ideal.mk_ker hg hk E.structureMap.toRingHom h
  let b : B →ₐ[A] T := { l with commutes' := hl }
  let k := Ideal.Quotient.lift (P R) g (fun x hx => RingHom.mem_ker.mp
    (show x ∈ RingHom.ker g from hk.symm ▸ hP.isSubideal hx))
  let e : T →ₐ[A] B := { k with commutes' := h }
  have he (x : R) : e (π R x) = g x := rfl
  have hb (z) : e (b z) = z := by
    obtain ⟨x,rfl⟩ := hg z
    obtain ⟨y,hy,hy'⟩ := (Ideal.mem_map_iff_of_surjective (π R) Ideal.Quotient.mk_surjective).mp (hm x)
    apply sub_eq_zero.mp
    change e (l (g x)) - g x = _
    have hz : e (π R y) = 0 := RingHom.mem_ker.mp (show y ∈ RingHom.ker g from hk.symm ▸ hy)
    rw [hy', map_sub, he] at hz
    exact hz
  refine ⟨e,he,b,hb,?_⟩
  obtain ⟨U,hU,hu,hg'⟩ := lift_end E p hP (l.comp g)
    (fun x hx => RingHom.mem_ker.mpr ((congrArg l (RingHom.mem_ker.mp (hk.symm ▸ hx))).trans
      (map_zero l))) (fun a => (congrArg l (h a)).trans (hl a)) hm
  exact ⟨U,hU,hu,hg'⟩

end Masullo.ADIV.PrimeComparison.Poincare
