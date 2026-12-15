module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Line
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1. A PD cocycle has a closed infinitesimal part.
Use two independent square-zero increments to commute the partials. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open Crystalline TrivSqZeroExt

universe u

section Laws

variable {Z R : Type u} [CommRing Z] [CommRing R] (b : Z →+* R)

/-- Two points over the same coefficients which coincide modulo the PD ideal. -/
@[expose] def Near (M : DividedPowerRing.{u}) (f g : R →+* M) : Prop :=
  (∀ a, f (b a) = g (b a)) ∧ ∀ a, g a - f a ∈ M.ideal

/-- The cocycle equation and compatibility with evaluation on PD rings.
Only the values on near pairs enter. -/
@[expose] def IsPDPath (F : (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M) : Prop :=
  (∀ (M : DividedPowerRing.{u}) (f g l : R →+* M), Near b M f g → Near b M g l →
    F M f g + F M g l = F M f l) ∧
  (∀ (M N : DividedPowerRing.{u}) (t : M →+* N),
    M.dividedPowers.IsDPMorphism N.dividedPowers t →
    ∀ f g, Near b M f g → t (F M f g) = F N (t.comp f) (t.comp g))

/-- Nearness is transitive. -/
theorem near_trans {M : DividedPowerRing.{u}} {f g l : R →+* M}
    (h : Near b M f g) (k : Near b M g l) : Near b M f l :=
  ⟨fun a => (h.1 a).trans (k.1 a), fun a =>
    sub_add_sub_cancel (l a) (g a) (f a) ▸ M.ideal.add_mem (k.2 a) (h.2 a)⟩

/-- A cocycle vanishes on a constant pair. -/
theorem path_self {F : (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : IsPDPath b F) (M : DividedPowerRing.{u}) (f : R →+* M) : F M f f = 0 := by
  have h : Near b M f f := ⟨fun _ => rfl,fun _ => by rw [sub_self]; exact Ideal.zero_mem _⟩
  exact add_left_cancel ((hF.1 M f f f h h).trans (add_zero _).symm)

end Laws

section Dual
open scoped Classical

variable {R : Type u} [CommRing R]

/-- Dual numbers with the square-zero divided powers. -/
@[expose] def dualPD (R : Type u) [CommRing R] : DividedPowerRing :=
  .of (DualNumber R) (kerIdeal R R)
    (DividedPowers.OfSquareZero.dividedPowers (kerIdeal_sq R R))

/-- Admissible infinitesimal displacements in an arbitrary PD ideal. -/
@[expose] def InfStep (M : DividedPowerRing.{u}) (e : M) : Prop :=
  e ∈ M.ideal ∧ e * e = 0 ∧ ∀ n : ℕ, 2 ≤ n → M.dividedPowers.dpow n e = 0

/-- The new infinitesimal parameter has trivial higher divided powers. -/
theorem outer_step (M : DividedPowerRing.{u}) :
    InfStep (infinitesimal M) (inr (1 : M)) := by
  have h : (inr (1 : M) : DualNumber M) ∈ (infinitesimal M).ideal := M.ideal.zero_mem
  refine ⟨h,inr_mul_inr _ _ _,fun n hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := (firstOrderExtension_dividedPowers M M).choose_spec.1 n _ hn h
  apply TrivSqZeroExt.ext
  · exact h₁.trans (M.dividedPowers.dpow_eval_zero (by omega))
  · refine h₂.trans ?_
    rw [fst_inr, M.dividedPowers.dpow_eval_zero (by omega : n-1 ≠ 0), zero_smul]
    rfl

private theorem inner_step (R : Type u) [CommRing R] :
    InfStep (infinitesimal (dualPD R)) (inl (inr (1 : R) : DualNumber R)) := by
  let M := dualPD R
  let e : M := (inr (1 : R) : DualNumber R)
  have he : e ∈ M.ideal := show (0 : R) = 0 from rfl
  let l := inlHom M M
  refine ⟨he,show l e * l e = 0 by rw [← map_mul, show e*e = 0 from inr_mul_inr _ _ _,map_zero],
    fun n hn => ?_⟩
  change (infinitesimal M).dividedPowers.dpow n (inlHom M M e) = 0
  erw [← (infinitesimal_inl M).map_dpow he,
    show M.dividedPowers.dpow n e = 0 from
      DividedPowers.OfSquareZero.dpow_of_two_le (kerIdeal_sq R R) hn _, map_zero]

private theorem dual_lift (M : DividedPowerRing.{u}) (f : R →+* M)
    (e : M) (he : InfStep M e) :
    ∃ g : DualNumber R →+* M, (dualPD R).dividedPowers.IsDPMorphism M.dividedPowers g ∧
      ∀ a, g a = f a.fst + f a.snd * e := by
  let g := (DualNumber.lift ⟨(f.toIntAlgHom,e),he.2.1,fun _ => mul_comm _ _⟩).toRingHom
  have gl (a : DualNumber R) (ha : a ∈ (dualPD R).ideal) : g a = f a.snd * e := by
    change f a.fst + f a.snd * e = _
    rw [show a.fst = 0 from ha,map_zero,zero_add]
  have gm (a) (ha : a ∈ (dualPD R).ideal) : g a ∈ M.ideal :=
    (gl a ha).symm ▸ M.ideal.mul_mem_left _ he.1
  refine ⟨g, ⟨Ideal.map_le_iff_le_comap.mpr (fun a ha => gm a ha),fun {n} a ha => ?_⟩,fun _ => rfl⟩
  rcases n with _ | _ | n
  · erw [(dualPD R).dividedPowers.dpow_zero ha, map_one, M.dividedPowers.dpow_zero (gm a ha)]
  · erw [(dualPD R).dividedPowers.dpow_one ha, M.dividedPowers.dpow_one (gm a ha)]
    rfl
  erw [show (dualPD R).dividedPowers.dpow (n+2) a = 0 from
    DividedPowers.OfSquareZero.dpow_of_two_le (kerIdeal_sq R R) (by omega) _,
    map_zero, gl a ha, M.dividedPowers.dpow_mul he.1, he.2.2 _ (by omega), mul_zero]

variable {Z : Type u} [CommRing Z] [Algebra Z R]

/-- The graph of a coordinate derivation. -/
@[expose] def graph (d : Derivation Z R R) : R →+* DualNumber R where
  toFun a := ⟨a,d a⟩
  map_zero' := TrivSqZeroExt.ext rfl (map_zero d)
  map_one' := TrivSqZeroExt.ext rfl d.map_one_eq_zero
  map_add' a w := TrivSqZeroExt.ext rfl (map_add d a w)
  map_mul' a w := TrivSqZeroExt.ext rfl (by
    change d (a*w) = a * d w + d a * w
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm w])

local notation "j" => inlHom R R

/-- Value on the infinitesimal pair in the given direction. -/
@[expose] def velocity (F : (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M)
    (d : Derivation Z R R) : R :=
  TrivSqZeroExt.snd (F (dualPD R) (j) (graph d) : DualNumber R)

/-- Transport the universal infinitesimal value to a square-zero step. -/
theorem velocity_apply {F : (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : IsPDPath (algebraMap Z R) F) (d : Derivation Z R R)
    (M : DividedPowerRing.{u}) (f g : R →+* M)
    (e : M) (he : InfStep M e) (hg : ∀ a, g a = f a + f (d a) * e) :
    F M f g = f (velocity F d) * e := by
  have hn : Near (algebraMap Z R) (dualPD R) (j) (graph d) := by
    refine ⟨fun a => TrivSqZeroExt.ext rfl (d.map_algebraMap a).symm,fun a => ?_⟩
    change ((graph d a - j a) : DualNumber R).fst = 0
    exact sub_self _
  let w : DualNumber R := F (dualPD R) (j) (graph d)
  have hw : w.fst = 0 := by
    let t := (fstHom R R R).toRingHom
    have ht : (dualPD R).dividedPowers.IsDPMorphism (botDPRing R).dividedPowers t :=
      HodgeTateZero.pd_vanish (dualPD R) _ _ le_rfl
    exact (hF.2 (dualPD R) (botDPRing R) t ht _ _ hn).trans
      (path_self _ hF (botDPRing R) (RingHom.id _))
  obtain ⟨l,hl,hl'⟩ := dual_lift M f e he
  have h₁ : l.comp (j) = f := RingHom.ext fun a => by
    rw [RingHom.comp_apply, hl', inlHom_apply, fst_inl, snd_inl, map_zero, zero_mul, add_zero]
  have h₂ : l.comp (graph d) = g := RingHom.ext fun a => (hl' _).trans (hg a).symm
  have hlw : l w = F M f g := (hF.2 _ _ l hl _ _ hn).trans (by erw [h₁,h₂])
  rw [← hlw, hl', hw, map_zero, zero_add]
  rfl

end Dual

section Square

variable {Z R : Type u} [CommRing Z] [CommRing R] [Algebra Z R]
local notation "c" => algebraMap Z R

/-- Realise a square-zero displacement of a point along a given derivation. -/
theorem step_exists (d : Derivation Z R R)
    (M : DividedPowerRing.{u}) (f : R →+* M) (e : M) (he : InfStep M e) :
    ∃ g : R →+* M, Near (c) M f g ∧ ∀ a, g a = f a + f (d a) * e := by
  obtain ⟨l,_,hl⟩ := dual_lift M f e he
  let g := l.comp (graph d)
  have hg (a) : g a = f a + f (d a) * e := hl (graph d a)
  refine ⟨g,⟨fun z => ?_,fun a => ?_⟩,hg⟩
  · rw [hg, Derivation.map_algebraMap, map_zero, zero_mul, add_zero]
  rw [hg, add_sub_cancel_left]
  exact M.ideal.mul_mem_left _ he.1

private theorem square_identity
    {F : (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : IsPDPath (c) F) (d t : Derivation Z R R) (h : Function.Commute d t)
    (M : DividedPowerRing.{u}) (f : R →+* M)
    (e u : M) (he : InfStep M e) (hu : InfStep M u) :
    f (d (velocity F t)) * e * u = f (t (velocity F d)) * e * u := by
  obtain ⟨g,ng,hg⟩ := step_exists d M f e he
  obtain ⟨l,nl,hl⟩ := step_exists t M f u hu
  obtain ⟨v,nv,hv⟩ := step_exists t M g u hu
  obtain ⟨w,nw,hw⟩ := step_exists d M l e he
  have eq : v = w := by
    apply RingHom.ext
    intro a
    rw [hv,hw,hg,hg,hl,hl,h a]
    ring
  subst w
  have hc := (hF.1 M f g v ng nv).trans (hF.1 M f l v nl nw).symm
  rw [velocity_apply hF d M f g e he hg, velocity_apply hF t M g v u hu hv,
    velocity_apply hF t M f l u hu hl, velocity_apply hF d M l v e he hw, hg, hl] at hc
  linear_combination hc

/-- Reading the mixed coefficient of a commuting square shows that
the infinitesimal one-form is closed. -/
theorem velocity_closed
    {F : (M : DividedPowerRing.{u}) → (R →+* M) → (R →+* M) → M}
    (hF : IsPDPath (c) F) (d t : Derivation Z R R) (h : Function.Commute d t) :
    d (velocity F t) = t (velocity F d) := by
  let M := infinitesimal (dualPD R)
  let l := inlHom R R
  let f := (inlHom (DualNumber R) (DualNumber R)).comp l
  let e := (inl (inr (1 : R) : DualNumber R) : DualNumber (DualNumber R))
  let u := (inr (1 : DualNumber R) : DualNumber (DualNumber R))
  let read (z : DualNumber (DualNumber R)) := z.snd.snd
  have ev (a : R) : read (f a * e * u) = a := by
    change read (inl (inl a) * inl (inr (1 : R) : DualNumber R) * inr (1 : DualNumber R)) = a
    simp [read]
  exact (ev _).symm.trans ((congrArg read
    (square_identity hF d t h M f e u (inner_step R) (outer_step (dualPD R)))).trans (ev _))

end Square

end Masullo.ADIV.PrimeComparison.HodgeTateForms
