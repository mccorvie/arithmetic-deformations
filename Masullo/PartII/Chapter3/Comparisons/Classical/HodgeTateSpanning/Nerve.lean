module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Tangent
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1. Evaluate one-cocycles of the closed
crystalline diagram on PD points, including triples of points. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open Crystalline MvPolynomial CategoryTheory

universe u

/-- The path identities restricted to PD maps from one envelope in
characteristic p. -/
@[expose] def OnEnvelope (p : ℕ) {S : Type u} [CommRing S] (P : DividedPowerRing.{u})
    (c : S →+* P) (F : (M : DividedPowerRing.{u}) → (P →+* M) → (P →+* M) → M) : Prop :=
  (∀ (M : DividedPowerRing.{u}), (p : M) = 0 → ∀ (f g l : P →+* M),
    P.dividedPowers.IsDPMorphism M.dividedPowers f →
    P.dividedPowers.IsDPMorphism M.dividedPowers g →
    P.dividedPowers.IsDPMorphism M.dividedPowers l →
    Near c M f g → Near c M g l → F M f g + F M g l = F M f l) ∧
  (∀ (M N : DividedPowerRing.{u}) (t : M →+* N),
    M.dividedPowers.IsDPMorphism N.dividedPowers t →
    ∀ f g, P.dividedPowers.IsDPMorphism M.dividedPowers f →
    P.dividedPowers.IsDPMorphism M.dividedPowers g →
    Near c M f g → t (F M f g) = F N (t.comp f) (t.comp g))

section Substitution

variable {S : DividedPowerRing.{u}} {V T : Type u} [CommRing T]
  (s : S →+* T) (v : V → T)
local notation "P" n:arg => MvPolynomial (Fin (n+1) × V) S
local notation "aug" n:arg => eval₂Hom s (fun i : Fin (n+1) × V => v (Prod.snd i))
local notation "c" E:arg => DividedPowers.DPMorphism.toRingHom (DividedPowerEnvelope.structureMap E)
local notation:max "xx" E:arg a:arg =>
  IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap E) (X a)

variable {m n : ℕ} {I : Ideal (MvPolynomial (Fin (m+1) × V) S)}
    {J : Ideal (MvPolynomial (Fin (n+1) × V) S)}

/-- Any reindexing of vertices induces a PD map. -/
theorem rename_pd {hI : S.ideal.map C ≤ I} {hJ : S.ideal.map C ≤ J}
    (E : DividedPowerEnvelope S C I hI) (F : DividedPowerEnvelope S C J hJ)
    (h : I = RingHom.ker (aug m)) (k : J = RingHom.ker (aug n))
    (u : Fin (m+1) → Fin (n+1)) :
    ∃ d : E.object →+* F.object, E.object.dividedPowers.IsDPMorphism F.object.dividedPowers d ∧
      d.comp (c E) = c F ∧ ∀ i t, d (xx E (i,t)) = xx F (u i,t) := by
  let g : P m →+* P n := eval₂Hom C (fun j => X (u j.1,j.2))
  have gc : g.comp C = C := RingHom.ext (eval₂Hom_C _ _)
  have hg : (aug n).comp g = aug m := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [g, RingHom.comp_apply, eval₂Hom_C]
    intro i
    simp only [g, RingHom.comp_apply, eval₂Hom_X']
  have hi : I.map g ≤ J := by
    rw [h,k,Ideal.map_le_iff_le_comap,RingHom.comap_ker,hg]
  let b := F.algebraMap.toRingHom.comp g
  have hc : b.comp C = c F := by rw [RingHom.comp_assoc,gc,F.algebraMap_comp]
  have hb : I.map b ≤ F.object.ideal :=
    (Ideal.map_map _ _).ge.trans ((Ideal.map_mono hi).trans F.algebraMap.ideal_comp)
  obtain ⟨f,hf,hd⟩ := AffineCharts.envelope_exists E F.object b hb
    (hc.symm ▸ F.structureMap.isDPMorphism)
  refine ⟨f,hd,by rw [← E.algebraMap_comp,← RingHom.comp_assoc,hf,hc],fun i t => ?_⟩
  exact (RingHom.congr_fun hf _).trans (congrArg F.algebraMap.toRingHom (eval₂Hom_X' _ _ _))

private theorem pd_ext {hI : S.ideal.map C ≤ I}
    (E : DividedPowerEnvelope S C I hI) (M : DividedPowerRing.{u})
    {f g : E.object →+* M}
    (hf : E.object.dividedPowers.IsDPMorphism M.dividedPowers f)
    (hg : E.object.dividedPowers.IsDPMorphism M.dividedPowers g)
    (hc : f.comp (c E) = g.comp (c E)) (hx : ∀ i t, f (xx E (i,t)) = g (xx E (i,t))) :
    f = g := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E M (.mk' hf) (.mk' hg) ?_ ?_)
  · exact DividedPowers.DPMorphism.ext (funext (RingHom.congr_fun hc))
  apply MvPolynomial.ringHom_ext
  · rw [← E.algebraMap_comp] at hc
    exact RingHom.congr_fun hc
  rintro ⟨i,t⟩
  exact hx i t

variable {I₀ : Ideal (MvPolynomial (Fin 1 × V) S)}

private theorem tuple_pd {h₀ : S.ideal.map C ≤ I₀} (E : DividedPowerEnvelope S C I₀ h₀)
    {hJ : S.ideal.map C ≤ J} (F : DividedPowerEnvelope S C J hJ)
    (h : I₀ = RingHom.ker (aug 0)) (k : J = RingHom.ker (aug n))
    (M : DividedPowerRing.{u}) (f : Fin (n+1) → E.object →+* M)
    (hf : E.object.dividedPowers.IsDPMorphism M.dividedPowers (f 0))
    (hn : ∀ i, Near (c E) M (f 0) (f i)) :
    ∃ g : F.object →+* M, F.object.dividedPowers.IsDPMorphism M.dividedPowers g ∧
      g.comp (c F) = (f 0).comp (c E) ∧ ∀ i t, g (xx F (i,t)) = f i (xx E (0,t)) := by
  let b := eval₂Hom ((f 0).comp (c E))
    (fun j : Fin (n+1) × V => f j.1 (xx E (0,j.2)))
  let l : P n →+* P 0 := eval₂Hom C (fun j => X (0,j.2))
  let q := Ideal.Quotient.mk M.ideal
  have hl : (aug 0).comp l = aug n := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [l, RingHom.comp_apply, eval₂Hom_C]
    intro i
    simp only [l, RingHom.comp_apply, eval₂Hom_X']
  have eq : q.comp b = ((q.comp (f 0)).comp E.algebraMap.toRingHom).comp l := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, l, b, eval₂Hom_C]
      rw [show E.algebraMap.toRingHom (C z) = _ from RingHom.congr_fun E.algebraMap_comp z]
    intro j
    simp only [RingHom.comp_apply, b, l, eval₂Hom_X']
    exact Ideal.Quotient.eq.mpr ((hn _).2 _)
  have hb : J.map b ≤ M.ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    have hz' : l z ∈ I₀ := by
      rw [h,RingHom.mem_ker,← RingHom.comp_apply,hl]
      exact RingHom.mem_ker.mp (k ▸ hz)
    have hm := hf.ideal_comp (Ideal.mem_map_of_mem (f 0)
      (E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz')))
    change b z ∈ M.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun eq z).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  have bc : b.comp C = (f 0).comp (c E) := RingHom.ext (eval₂Hom_C _ _)
  obtain ⟨g,hg,gd⟩ := AffineCharts.envelope_exists F M b hb
    (by rw [bc]; exact hf.comp _ E.structureMap.isDPMorphism)
  refine ⟨g,gd,by rw [← F.algebraMap_comp,← RingHom.comp_assoc,hg,bc],fun i t => ?_⟩
  exact (RingHom.congr_fun hg _).trans (eval₂Hom_X' _ _ _)

variable {I₁ : Ideal (MvPolynomial (Fin 2 × V) S)}

private theorem pair_value
    {h₀ : S.ideal.map C ≤ I₀} (E : DividedPowerEnvelope S C I₀ h₀)
    {h₁ : S.ideal.map C ≤ I₁} (F : DividedPowerEnvelope S C I₁ h₁)
    (d : Fin 2 → E.object →+* F.object)
    (hc : ∀ i, (d i).comp (c E) = c F)
    (hx : ∀ i t, d i (xx E (0,t)) = xx F (i,t)) (w : F.object) :
    ∃ L : (M : DividedPowerRing.{u}) → (E.object →+* M) → (E.object →+* M) → M,
      ∀ (M : DividedPowerRing.{u}) (l : F.object →+* M),
        F.object.dividedPowers.IsDPMorphism M.dividedPowers l →
        L M (l.comp (d 0)) (l.comp (d 1)) = l w := by
  classical
  let H (M : DividedPowerRing.{u}) (f g : E.object →+* M) (l : F.object →+* M) :=
    F.object.dividedPowers.IsDPMorphism M.dividedPowers l ∧
      l.comp (d 0) = f ∧ l.comp (d 1) = g
  let L (M : DividedPowerRing.{u}) (f g : E.object →+* M) :=
    if a : ∃ l, H M f g l then a.choose w else 0
  refine ⟨L,fun M l hl => ?_⟩
  let a : ∃ t, H M (l.comp (d 0)) (l.comp (d 1)) t := ⟨l,hl,rfl,rfl⟩
  unfold L
  rw [dite_eq_left a]
  apply congrArg (fun t : F.object →+* M => t w)
  have e (i : Fin 2) : a.choose.comp (d i) = l.comp (d i) := by
    fin_cases i
    · exact a.choose_spec.2.1
    exact a.choose_spec.2.2
  apply pd_ext F M a.choose_spec.1 hl
  · rw [← hc 0,← RingHom.comp_assoc,e,RingHom.comp_assoc]
  intro i t
  rw [← hx]
  exact RingHom.congr_fun (e i) _


private theorem vertex_ext
    {h₀ : S.ideal.map C ≤ I₀} (E : DividedPowerEnvelope S C I₀ h₀)
    {h₁ : S.ideal.map C ≤ I₁} (F : DividedPowerEnvelope S C I₁ h₁)
    (d : Fin 2 → E.object →+* F.object)
    (M : DividedPowerRing.{u}) {g : F.object →+* M}
    (hg : F.object.dividedPowers.IsDPMorphism M.dividedPowers g)
    (i : Fin 2) (hd : E.object.dividedPowers.IsDPMorphism F.object.dividedPowers (d i))
    (hc : (d i).comp (c E) = c F) (hx : ∀ t, d i (xx E (0,t)) = xx F (i,t))
    {f : E.object →+* M} (hf : E.object.dividedPowers.IsDPMorphism M.dividedPowers f)
    (hb : g.comp (c F) = f.comp (c E)) (ht : ∀ t, g (xx F (i,t)) = f (xx E (0,t))) :
    g.comp (d i) = f := by
  apply pd_ext E M (hg.comp _ hd) hf
  · rw [RingHom.comp_assoc,hc,hb]
  intro j t
  obtain rfl : j = 0 := Fin.eq_zero j
  rw [RingHom.comp_apply,hx,ht]


variable {I₂ : Ideal (MvPolynomial (Fin 3 × V) S)}

/-- The two vertices of the double envelope are near on every element. -/
theorem near_vertices
    {h₀ : S.ideal.map C ≤ I₀} (E : DividedPowerEnvelope S C I₀ h₀)
    {h₁ : S.ideal.map C ≤ I₁} (F : DividedPowerEnvelope S C I₁ h₁)
    (d : Fin 2 → E.object →+* F.object)
    (k : I₁ = RingHom.ker (aug 1))
    (hd : ∀ i, E.object.dividedPowers.IsDPMorphism F.object.dividedPowers (d i))
    (hc : ∀ i, (d i).comp (c E) = c F)
    (hx : ∀ i t, d i (xx E (0,t)) = xx F (i,t)) :
    Near (c E) F.object (d 0) (d 1) := by
  let M := botDPRing (F.object ⧸ F.object.ideal)
  let q := Ideal.Quotient.mk F.object.ideal
  have hq : F.object.dividedPowers.IsDPMorphism M.dividedPowers q :=
    HodgeTateZero.pd_vanish _ _ _ (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have he : q.comp (d 1) = q.comp (d 0) := by
    apply pd_ext E M (hq.comp _ (hd 1)) (hq.comp _ (hd 0))
    · erw [RingHom.comp_assoc,RingHom.comp_assoc,hc,hc]
    intro i t
    obtain rfl : i = 0 := Fin.eq_zero i
    change q (d 1 (xx E (0,t))) = q (d 0 (xx E (0,t)))
    rw [hx,hx]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply F.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    rw [k,RingHom.mem_ker,map_sub,eval₂Hom_X',eval₂Hom_X',sub_self]
  exact ⟨RingHom.congr_fun ((hc 0).trans (hc 1).symm),fun a =>
    Ideal.Quotient.eq.mp (RingHom.congr_fun he a)⟩

local notation:max "δ" i:arg j:arg =>
  SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (i : Fin 3)) (j : Fin 2)

/-- The alternating three-term equation modulo p gives a natural cocycle
on all pairs of nearby PD points of the first envelope. -/
theorem envelope_path
    {h₀ : S.ideal.map C ≤ I₀} (E : DividedPowerEnvelope S C I₀ h₀)
    {h₁ : S.ideal.map C ≤ I₁} (F : DividedPowerEnvelope S C I₁ h₁)
    (d : Fin 2 → E.object →+* F.object)
    {h₂ : S.ideal.map C ≤ I₂} (H : DividedPowerEnvelope S C I₂ h₂) (p : ℕ)
    (h : I₀ = RingHom.ker (aug 0)) (k : I₁ = RingHom.ker (aug 1))
    (j : I₂ = RingHom.ker (aug 2))
    (hd : ∀ i, E.object.dividedPowers.IsDPMorphism F.object.dividedPowers (d i))
    (hc : ∀ i, (d i).comp (c E) = c F)
    (hx : ∀ i t, d i (xx E (0,t)) = xx F (i,t))
    (r : Fin 3 → F.object →+* H.object)
    (hr : ∀ i, F.object.dividedPowers.IsDPMorphism H.object.dividedPowers (r i))
    (rc : ∀ i, (r i).comp (c F) = c H)
    (rx : ∀ i a t, r i (xx F (a,t)) = xx H (δ i a,t))
    (w : F.object) (hw : (p : H.object) ∣ r 0 w - r 1 w + r 2 w) :
    ∃ L : (M : DividedPowerRing.{u}) → (E.object →+* M) → (E.object →+* M) → M,
      OnEnvelope p E.object (c E) L ∧
      ∀ (M : DividedPowerRing.{u}) (l : F.object →+* M),
        F.object.dividedPowers.IsDPMorphism M.dividedPowers l →
        L M (l.comp (d 0)) (l.comp (d 1)) = l w := by
  obtain ⟨L,hL⟩ := pair_value E F d hc hx w
  refine ⟨L,⟨?_,?_⟩,hL⟩
  · intro M hm f g l hf hg hl hn ho
    let a : Fin 3 → E.object →+* M := ![f,g,l]
    have ha (i) : Near (c E) M (a 0) (a i) := by
      fin_cases i
      · exact ⟨fun _ => rfl,fun z => by change f z - f z ∈ _; rw [sub_self]; exact Ideal.zero_mem _⟩
      · exact hn
      exact near_trans _ hn ho
    have hp (i) : E.object.dividedPowers.IsDPMorphism M.dividedPowers (a i) := by
      fin_cases i
      · exact hf
      · exact hg
      exact hl
    obtain ⟨t,ht,tc,tx⟩ := tuple_pd s v E H h j M a hf ha
    have he (i : Fin 3) (o : Fin 2) : (t.comp (r i)).comp (d o) = a (δ i o) := by
      apply vertex_ext E F d M (ht.comp _ (hr i)) o (hd o) (hc o) (hx o) (hp _)
      · rw [RingHom.comp_assoc,rc,tc]
        exact RingHom.ext (ha _).1
      intro b
      rw [RingHom.comp_apply,rx,tx]
    have val (i : Fin 3) : L M (a (δ i 0)) (a (δ i 1)) = t (r i w) := by
      rw [← he,← he]
      exact hL _ _ (ht.comp _ (hr i))
    have ht' := map_dvd t hw
    rw [map_natCast, hm, zero_dvd_iff, map_add, map_sub] at ht'
    change L M (a (δ 2 0)) (a (δ 2 1)) + L M (a (δ 0 0)) (a (δ 0 1)) =
      L M (a (δ 1 0)) (a (δ 1 1))
    rw [val,val,val]
    exact sub_eq_zero.mp (by rw [← ht']; abel)
  intro M N t ht f g hf hg hn
  let a : Fin 2 → E.object →+* M := ![f,g]
  have ha (i) : Near (c E) M (a 0) (a i) := by
    fin_cases i
    · exact ⟨fun _ => rfl,fun z => by change f z - f z ∈ _; rw [sub_self]; exact Ideal.zero_mem _⟩
    exact hn
  obtain ⟨l,hl,lc,lx⟩ := tuple_pd s v E F h k M a hf ha
  have e₀ := vertex_ext E F d M hl 0 (hd 0) (hc 0) (hx 0) hf lc (lx 0)
  have e₁ := vertex_ext E F d M hl 1 (hd 1) (hc 1) (hx 1) hg
    (lc.trans (RingHom.ext hn.1)) (lx 1)
  rw [← e₀,← e₁,hL _ _ hl,← RingHom.comp_assoc,← RingHom.comp_assoc]
  exact (hL _ _ (ht.comp _ hl)).symm

end Substitution

end Masullo.ADIV.PrimeComparison.HodgeTateForms
