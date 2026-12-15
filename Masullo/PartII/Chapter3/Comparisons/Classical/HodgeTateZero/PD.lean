module

public import Masullo.Bridges.Stacks.Envelope
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Roots
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import StacksFrontier.RingTheory.Smooth.Lifting

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. The closed fibre of the two
cofaces. We test first in the reduced envelope itself, and then in
square-zero thickenings. This recognizes relative Frobenius even when
the characteristic-p base has nilpotents. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateZero

open Crystalline MvPolynomial

universe u

section Faces

variable {S : DividedPowerRing.{u}} {V T : Type u} [CommRing T]
  (s : S →+* T) (v : V → T)
local notation "P" n:arg => MvPolynomial (Fin (n+1) × V) S
local notation "aug" n:arg => (eval₂Hom s (fun i : Fin (n+1) × V => v (Prod.snd i)))
local notation "X₀" i:arg => (X (0, i) : P 0)
variable {I : Ideal (MvPolynomial (Fin 1 × V) S)} {J : Ideal (MvPolynomial (Fin 2 × V) S)}

/-- Augmentation of a polynomial envelope with a surjective presentation. -/
theorem pd_augmentation {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : I = RingHom.ker (aug 0)) (hs : Function.Surjective (aug 0)) :
    ∃ ε : E.object →+* T, Function.Surjective ε ∧ RingHom.ker ε = E.object.ideal ∧
      ε.comp E.algebraMap.toRingHom = aug 0 ∧ ε.comp E.structureMap.toRingHom = s := by
  obtain ⟨_, f, hf, _, hsur, hk, _⟩ := dividedPowerEnvelope_factorization S C I hI E
  let g := (Ideal.quotEquivOfEq h).trans ((aug 0).quotientKerEquivOfSurjective hs)
  have e : (g.toRingHom.comp f).comp E.algebraMap.toRingHom = aug 0 := by
    rw [RingHom.comp_assoc, hf]
    exact RingHom.ext fun z => rfl
  refine ⟨g.toRingHom.comp f, g.surjective.comp hsur, ?_, e, ?_⟩
  · rw [← hk]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply,
      ← map_zero g.toRingHom,
      show ∀ a b, g.toRingHom a = g.toRingHom b ↔ a = b from fun _ _ => g.injective.eq_iff]
  · rw [← E.algebraMap_comp, ← RingHom.comp_assoc, e]
    exact RingHom.ext (eval₂Hom_C _ _)

/-- Lift the inclusion of either vertex to the envelope. -/
theorem pd_face {hI : S.ideal.map C ≤ I} {hJ : S.ideal.map C ≤ J}
    (E : DividedPowerEnvelope S C I hI) (F : DividedPowerEnvelope S C J hJ)
    (h : I = RingHom.ker (aug 0)) (h' : J = RingHom.ker (aug 1)) (i : Fin 2) :
    ∃ f : E.object →+* F.object, E.object.dividedPowers.IsDPMorphism F.object.dividedPowers f ∧
      f.comp E.structureMap.toRingHom = F.structureMap.toRingHom ∧
      ∀ t, f (E.algebraMap.toRingHom (X₀ t)) = F.algebraMap.toRingHom (X (i,t)) := by
  let g : P 0 →+* P 1 := eval₂Hom C (fun j => X (i, j.2))
  have gc : g.comp C = C := RingHom.ext (eval₂Hom_C _ _)
  have hg : (aug 1).comp g = aug 0 := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply, show g (C x) = C x from RingHom.congr_fun gc x,
        eval₂Hom_C, eval₂Hom_C]
    · intro j
      simp only [g, RingHom.comp_apply, eval₂Hom_X']
  have hi : I.map g ≤ J := by
    rw [h, h', Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg]
  let b := F.algebraMap.toRingHom.comp g
  have hc : b.comp C = F.structureMap.toRingHom := by
    rw [RingHom.comp_assoc, gc, F.algebraMap_comp]
  have hb : I.map b ≤ F.object.ideal :=
    (Ideal.map_map _ _).ge.trans ((Ideal.map_mono hi).trans F.algebraMap.ideal_comp)
  obtain ⟨f, hf, hd⟩ := AffineCharts.envelope_exists E F.object b hb
    (hc.symm ▸ F.structureMap.isDPMorphism)
  refine ⟨f, hd, by rw [← E.algebraMap_comp, ← RingHom.comp_assoc, hf, hc], fun t => ?_⟩
  exact (RingHom.congr_fun hf _).trans (congrArg F.algebraMap.toRingHom (eval₂Hom_X' _ _ _))

/-- Two points of the first envelope with the same reduction give a test
point of the double envelope. -/
theorem pd_pair {hI : S.ideal.map C ≤ I} {hJ : S.ideal.map C ≤ J}
    (E : DividedPowerEnvelope S C I hI) (F : DividedPowerEnvelope S C J hJ)
    (h : I = RingHom.ker (aug 0)) (h' : J = RingHom.ker (aug 1))
    (d : Fin 2 → E.object →+* F.object)
    (hd : ∀ i, E.object.dividedPowers.IsDPMorphism F.object.dividedPowers (d i))
    (hc : ∀ i, (d i).comp E.structureMap.toRingHom = F.structureMap.toRingHom)
    (hx : ∀ i t, d i (E.algebraMap.toRingHom (X₀ t)) = F.algebraMap.toRingHom (X (i,t)))
    (M : DividedPowerRing.{u}) (f : Fin 2 → E.object →+* M)
    (hf : ∀ i, E.object.dividedPowers.IsDPMorphism M.dividedPowers (f i))
    (hf' : ∀ i, (f i).comp E.structureMap.toRingHom = (f 0).comp E.structureMap.toRingHom)
    (he : ∀ i x, f i x - f 0 x ∈ M.ideal) :
    ∃ g : F.object →+* M, ∀ i, g.comp (d i) = f i := by
  let b := eval₂Hom ((f 0).comp E.structureMap.toRingHom)
    (fun j : Fin 2 × V => f j.1 (E.algebraMap.toRingHom (X₀ j.2)))
  let l : P 1 →+* P 0 := eval₂Hom C (fun j => X₀ j.2)
  let q := Ideal.Quotient.mk M.ideal
  have hl : (aug 0).comp l = aug 1 := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, l, eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply, l, eval₂Hom_X']
  have eq : q.comp b = ((q.comp (f 0)).comp E.algebraMap.toRingHom).comp l := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, l, b, eval₂Hom_C]
      rw [show E.algebraMap.toRingHom (C z) = _ from RingHom.congr_fun E.algebraMap_comp z]
    · intro j
      simp only [RingHom.comp_apply, b, l, eval₂Hom_X']
      exact Ideal.Quotient.eq.mpr (he _ _)
  have hb : J.map b ≤ M.ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    have hz' : l z ∈ I := by
      rw [h, RingHom.mem_ker, ← RingHom.comp_apply, hl]
      exact RingHom.mem_ker.mp (h' ▸ hz)
    have hm := (hf 0).ideal_comp (Ideal.mem_map_of_mem (f 0)
      (E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hz')))
    change b z ∈ M.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun eq z).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  have bc : b.comp C = (f 0).comp E.structureMap.toRingHom := RingHom.ext (eval₂Hom_C _ _)
  obtain ⟨g, hg, gd⟩ := AffineCharts.envelope_exists F M b hb
    (by rw [bc]; exact (hf 0).comp _ E.structureMap.isDPMorphism)
  have gc : g.comp F.structureMap.toRingHom = (f 0).comp E.structureMap.toRingHom := by
    rw [← F.algebraMap_comp, ← RingHom.comp_assoc, hg, bc]
  refine ⟨g, fun i => ?_⟩
  have es : (g.comp (d i)).comp E.structureMap.toRingHom = (f i).comp E.structureMap.toRingHom := by
    rw [RingHom.comp_assoc, hc, gc, hf' i]
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E M (.mk' (gd.comp _ (hd i))) (.mk' (hf i)) ?_ ?_)
  · apply DividedPowers.DPMorphism.ext
    exact funext (RingHom.congr_fun es)
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [← E.algebraMap_comp] at es
    exact RingHom.congr_fun es z
  · rintro ⟨j,t⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    change g (d i (E.algebraMap.toRingHom (X₀ t))) = _
    rw [hx]
    exact (RingHom.congr_fun hg _).trans (eval₂Hom_X' _ _ _)

/-- An equalized function modulo p has equal values on any such pair. -/
theorem pd_test {hI : S.ideal.map C ≤ I} {hJ : S.ideal.map C ≤ J}
    (E : DividedPowerEnvelope S C I hI) (F : DividedPowerEnvelope S C J hJ)
    (h : I = RingHom.ker (aug 0)) (h' : J = RingHom.ker (aug 1))
    (d : Fin 2 → E.object →+* F.object)
    (hd : ∀ i, E.object.dividedPowers.IsDPMorphism F.object.dividedPowers (d i))
    (hc : ∀ i, (d i).comp E.structureMap.toRingHom = F.structureMap.toRingHom)
    (hx : ∀ i t, d i (E.algebraMap.toRingHom (X₀ t)) = F.algebraMap.toRingHom (X (i,t)))
    (p : ℕ) (w : E.object) (hw : (p : F.object) ∣ d 1 w - d 0 w)
    (M : DividedPowerRing.{u}) (hm : (p : M) = 0) (f g : E.object →+* M)
    (hf : E.object.dividedPowers.IsDPMorphism M.dividedPowers f)
    (hg : E.object.dividedPowers.IsDPMorphism M.dividedPowers g)
    (hb : f.comp E.structureMap.toRingHom = g.comp E.structureMap.toRingHom)
    (he : ∀ x, f x - g x ∈ M.ideal) : f w = g w := by
  let a : Fin 2 → E.object →+* M := fun i => if i = 0 then g else f
  obtain ⟨k, hk⟩ := pd_pair s v E F h h' d hd hc hx M a
    (by intro i; unfold a; split <;> assumption)
    (by intro i; change (a i).comp _ = g.comp _; unfold a; split; rfl; exact hb)
    (by
      intro i x
      change a i x - g x ∈ _
      unfold a
      split
      · rw [sub_self]; exact Ideal.zero_mem _
      · exact he _)
  have hv := map_dvd k hw
  rw [map_natCast, hm, zero_dvd_iff, map_sub, sub_eq_zero] at hv
  exact (RingHom.congr_fun (hk 1) w).symm.trans (hv.trans (RingHom.congr_fun (hk 0) w))

end Faces

section Residue

variable (p : ℕ) [hp : Fact p.Prime] {k R T Z : Type u} [CommRing k] [CommRing R]
  [Algebra k R] [Algebra.Smooth k R] [CommRing T] [CommRing Z]
  (r : R →+* T) (E : DividedPowerRing.{u}) (ε : E →+* T)
local notation "P" => Ideal.span {(p : E)}
local notation "π" => Ideal.Quotient.mk P

/-- The reduction of the PD ideal consists of elements killed by Frobenius. -/
theorem pd_same_power (hk : RingHom.ker ε = E.ideal) (x y : E) (h : ε x = ε y) :
    π x ^ p = π y ^ p := by
  have hl : x - y ∈ E.ideal := by rw [← hk, RingHom.mem_ker, map_sub, h, sub_self]
  have he : π (x - y) ^ p = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact dp_pow_mem_prime E.dividedPowers hl
  have hz : (p : E ⧸ P) = 0 := (map_natCast (π) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨a, ha⟩ := exists_add_pow_prime_eq hp.out (π (x - y)) (π y)
  rwa [← map_add, sub_add_cancel, he, zero_add, hz, zero_mul, zero_mul, zero_mul, add_zero] at ha

/-- Smoothness gives a section of the PD augmentation modulo p, compatible
with all the indicated coefficients. -/
theorem pd_section (hs : Function.Surjective r) (hr : RingHom.ker r = Ideal.span {(p : R)})
    (hε : Function.Surjective ε) (hk : RingHom.ker ε = E.ideal)
    (c : k →+* E) (hc : ∀ a, ε (c a) = r (algebraMap k R a)) :
    ∃ l : T →+* E ⧸ P, (∀ a, l (r (algebraMap k R a)) = π (c a)) ∧
      ∀ x, l (ε x) - π x ∈ E.ideal.map (π) := by
  let K := E.ideal.map (π)
  let q := (Ideal.Quotient.mk K).comp (π)
  have hq : RingHom.ker ε ≤ RingHom.ker q := by
    rw [hk]
    exact fun x hx => RingHom.mem_ker.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let t := RingHom.liftOfSurjective ε hε ⟨q, hq⟩
  have ht (x : E) : t (ε x) = q x := RingHom.liftOfSurjective_comp_apply ε hε ⟨q, hq⟩ x
  let := ((π).comp c).toAlgebra
  let g : R →ₐ[k] (E ⧸ P) ⧸ K :=
    { t.comp r with
      commutes' := fun a => by
        change t (r (algebraMap k R a)) = _
        rw [← hc, ht]; rfl }
  have hn : Ideal.IsLocallyNilpotent K := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective (π) Ideal.Quotient.mk_surjective).mp hz
    exact ⟨p, (map_pow (π) _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (dp_pow_mem_prime E.dividedPowers ha))⟩
  obtain ⟨f, hf⟩ := main_theorem07K4 k R _ K hn g
  have hl : RingHom.ker r ≤ RingHom.ker f.toRingHom := by
    rw [hr, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    exact (map_natCast (π) p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let l := RingHom.liftOfSurjective r hs ⟨f.toRingHom, hl⟩
  have lr (x) : l (r x) = f x := RingHom.liftOfSurjective_comp_apply r hs ⟨_, hl⟩ x
  refine ⟨l, fun a => (lr _).trans (f.commutes a), fun x => ?_⟩
  obtain ⟨z, hz⟩ := hs (ε x)
  rw [← hz, lr, ← Ideal.Quotient.eq]
  exact (DFunLike.congr_fun hf z).trans ((congrArg t hz).trans (ht x))

/-- A map killing the full PD ideal preserves divided powers. -/
theorem pd_vanish (M : DividedPowerRing.{u}) (f : E →+* M) (hf : E.ideal ≤ RingHom.ker f) :
    E.dividedPowers.IsDPMorphism M.dividedPowers f := by
  refine ⟨((Ideal.map_eq_bot_iff_le_ker _).mpr hf).le.trans bot_le, fun {n} x hx => ?_⟩
  rw [RingHom.mem_ker.mp (hf hx)]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [E.dividedPowers.dpow_zero hx, map_one, M.dividedPowers.dpow_zero (Ideal.zero_mem _)]
  · rw [M.dividedPowers.dpow_eval_zero hn]
    exact (RingHom.mem_ker.mp (hf (E.dividedPowers.dpow_mem hn hx))).symm

/-- Comparing both evaluations in the PD quotient eliminates the
divided-power variables. Dual-number tests then detect the functions
coming from the Frobenius twist. -/
theorem pd_equalizer (hs : Function.Surjective r) (hr : RingHom.ker r = Ideal.span {(p : R)})
    (hε : Function.Surjective ε) (hk : RingHom.ker ε = E.ideal)
    (hP : E.dividedPowers.IsSubDPIdeal P)
    (c : k →+* E) (hc : ∀ a, ε (c a) = r (algebraMap k R a))
    (b : k →+* Z) (y : R →+* Z) (m : Z →+* E ⧸ P)
    (hz : (p : Z) = 0) (hy : ∀ a, y (algebraMap k R a) = b a ^ p)
    (hext : ∀ {M : Type u} [CommRing M] (f g : Z →+* M),
      (∀ a, f (b a) = g (b a)) → (∀ a, f (y a) = g (y a)) → f = g)
    (mb : ∀ a, m (b a) = π (c a))
    (my : ∀ a, ∃ x, ε x = r a ∧ m (y a) = π x ^ p) :
    Function.Injective m ∧ ∀ w : E,
      (∀ (M : DividedPowerRing.{u}), (p : M) = 0 → ∀ f g : E →+* M,
        E.dividedPowers.IsDPMorphism M.dividedPowers f →
        E.dividedPowers.IsDPMorphism M.dividedPowers g →
        f.comp c = g.comp c → (∀ x, f x - g x ∈ M.ideal) → f w = g w) →
      π w ∈ Set.range m := by
  have hpt : (p : T) = 0 := (map_natCast r p).symm.trans
    (RingHom.mem_ker.mp (hr.symm ▸ Ideal.mem_span_singleton_self _))
  have hpc : (p : E ⧸ P) = 0 := (map_natCast (π) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let t := Ideal.Quotient.lift P ε (show P ≤ RingHom.ker ε by rw [hk]; exact hP.isSubideal)
  let e := t.comp m
  have eb (a) : e (b a) = r (algebraMap k R a) :=
    (congrArg t (mb a)).trans (hc a)
  have ey (a) : e (y a) = r a ^ p := by
    obtain ⟨x, hx, hy'⟩ := my a
    rw [← hx, ← show t (π x) = ε x from rfl, ← map_pow, ← hy']
    rfl
  obtain ⟨hi, hIm⟩ := frobenius_image p b y r e hz hs hr hy eb ey hext
  refine ⟨fun x z h => hi (congrArg t h), fun w hw => ?_⟩
  obtain ⟨l, lc, hl⟩ := pd_section p r E ε hs hr hε hk c hc
  have hle : l.comp e = m := by
    apply hext
    · intro a
      rw [RingHom.comp_apply, eb, lc, mb]
    · intro a
      obtain ⟨x, hx, hmx⟩ := my a
      obtain ⟨z, hz'⟩ := Ideal.Quotient.mk_surjective (l (ε x))
      have hz'' : ε z = ε x := by
        have hm := hl x
        rw [← hz', ← map_sub, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hm
        obtain ⟨a, ha, he⟩ := hm
        have hh : ε (z - x) = 0 :=
          (congrArg t he.symm).trans (show ε a = 0 from RingHom.mem_ker.mp (hk.symm ▸ ha))
        rwa [map_sub, sub_eq_zero] at hh
      rw [RingHom.comp_apply, ey, ← hx, map_pow, ← hz', hmx]
      exact pd_same_power p E ε hk z x hz''
  have hsec : l (ε w) = π w := by
    have hd : E.dividedPowers.IsSubDPIdeal (P ⊓ E.ideal) :=
      (inf_eq_left.mpr hP.isSubideal).symm ▸ hP
    let M := DividedPowerRing.of _ _ (DividedPowers.Quotient.dividedPowers E.dividedPowers hd)
    refine hw M hpc (l.comp ε) (π) (pd_vanish E M _ ?_)
      (DividedPowers.Quotient.isDPMorphism _ hd) ?_ hl
    · intro x hx
      exact RingHom.mem_ker.mpr ((congrArg l (RingHom.mem_ker.mp (hk.symm ▸ hx))).trans (map_zero _))
    · exact RingHom.ext fun a => (congrArg l (hc a)).trans (lc a)
  obtain ⟨a, ha⟩ := hs (ε w)
  suffices r a ∈ Set.range e by
    obtain ⟨z, h⟩ := this
    exact ⟨z, (RingHom.congr_fun hle z).symm.trans ((congrArg l (h.trans ha)).trans hsec)⟩
  apply hIm
  intro M _ L hL hm f g hfg hL'
  classical
  let W := DividedPowerRing.of M L (DividedPowers.OfSquareZero.dividedPowers hL)
  have lift (u : R →+* M) : ∃ v : T →+* M, ∀ x, v (r x) = u x := by
    have hu : RingHom.ker r ≤ RingHom.ker u := by
      rw [hr, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hm]
    exact ⟨_, RingHom.liftOfSurjective_comp_apply r hs ⟨u, hu⟩⟩
  obtain ⟨f', hf'⟩ := lift f
  obtain ⟨g', hg'⟩ := lift g
  have kill (u : T →+* M) : E.ideal ≤ RingHom.ker (u.comp ε) := by
    rw [← hk]
    exact fun x hx => RingHom.mem_ker.mpr ((congrArg u (RingHom.mem_ker.mp hx)).trans (map_zero _))
  rw [← hf', ← hg', ha]
  refine hw W hm (f'.comp ε) (g'.comp ε) (pd_vanish E W _ (kill _))
    (pd_vanish E W _ (kill _)) (RingHom.ext fun x => ?_) (fun x => ?_)
  · change f' (ε (c x)) = g' (ε (c x))
    rw [hc, hf', hg', hfg]
  · change f' (ε x) - g' (ε x) ∈ L
    obtain ⟨z, hz'⟩ := hs (ε x)
    rw [← hz', hf', hg']
    exact hL' _

end Residue

end Masullo.ADIV.PrimeComparison.HodgeTateZero
