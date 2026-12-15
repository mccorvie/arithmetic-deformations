module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Toric
public import Masullo.PartII.Chapter3.PrimewiseComparison.ToricFibre_Completion
public import Masullo.PartII.Chapter3.PrimewiseComparison.ToricFibre_Chart
import Mathlib.RingTheory.DividedPowers.Padic
import Mathlib.Algebra.Ring.GeomSum
import Masullo.PartII.Chapter3.Prismatic.FrobeniusDivisibility
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-! §II.3.7.1. Changing the divided power base on the toric crystalline fibre. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open Crystalline TauCeti
universe u

section

/-- The largest ideal of a subring on which all the ambient powers are internal. -/
private def internalIdeal {R : Type u} [CommRing R] {I : Ideal R} (γ : DividedPowers I)
    (S : Subring R) : Ideal S where
  carrier := {x | (x : R) ∈ I ∧ ∀ n, γ.dpow n (x : R) ∈ S}
  zero_mem' := by
    refine ⟨I.zero_mem, fun n => ?_⟩
    change γ.dpow n 0 ∈ S
    rcases eq_or_ne n 0 with rfl | hn
    · rw [γ.dpow_zero I.zero_mem]
      exact S.one_mem
    · rw [γ.dpow_eval_zero hn]
      exact S.zero_mem
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨I.add_mem hx hy, fun n => ?_⟩
    change γ.dpow n ((x : R) + (y : R)) ∈ S
    rw [γ.dpow_add hx hy]
    exact S.sum_mem fun _ _ => S.mul_mem (hx' _) (hy' _)
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    refine ⟨I.mul_mem_left (a : R) hx, fun n => ?_⟩
    change γ.dpow n ((a : R) * (x : R)) ∈ S
    rw [γ.dpow_mul hx]
    exact S.mul_mem (S.pow_mem a.property _) (hx' _)

private theorem internalPowers {R : Type u} [CommRing R] {I : Ideal R} (γ : DividedPowers I)
    (S : Subring R) :
    ∃ δ : DividedPowers (internalIdeal γ S), δ.IsDPMorphism γ S.subtype := by
  classical
  let K := internalIdeal γ S
  have hpow (n : ℕ) {x : S} (hx : x ∈ K) :
      ∃ y : S, ∃ _ : n ≠ 0 → y ∈ K, S.subtype y = γ.dpow n (S.subtype x) := by
    obtain ⟨hx, hy⟩ := hx
    refine ⟨⟨_, hy n⟩, fun hn => ⟨γ.dpow_mem hn hx, fun m => ?_⟩, rfl⟩
    change γ.dpow m (γ.dpow n (x : R)) ∈ S
    rw [γ.dpow_comp hn hx]
    exact S.mul_mem (natCast_mem S _) (hy _)
  have hs : γ.IsSubDPIdeal (K.map S.subtype) := by
    refine (DividedPowers.span_isSubDPIdeal_iff (S := S.subtype '' (K : Set S)) ?_).mpr ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    · rintro n hn _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := hpow n hx
      exact Ideal.subset_span ⟨y, hy hn, he⟩
  let ε := hs.dividedPowers γ
  have hm (n : ℕ) {x : S} (hx : x ∈ K) :
      ∃ y : S, ∃ _ : n ≠ 0 → y ∈ K, S.subtype y = ε.dpow n (S.subtype x) := by
    rw [show ε.dpow n (S.subtype x) = _ from
      hs.dpow_eq_of_mem γ (Ideal.mem_map_of_mem _ hx)]
    exact hpow n hx
  refine ⟨DividedPowers.ofInjective K _ S.subtype Subtype.val_injective ε rfl hm,
    hs.isSubideal, fun {n} x hx => ?_⟩
  rw [← hs.dpow_eq_of_mem γ (Ideal.mem_map_of_mem S.subtype hx)]
  simp only [DividedPowers.ofInjective, dite_eq_left (show x ∈ K from hx)]
  exact (hm n hx).choose_spec.choose_spec.symm

variable {A : DividedPowerRing.{u}} {P : Type u} [CommRing P] {c : A →+* P}
    {J : Ideal P}

private theorem liftEnvelopeMap {hc : A.ideal.map c ≤ J} (D : DividedPowerEnvelope A c J hc)
    (B : DividedPowerRing.{u}) (b : P →+* B)
    (hb : J.map b ≤ B.ideal) (ha : A.dividedPowers.IsDPMorphism B.dividedPowers (b.comp c)) :
    ∃ g : D.object →+* B, g.comp D.algebraMap.toRingHom = b ∧
      D.object.dividedPowers.IsDPMorphism B.dividedPowers g := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom c hc) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (D.homEquiv B a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((D.homEquiv B a).apply_symm_apply t)
  rw [D.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

/-- To test equality of arbitrary ring maps out of a relative envelope it suffices
to test the presenting ring and the powers of any additional ideal generators.
The target may have torsion. -/
theorem pdEnvelope_ringHom_ext {hc : A.ideal.map c ≤ J} (D : DividedPowerEnvelope A c J hc)
    {T : Type u} [CommRing T] {f g : D.object →+* T}
    {s : Set P} (hs : J = Ideal.span s ⊔ A.ideal.map c)
    (h : f.comp D.algebraMap.toRingHom = g.comp D.algebraMap.toRingHom)
    (hd : ∀ x ∈ s, ∀ n, let y := D.object.dividedPowers.dpow n (D.algebraMap.toRingHom x)
      f y = g y) : f = g := by
  let S := f.eqLocus g
  let b := D.algebraMap.toRingHom.codRestrict S fun x => RingHom.congr_fun h x
  let K := internalIdeal D.object.dividedPowers S
  have ha : A.ideal.map (b.comp c) ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have he : S.subtype ((b.comp c) x) = D.structureMap.toRingHom x :=
      RingHom.congr_fun D.algebraMap_comp x
    refine ⟨?_, fun n => ?_⟩
    · change S.subtype ((b.comp c) x) ∈ D.object.ideal
      rw [he]
      exact D.structureMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
    change D.object.dividedPowers.dpow n (S.subtype ((b.comp c) x)) ∈ S
    rw [he, D.structureMap.dpow_comp x hx]
    exact (RingHom.congr_fun D.algebraMap_comp _ : _ = D.structureMap.toRingHom
      (A.dividedPowers.dpow n x)) ▸ (b (c (A.dividedPowers.dpow n x))).property
  have hb : J.map b ≤ K := by
    refine (Ideal.map_mono (f := b) hs.le).trans ?_
    rw [Ideal.map_sup, Ideal.map_map]
    refine sup_le (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)) ha
    intro x hx
    have hJ : x ∈ J := hs.ge (Ideal.mem_sup_left (Ideal.subset_span hx))
    exact ⟨D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hJ), hd x hx⟩
  obtain ⟨δ, hδ⟩ := internalPowers D.object.dividedPowers S
  let B := DividedPowerRing.of S K δ
  have hd' : A.dividedPowers.IsDPMorphism δ (b.comp c) := by
    refine ⟨ha, fun {n} x hx => Subtype.ext ?_⟩
    change S.subtype (δ.dpow n ((b.comp c) x)) = S.subtype ((b.comp c) _)
    rw [← hδ.dpow_comp _ (ha (Ideal.mem_map_of_mem _ hx))]
    change D.object.dividedPowers.dpow n ((D.algebraMap.toRingHom.comp c) x) =
      (D.algebraMap.toRingHom.comp c) _
    rw [D.algebraMap_comp]
    exact D.structureMap.dpow_comp x hx
  obtain ⟨l, hl, hl'⟩ := liftEnvelopeMap D B b hb hd'
  have he : (S.subtype.comp l).comp D.algebraMap.toRingHom = D.algebraMap.toRingHom := by
    rw [RingHom.comp_assoc, hl]
    rfl
  have hi : S.subtype.comp l = RingHom.id _ := by
    refine congrArg DividedPowers.DPMorphism.toRingHom
      (envelopeHom_ext D D.object (.mk' (hδ.comp _ hl')) (.id _) ?_ he)
    apply DividedPowers.DPMorphism.ext
    funext x
    exact RingHom.congr_fun (show (S.subtype.comp l).comp D.structureMap.toRingHom =
      D.structureMap.toRingHom by rw [← D.algebraMap_comp, ← RingHom.comp_assoc, he]) x
  apply RingHom.ext
  intro x
  change x ∈ S
  have hx : S.subtype (l x) = x := RingHom.congr_fun hi x
  rw [← hx]
  exact (l x).property

end

section
variable (p : ℕ)
local notation:max "pI" T:arg => Ideal.span {(p : T)}
local notation:max "hat" T:arg => AdicCompletion (pI T) T
local notation:max "inc" T:arg => algebraMap T (hat T)

private theorem toricComplete (R : Type u) [CommRing R] :
    IsAdicComplete (pI (hat R)) (hat R) := by
  have h : IsAdicComplete ((pI R).map (inc R)) (hat R) :=
    (IsAdicComplete.map_algebraMap_iff (pI R) (hat R)).mpr
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem toricLift {R T : Type u} [CommRing R] [CommRing T]
    [IsAdicComplete (pI T) T] (f : R →+* T) :
    ∃ g : hat R →+* T, g.comp (inc R) = f := by
  have h : (pI R).map f ≤ pI T := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨AdicCompletion.liftOfComplete f h,
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f h)⟩

private theorem toricExt {R T : Type u} [CommRing R] [CommRing T]
    [IsHausdorff (pI T) T] {g h : hat R →+* T} (he : g.comp (inc R) = h.comp (inc R)) :
    g = h := by
  have hl (l : hat R →+* T) : (pI R).map (inc R) ≤ (pI T).comap l := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast]
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (hl _) (hl _) he

private theorem toricRegular {R T : Type u} [CommRing R] [CommRing T]
    (e : R ≃+* T) (hr : IsLeftRegular (p : R)) : IsLeftRegular (p : T) := by
  intro x y h
  apply e.symm.injective
  apply hr
  simpa only [map_mul, map_natCast] using congrArg e.symm h

variable {p} [Fact p.Prime]
    {A S : DividedPowerRing.{u}} {P Q : Type u} [CommRing P] [CommRing Q]
    {c : A →+* P} {d : S →+* Q} {J : Ideal P} {K : Ideal Q}

private theorem toricForward
    {hc : A.ideal.map c ≤ J} {hd : S.ideal.map d ≤ K}
    (D : DividedPowerEnvelope A c J hc) (T : DividedPowerEnvelope S d K hd)
    (hA : A.ideal = ⊥) (b : P →+* Q)
    (hK : K = J.map b ⊔ S.ideal.map d) :
    ∃ f : D.object →+* T.object, f.comp D.algebraMap.toRingHom = T.algebraMap.toRingHom.comp b ∧
      D.object.dividedPowers.IsDPMorphism T.object.dividedPowers f := by
  apply liftEnvelopeMap D T.object
  · rw [← Ideal.map_map]
    exact (Ideal.map_mono (le_sup_left.trans hK.ge)).trans T.algebraMap.ideal_comp
  · refine DividedPowers.IsDPMorphism.on_span _ _ (hA.trans Ideal.span_empty.symm) ?_ ?_
    · exact fun x hx => (Set.notMem_empty x hx).elim
    · exact fun x hx => (Set.notMem_empty x hx).elim

private theorem toricBackward
    {hc : A.ideal.map c ≤ J} {hd : S.ideal.map d ≤ K}
    (D : DividedPowerEnvelope A c J hc) (T : DividedPowerEnvelope S d K hd)
    (hr : IsLeftRegular (p : hat D.object))
    (b : P →+* Q) (hK : K = J.map b ⊔ S.ideal.map d)
    (l : Q →+* hat D.object) (hl : l.comp b = (inc D.object).comp D.algebraMap.toRingHom) :
    ∃ g : T.object →+* hat D.object, g.comp T.algebraMap.toRingHom = l ∧
      ∀ x ∈ J, ∀ n, g (T.object.dividedPowers.dpow n (T.algebraMap.toRingHom (b x))) =
        inc D.object (D.object.dividedPowers.dpow n (D.algebraMap.toRingHom x)) := by
  have := toricComplete p D.object
  have reg (n : ℕ) : IsSMulRegular (hat D.object) (n.factorial : hat D.object) :=
    IsSMulRegular.natCast_of_coprime_isUnit hr.isSMulRegular primeToUnit (Nat.factorial_ne_zero _)
  let B := DividedPowerRing.of (hat D.object) (factorialDvdPowIdeal (hat D.object))
    (dividedPowersFactorialDvdPowIdeal reg)
  have hi : D.object.dividedPowers.IsDPMorphism B.dividedPowers (inc D.object) :=
    DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal _ _ _
  have hd' : S.dividedPowers.IsDPMorphism B.dividedPowers (l.comp d) :=
    DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal _ _ _
  have h : K.map l ≤ B.ideal := by
    rw [hK, Ideal.map_sup, Ideal.map_map, Ideal.map_map, hl, ← Ideal.map_map]
    exact sup_le ((Ideal.map_mono D.algebraMap.ideal_comp).trans hi.ideal_comp) hd'.ideal_comp
  obtain ⟨g, hg, hg'⟩ := liftEnvelopeMap T B l h hd'
  refine ⟨g, hg, fun x hx n => ?_⟩
  have hbx : b x ∈ K := hK.ge (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx))
  rw [hg'.map_dpow (T.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hbx)),
    hi.map_dpow (D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx))]
  have he : (g.comp T.algebraMap.toRingHom).comp b = (inc D.object).comp D.algebraMap.toRingHom := by
    rw [hg, hl]
  exact congrArg (B.dividedPowers.dpow n) (RingHom.congr_fun he x)

/-- Paper: Theorem II.3.7.1.2, p. 203. Compare completed envelopes when adjoining
a prescribed base PD ideal. We require a compatible map from the new presentation
to the completed ordinary envelope. Maps from the new presentation to the completed
relative envelope must be determined on the old presentation. Only the ordinary
side needs a regularity hypothesis. -/
theorem completedPD_changeBase
    {hc : A.ideal.map c ≤ J} {hd : S.ideal.map d ≤ K}
    (D : DividedPowerEnvelope A c J hc) (T : DividedPowerEnvelope S d K hd)
    (hA : A.ideal = ⊥) (hr : IsLeftRegular (p : D.object))
    (b : P →+* Q) (hK : K = J.map b ⊔ S.ideal.map d)
    (l : Q →+* hat D.object) (hl : l.comp b = (inc D.object).comp D.algebraMap.toRingHom)
    (hext : ∀ g h : Q →+* hat T.object, g.comp b = h.comp b → g = h) :
    IsLeftRegular (p : hat T.object) ∧ ∃ e : hat D.object ≃+* hat T.object,
      e.toRingHom.comp ((inc D.object).comp D.algebraMap.toRingHom) =
        (inc T.object).comp (T.algebraMap.toRingHom.comp b) ∧
      e.symm.toRingHom.comp ((inc T.object).comp T.algebraMap.toRingHom) = l := by
  have hR := toricComplete p D.object
  have hU := toricComplete p T.object
  have hreg : IsLeftRegular (p : hat D.object) := by
    simpa only [map_natCast] using (isLeftRegular_iff_isRegular.mp hr).adicCompletion.left
  obtain ⟨f, hf, hfd⟩ := toricForward D T hA b hK
  obtain ⟨g, hg, hgd⟩ := toricBackward D T hreg b hK l hl
  obtain ⟨F, hF⟩ := toricLift p ((inc T.object).comp f)
  obtain ⟨G, hG⟩ := toricLift p g
  have hFi : F.comp ((inc D.object).comp D.algebraMap.toRingHom) =
        (inc T.object).comp (T.algebraMap.toRingHom.comp b) := by
    rw [← RingHom.comp_assoc, hF, RingHom.comp_assoc, hf]
  have hGj : G.comp ((inc T.object).comp T.algebraMap.toRingHom) = l := by
    rw [← RingHom.comp_assoc, hG, hg]
  -- On the ordinary side, p-regularity already gives uniqueness.
  have hGF : G.comp F = RingHom.id _ := by
    apply completedPD_ext D hreg
    rw [RingHom.id_comp, RingHom.comp_assoc, RingHom.comp_assoc, hFi, ← RingHom.comp_assoc,
      hG, ← RingHom.comp_assoc, hg, hl]
  -- On the relative side, compare the extra divided powers directly before
  -- transporting p-regularity across the equivalence.
  have hFG : F.comp G = RingHom.id _ := by
    apply toricExt p
    rw [RingHom.id_comp, RingHom.comp_assoc, hG]
    apply pdEnvelope_ringHom_ext T (s := b '' (J : Set P)) hK
    · rw [RingHom.comp_assoc, hg]
      apply hext
      rw [RingHom.comp_assoc, hl, hFi, RingHom.comp_assoc]
    · rintro _ ⟨x, hx, rfl⟩ n
      have hi := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
      have e : f (D.algebraMap.toRingHom x) = T.algebraMap.toRingHom (b x) := RingHom.congr_fun hf x
      dsimp only [RingHom.comp_apply]
      rw [hgd x hx, ← e, ← hfd.map_dpow hi]
      exact RingHom.congr_fun hF _
  let e := RingEquiv.ofRingHom F G hFG hGF
  exact ⟨toricRegular p e hreg, e, hFi, hGj⟩

end

section

open MvPolynomial

variable {p : ℕ}
local notation:max "pI" T:arg => Ideal.span {(p : T)}
local notation:max "hat" T:arg => AdicCompletion (pI T) T
local notation:max "inc" T:arg => algebraMap T (hat T)

variable {A S R : Type u} [CommRing A] [CommRing S] [CommRing R] {ι κ : Type u}

private theorem toricCoeffMod (c : A →+* S) (σ : hat A ≃+* S)
    (hσ : σ.toRingHom.comp (inc A) = c) (s : S) : ∃ x, s - c x ∈ pI S := by
  let I := (pI A).map (inc A)
  obtain ⟨x, hx⟩ := (AdicCompletion.quotientMap_algebraMap_bijective_one
    (Submodule.fg_span_singleton (p : A))).surjective (Ideal.Quotient.mk I (σ.symm s))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hm : σ.symm s - inc A a ∈ I := Ideal.Quotient.eq.mp hx.symm
  have h := Ideal.mem_map_of_mem σ.toRingHom hm
  rw [map_sub, show σ.toRingHom (σ.symm s) = s from σ.apply_symm_apply s,
    show σ.toRingHom (inc A a) = c a from RingHom.congr_fun hσ a] at h
  dsimp only [I] at h
  rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact ⟨a, h⟩

private theorem toricPolyMod (c : A →+* S) (σ : hat A ≃+* S)
    (hσ : σ.toRingHom.comp (inc A) = c) (v : ι ≃ κ)
    (b : MvPolynomial ι A →+* MvPolynomial κ S)
    (hbC : ∀ x, b (C x) = C (c x)) (hbX : ∀ i, b (X i) = X (v i))
    (y : MvPolynomial κ S) : ∃ x, y - b x ∈ pI (MvPolynomial κ S) := by
  let π := Ideal.Quotient.mk (pI (MvPolynomial κ S))
  suffices π y ∈ (π.comp b).range by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Ideal.Quotient.eq.mp hx.symm⟩
  induction y using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨x, hx⟩ := toricCoeffMod c σ hσ s
    refine ⟨C x, ?_⟩
    rw [RingHom.comp_apply, hbC]
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have h := Ideal.mem_map_of_mem (C (σ := κ)) hx
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | mul_X x i hx =>
    rw [map_mul]
    refine mul_mem hx ⟨X (v.symm i), ?_⟩
    rw [RingHom.comp_apply, hbX, v.apply_symm_apply]

/-- Reduction of an onto presentation, allowing a coefficient extension
surjective modulo p. The kernel is generated by the old equations and p. -/
theorem toric_ker_mod_p {P Q : Type u} [CommRing P] [CommRing Q]
    (a : P →+* R) (ha : Function.Surjective a) (b : P →+* Q)
    (hb : ∀ y, ∃ x, y - b x ∈ pI Q) (q : Q →+* R ⧸ pI R)
    (hq : q.comp b = (Ideal.Quotient.mk _).comp a) :
    RingHom.ker q = (RingHom.ker a).map b ⊔ pI Q := by
  have hp : pI Q ≤ RingHom.ker q := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    exact (map_natCast (Ideal.Quotient.mk (pI R)) p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  refine le_antisymm ?_ (sup_le (Ideal.map_le_iff_le_comap.mpr ?_) hp)
  · intro y hy
    obtain ⟨x, hx⟩ := hb y
    have h : a x ∈ pI R := Ideal.Quotient.eq_zero_iff_mem.mp
      ((RingHom.congr_fun hq x).symm.trans
        (((RingHom.sub_mem_ker_iff q).mp (hp hx)).symm.trans (RingHom.mem_ker.mp hy)))
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
    obtain ⟨w, rfl⟩ := ha z
    have he : x - (p : P) * w ∈ RingHom.ker a := by
      rw [RingHom.sub_mem_ker_iff, map_mul, map_natCast, hz]
    have he' := Ideal.mem_map_of_mem b he
    rw [map_sub, map_mul, map_natCast] at he'
    have hy' := Ideal.add_mem ((RingHom.ker a).map b ⊔ pI Q)
      (Ideal.mem_sup_left he') (Ideal.mem_sup_right (Ideal.add_mem _ hx
        (Ideal.mem_span_singleton.mpr (dvd_mul_right _ (b w)))))
    rw [add_comm (y - b x), ← add_assoc, sub_add_cancel, add_comm (b x),
      sub_add_cancel] at hy'
    exact hy'
  · intro x hx
    change q (b x) = 0
    exact (RingHom.congr_fun hq x).trans
      ((congrArg (Ideal.Quotient.mk _) (RingHom.mem_ker.mp hx)).trans (map_zero _))

private theorem toricPolyExt {T : Type u} [CommRing T] [IsHausdorff (pI T) T]
    (c : A →+* S) (σ : hat A ≃+* S) (hσ : σ.toRingHom.comp (inc A) = c)
    (v : ι ≃ κ) (b : MvPolynomial ι A →+* MvPolynomial κ S)
    (hbC : ∀ x, b (C x) = C (c x)) (hbX : ∀ i, b (X i) = X (v i))
    (g h : MvPolynomial κ S →+* T) (he : g.comp b = h.comp b) : g = h := by
  have e : (g.comp C).comp σ.toRingHom = (h.comp C).comp σ.toRingHom := by
    apply toricExt p
    simp only [RingHom.comp_assoc, hσ]
    apply RingHom.ext
    intro x
    simpa only [RingHom.comp_apply, hbC] using RingHom.congr_fun he (C x)
  apply MvPolynomial.ringHom_ext
  · intro s
    obtain ⟨x, rfl⟩ := σ.surjective s
    exact RingHom.congr_fun e x
  · intro i
    obtain ⟨x, rfl⟩ := v.surjective i
    simpa only [RingHom.comp_apply, hbX] using RingHom.congr_fun he (X x)

variable [Fact p.Prime]
local notation:max "tor" δ:arg q:arg => ambientEnvelope (DividedPowerRing.of S (pI S) δ)
  (C (σ := κ))
  (Ideal.map (AlgHom.toRingHom (MvPolynomial.rename (id : κ → κ))) (RingHom.ker q))
local notation:max "Dt" δ:arg q:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (tor δ q))

/-- Paper: Theorem II.3.7.1.2, p. 203. The toric PD envelope over the completed
base with the prescribed powers on p is p-regular after completion. It identifies
with the completion of the ordinary PD envelope over the uncompleted base, with
the given coefficient map and a bijective relabelling of the unraised variables. -/
theorem toricFibre_equiv (δ : DividedPowers (pI S)) (c : A →+* S) (σ : hat A ≃+* S)
    (hσ : σ.toRingHom.comp (inc A) = c) (v : ι ≃ κ)
    (a : MvPolynomial ι A →+* R) (ha : Function.Surjective a)
    (q : MvPolynomial κ S →+* R ⧸ pI R)
    (hqC : ∀ x, q (C (c x)) = Ideal.Quotient.mk _ (a (C x)))
    (hqX : ∀ i, q (X (v i)) = Ideal.Quotient.mk _ (a (X i)))
    {hc : (botDPRing A).ideal.map (C (σ := ι)) ≤ RingHom.ker a}
    (D : DividedPowerEnvelope (botDPRing A) C (RingHom.ker a) hc)
    (hr : IsLeftRegular (p : D.object)) :
    IsLeftRegular (p : hat (Dt δ q)) ∧
      ∃ e : hat (D.object.carrier) ≃+* hat (Dt δ q),
        (∀ x : A, e (inc (D.object.carrier) (D.structureMap x)) =
          inc (Dt δ q) ((tor δ q).structureMap (c x))) ∧
        (∀ i, e (inc (D.object.carrier) (D.algebraMap.toRingHom (X i))) =
          inc (Dt δ q) ((tor δ q).algebraMap.toRingHom (X (v i)))) := by
  let b := MvPolynomial.eval₂Hom (C.comp c) (fun i => X (v i))
  have hbC (x) : b (C x) = C (c x) := MvPolynomial.eval₂Hom_C _ _ _
  have hbX (i) : b (X i) = X (v i) := MvPolynomial.eval₂Hom_X' _ _ _
  have hq : q.comp b = (Ideal.Quotient.mk _).comp a :=
    MvPolynomial.ringHom_ext
      (fun x => (congrArg q (hbC x)).trans (hqC x))
      (fun i => (congrArg q (hbX i)).trans (hqX i))
  have hK : (RingHom.ker q).map (rename (id : κ → κ)).toRingHom ⊔
      (pI S).map C = (RingHom.ker a).map b ⊔ (pI S).map C := by
    have hid : (rename (R := S) (id : κ → κ)).toRingHom = RingHom.id _ :=
      RingHom.ext rename_id_apply
    rw [hid, Ideal.map_id, toric_ker_mod_p a ha b (toricPolyMod c σ hσ v b hbC hbX) q hq,
      Ideal.map_span, Set.image_singleton, map_natCast, sup_assoc, sup_idem]
  let R₀ := D.object.carrier
  have := toricComplete p R₀
  obtain ⟨r, hr'⟩ := toricLift p ((inc R₀).comp D.structureMap.toRingHom)
  let l := MvPolynomial.eval₂Hom (r.comp σ.symm.toRingHom) fun k =>
    inc R₀ (D.algebraMap.toRingHom (X (v.symm k)))
  have hl : l.comp b = (inc R₀).comp D.algebraMap.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      have hx : σ.symm (c x) = inc A x := σ.symm_apply_eq.mpr (RingHom.congr_fun hσ x).symm
      rw [RingHom.comp_apply, hbC, show l (C (c x)) = r (σ.symm (c x)) from eval₂Hom_C _ _ _,
        hx]
      exact (RingHom.congr_fun hr' x).trans
        (congrArg (inc R₀) (RingHom.congr_fun D.algebraMap_comp x).symm)
    · intro i
      simp only [RingHom.comp_apply, hbX, l, eval₂Hom_X', v.symm_apply_apply]
      rfl
  let T := ambientEnvelope (DividedPowerRing.of S (pI S) δ) (C (σ := κ))
    ((RingHom.ker q).map (rename (id : κ → κ)).toRingHom)
  let U := T.object.carrier
  have hU := toricComplete p U
  obtain ⟨ht, e, he, -⟩ := completedPD_changeBase D T rfl hr b hK l hl
    (toricPolyExt c σ hσ v b hbC hbX)
  refine ⟨ht, e, fun x => ?_, fun i => ?_⟩
  · exact (congrArg (e.toRingHom.comp (inc R₀))
      (RingHom.congr_fun D.algebraMap_comp x).symm).trans
      ((RingHom.congr_fun he (C x)).trans (congrArg (inc U)
        ((congrArg T.algebraMap.toRingHom (hbC x)).trans
          (RingHom.congr_fun T.algebraMap_comp (c x)))))
  · exact (RingHom.congr_fun he (X i)).trans
      (congrArg ((inc U).comp T.algebraMap.toRingHom) (hbX i))

end

section

open Nat
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]

/-- Paper: Theorem II.3.7.1.2, p. 203. In a p-regular complete ring the j-th
divided power modulo pⁿ is determined by its argument modulo p raised to
n + vₚ(j!). The estimate is for elements of the divided power ideal. -/
theorem toric_dpow_precision [IsAdicComplete (Ideal.span {(p : R)}) R]
    (hr : IsLeftRegular (p : R)) {I : Ideal R} (γ : DividedPowers I)
    (n j : ℕ) {x y : R} (hx : x ∈ I) (hy : y ∈ I)
    (h : (p : R) ^ (n + j.factorial.factorization p) ∣ x - y) :
    (p : R) ^ n ∣ γ.dpow j x - γ.dpow j y := by
  have hd := h.trans (sub_dvd_pow_sub_pow x y j)
  rw [← γ.factorial_mul_dpow_eq_pow hx, ← γ.factorial_mul_dpow_eq_pow hy, ← mul_sub] at hd
  have hu := primeToUnit (R := R) _ (coprime_ordCompl hp.out (factorial_ne_zero j))
  have hfac : (p : R) ^ j.factorial.factorization p * (ordCompl[p] j.factorial : R) =
      (j.factorial : R) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact congrArg (fun m : ℕ => (m : R)) (ordProj_mul_ordCompl_eq_self j.factorial p)
  obtain ⟨z, hz⟩ := hd
  rw [← hfac, mul_assoc, add_comm n, pow_add, mul_assoc] at hz
  have he := hr.pow _ hz
  exact (hu.dvd_mul_left).mp ⟨z, he⟩

end

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (N : Normalization G) (p : Nat.Primes) (W : Finset R) (a : ℕ)
    (L : LambdaAlgebra G (MvPolynomial (Fin (a+1) × W) A))

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => G.I.map (algebraMap A B)
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "hat" T:arg => AdicCompletion (pI T) T
local notation "V" => Fin (a+1) × W
local notation "P" => MvPolynomial V A
local notation "aug" => MvPolynomial.eval₂Hom
  (RingHom.comp (algebraMap A₀ R) (Ideal.Quotient.mk G.I)) (fun i : V => Subtype.val (Prod.snd i))
local notation "E" => N.envelope L (RingHom.ker aug)
local notation "H" => Ideal.map (algebraMap P E)
  (Ideal.map (algebraMap A P) ((pI A) ⊔ G.I))
local notation "Ep" => AdicCompletion H E

private theorem toricBase_ext {U : Type u} [CommRing U] [IsHausdorff (pI U) U]
    (σ : hat A₀ ≃+* S)
    (hσ : σ.toRingHom.comp (algebraMap A₀ _) =
      Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map)
    (g h : S →+* U)
    (he : ∀ x : A, g (Ideal.Quotient.mk IB (algebraMap A B x)) =
      h (Ideal.Quotient.mk IB (algebraMap A B x))) : g = h := by
  have he' : g.comp σ.toRingHom = h.comp σ.toRingHom := by
    apply toricExt p.val
    simp only [RingHom.comp_assoc, hσ]
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext he
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := σ.surjective x
  exact RingHom.congr_fun he' y

/-- Paper: Theorem II.3.7.1.2, p. 203. For any specified model M of the completed
Adams diagonal over B, the quotient of M by IB is isomorphic to the completed toric
envelope over S. This sends every coefficient of B through S and preserves the
unraised coordinates. The result includes p-regularity for the toric target. -/
theorem toricFibre_diagonal (hs : Algebra.Smooth A₀ R)
    (hw : Algebra.adjoin A₀ (W : Set R) = ⊤)
    (hL : ∀ (l : Nat.Primes) (i : V), L.lambda.adams l.val (MvPolynomial.X i) =
      MvPolynomial.X i ^ l.val)
    (δ : DividedPowers (pI S)) (ρ : S →+* R ⧸ pI R)
    (hρ : ∀ x : A, ρ (Ideal.Quotient.mk IB (algebraMap A B x)) =
        Ideal.Quotient.mk _ (algebraMap A₀ R (Ideal.Quotient.mk G.I x)))
    {M : Type u} [CommRing M] [Algebra B M] (m : Ep ≃+* M)
    (hm : ∀ x : A, m (algebraMap E Ep (algebraMap P E (MvPolynomial.C x))) =
      algebraMap B M (algebraMap A B x)) :
    let q := MvPolynomial.eval₂Hom ρ (fun i : V => Ideal.Quotient.mk _ i.2.val)
    let T := ambientEnvelope (DividedPowerRing.of S (pI S) δ) (MvPolynomial.C (σ := V))
      ((RingHom.ker q).map (MvPolynomial.rename (id : V → V)).toRingHom)
    let U := T.object.carrier
    let K := (IB).map (algebraMap B M)
    IsLeftRegular (p.val : hat U) ∧ ∃ e : (M ⧸ K) ≃+* hat U,
      (∀ b : B, e (Ideal.Quotient.mk K (algebraMap B M b)) =
        algebraMap U (hat U) (T.structureMap (Ideal.Quotient.mk IB b))) ∧
      ∀ i : V, e (Ideal.Quotient.mk K
        (m (algebraMap E Ep (algebraMap P E (MvPolynomial.X i))))) =
        algebraMap U (hat U) (T.algebraMap.toRingHom (MvPolynomial.X i)) := by
  intro q T U K
  let : Fact p.val.Prime := ⟨p.property⟩
  let b := algebraMap P E
  let J := G.I.map (b.comp MvPolynomial.C)
  let c := Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map
  obtain ⟨σ, hσ⟩ := toricBase_completion N p
  obtain ⟨ι, v, r, I, hI, D, t, hIr, hr, hrC, hrX, hreg, htC, htX⟩ :=
    toric_chart_reduction N p W a hs hw L hL
  subst I
  have hqC (x : A₀) : q (MvPolynomial.C (c x)) =
      Ideal.Quotient.mk _ (r (MvPolynomial.C x)) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hrC]
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans (hρ y)
  have hqX (i : ι) : q (MvPolynomial.X (v.symm i)) =
      Ideal.Quotient.mk _ (r (MvPolynomial.X i)) := by
    obtain ⟨j, rfl⟩ := v.surjective i
    rw [v.symm_apply_apply, hrX]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  obtain ⟨hu, w, hwC, hwX⟩ := toricFibre_equiv δ c σ hσ v.symm r hr q hqC hqX D hreg
  have hH : H = (pI E) ⊔ J := by
    rw [Ideal.map_map, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    rfl
  have hK : K = J.map (m.toRingHom.comp (algebraMap E Ep)) := by
    have he : (m.toRingHom.comp (algebraMap E Ep)).comp (b.comp MvPolynomial.C) =
        (algebraMap B M).comp (algebraMap A B) := RingHom.ext hm
    rw [Ideal.map_map, he, ← Ideal.map_map]
  obtain ⟨u, hθ⟩ := toric_quotient_transport p.val H J hH
    (G.locallyPrincipal.fg.map _) t hreg m K hK
  let e := u.trans w
  refine ⟨hu, e, ?_, fun i => ?_⟩
  · let g := e.toRingHom.comp (Ideal.quotientMap K (algebraMap B M) Ideal.le_comap_map)
    let h := (algebraMap U (hat U)).comp T.structureMap.toRingHom
    have := toricComplete p.val U
    suffices g = h from fun z => RingHom.congr_fun this (Ideal.Quotient.mk IB z)
    apply toricBase_ext p σ hσ
    intro x
    change w (u (Ideal.Quotient.mk K (algebraMap B M (algebraMap A B x)))) = _
    rw [← hm, hθ, htC]
    exact hwC (Ideal.Quotient.mk G.I x)
  · rw [RingEquiv.trans_apply, hθ, htX, hwX, v.symm_apply_apply]

end

end Masullo.ADIV.PrimeComparison
