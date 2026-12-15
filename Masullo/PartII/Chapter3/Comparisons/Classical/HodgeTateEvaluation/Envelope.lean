module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Edges
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Evaluate the polynomial PD envelopes of the closed crystalline diagram
on tuples, modulo p. The presentation ideal need only vanish on the
diagonal. Reindexing is the one of `HodgeTateForms.rename_pd`. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateCartier MvPolynomial

universe u

/-- A diagonal point of the polynomial presentation over the scalar ring
`Z`. For the smooth descent calculation use the images of the generators
under the lift from the augmentation target to the root algebra. -/
structure Frame (S : DividedPowerRing.{u}) (V Z R : Type u) [CommRing Z] [CommRing R] where
  base : S →+* Z
  coord : V → R

variable {S : DividedPowerRing.{u}} {V Z R : Type u} [CommRing Z] [CommRing R] [Algebra Z R]
    {n m : ℕ}
local notation:max "x" E:arg i:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap E) (X i)
local notation "c" E:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap E)

namespace Frame

variable (B : Frame S V Z R)

/-- Vanishing of the presentation relations on the constant tuple. -/
@[expose] def Valid (I : Ideal (MvPolynomial (Fin (n+1) × V) S)) : Prop :=
  I ≤ RingHom.ker (eval₂Hom ((algebraMap Z R).comp B.base)
    (fun i : Fin (n+1) × V => B.coord i.2))

/-- Apply a point of the augmentation target to a nerve presentation.
In particular this takes the kernel equality `HodgeTateZero.toric_ideal`
in every degree. -/
theorem valid_of_lift {T : Type u} [CommRing T] (s : S →+* T) (v : V → T)
    (l : T →+* R) (hl : ∀ a, l (s a) = algebraMap Z R (B.base a))
    (hv : ∀ t, l (v t) = B.coord t) {I : Ideal (MvPolynomial (Fin (n+1) × V) S)}
    (h : I = RingHom.ker (eval₂Hom s (fun i : Fin (n+1) × V => v i.2))) :
    B.Valid I := by
  let g := eval₂Hom s (fun i : Fin (n+1) × V => v i.2)
  have he : l.comp g = eval₂Hom ((algebraMap Z R).comp B.base)
      (fun i : Fin (n+1) × V => B.coord i.2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [g, RingHom.comp_apply, eval₂Hom_C, hl]
    · intro i
      simp only [g, RingHom.comp_apply, eval₂Hom_X', hv]
  rw [Valid, ← he, h]
  exact fun a ha => RingHom.mem_ker.mpr
    ((congrArg l (RingHom.mem_ker.mp ha)).trans (map_zero _))

variable {I : Ideal (MvPolynomial (Fin (n+1) × V) S)}

private theorem tuple_exists
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (M : DividedPowerRing.{u}) (f : Points Z R n M) :
    ∃ t : E.object →+* M, E.object.dividedPowers.IsDPMorphism M.dividedPowers t ∧
      t.comp (c E) = (f.pt 0).comp ((algebraMap Z R).comp B.base) ∧
      ∀ i a, t (x E (i,a)) = f.pt i (B.coord a) := by
  let z := (algebraMap Z R).comp B.base
  let g := eval₂Hom z (fun i : Fin (n+1) × V => B.coord i.2)
  let r := (f.pt 0).comp z
  let b := eval₂Hom r (fun i : Fin (n+1) × V => f.pt i.1 (B.coord i.2))
  let q := Ideal.Quotient.mk M.ideal
  have eq : q.comp b = (q.comp (f.pt 0)).comp g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [g, b, r, RingHom.comp_apply, eval₂Hom_C]
    · intro i
      simp only [g, b, RingHom.comp_apply, eval₂Hom_X']
      exact Ideal.Quotient.eq.mpr ((f.near 0 i.1).2 _)
  have hb : I.map b ≤ M.ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change b a ∈ M.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun eq a).trans
      ((congrArg (q.comp (f.pt 0)) (RingHom.mem_ker.mp (h ha))).trans (map_zero _)))
  have hc : b.comp C = r := RingHom.ext (eval₂Hom_C _ _)
  have hr : S.ideal ≤ RingHom.ker r := by
    intro a ha
    have he : g (C a) = 0 := RingHom.mem_ker.mp (h (hI (Ideal.mem_map_of_mem _ ha)))
    rw [show g (C a) = z a from eval₂Hom_C _ _ _] at he
    exact RingHom.mem_ker.mpr ((congrArg (f.pt 0) he).trans (map_zero _))
  obtain ⟨t,ht,hd⟩ := AffineCharts.envelope_exists E M b hb
    (by rw [hc]; exact HodgeTateZero.pd_vanish S M r hr)
  refine ⟨t,hd,by rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ht, hc],fun i a => ?_⟩
  exact (RingHom.congr_fun ht _).trans (eval₂Hom_X' _ _ _)

/-- The unique PD morphism evaluating an envelope on the given tuple. -/
def tuple
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (M : DividedPowerRing.{u}) (f : Points Z R n M) : E.object →+* M :=
  (B.tuple_exists E h M f).choose

theorem tuple_pd
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (M : DividedPowerRing.{u}) (f : Points Z R n M) :
    E.object.dividedPowers.IsDPMorphism M.dividedPowers (B.tuple E h M f) :=
  (B.tuple_exists E h M f).choose_spec.1

theorem tuple_base
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (M : DividedPowerRing.{u}) (f : Points Z R n M) :
    (B.tuple E h M f).comp (c E) = (f.pt 0).comp ((algebraMap Z R).comp B.base) :=
  (B.tuple_exists E h M f).choose_spec.2.1

theorem tuple_coord
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (M : DividedPowerRing.{u}) (f : Points Z R n M)
    (i : Fin (n+1)) (a : V) :
    B.tuple E h M f (x E (i,a)) = f.pt i (B.coord a) :=
  (B.tuple_exists E h M f).choose_spec.2.2 i a

private theorem tuple_unique
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (M : DividedPowerRing.{u}) (f : Points Z R n M)
    (t : E.object →+* M) (hd : E.object.dividedPowers.IsDPMorphism M.dividedPowers t)
    (hc : t.comp (c E) = (f.pt 0).comp ((algebraMap Z R).comp B.base))
    (hx : ∀ i a, t (x E (i,a)) = f.pt i (B.coord a)) :
    t = B.tuple E h M f := by
  have e := hc.trans (B.tuple_base E h M f).symm
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E M (.mk' hd) (.mk' (B.tuple_pd E h M f)) ?_ ?_)
  · exact DividedPowers.DPMorphism.ext (funext (RingHom.congr_fun e))
  apply MvPolynomial.ringHom_ext
  · rw [← E.algebraMap_comp] at e
    exact RingHom.congr_fun e
  rintro ⟨i,a⟩
  exact (hx i a).trans (B.tuple_coord E h M f i a).symm

variable {J : Ideal (MvPolynomial (Fin (m+1) × V) S)}

/-- Conditions on a vertex map as provided by `rename_pd`. -/
@[expose] def Reindex
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (u : Fin (n+1) → Fin (m+1)) (e : E.object →+* H.object) : Prop :=
  E.object.dividedPowers.IsDPMorphism H.object.dividedPowers e ∧
    e.comp (c E) = c H ∧ ∀ i a, e (x E (i,a)) = x H (u i,a)

theorem tuple_reindex
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (h : B.Valid I) (k : B.Valid J) (u : Fin (n+1) → Fin (m+1))
    {e : E.object →+* H.object} (he : Reindex E H u e) (M : DividedPowerRing.{u}) (f : Points Z R m M) :
    (B.tuple H k M f).comp e = B.tuple E h M (f.reindex u) := by
  apply B.tuple_unique E h M _ _ ((B.tuple_pd H k M f).comp _ he.1)
  · rw [RingHom.comp_assoc, he.2.1, tuple_base]
    exact RingHom.ext fun a => (f.near 0 (u 0)).1 _
  intro i a
  rw [RingHom.comp_apply, he.2.2, tuple_coord]
  rfl

private theorem tuple_map
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (M N : DividedPowerRing.{u}) (t : M →+* N)
    (ht : M.dividedPowers.IsDPMorphism N.dividedPowers t) (f : Points Z R n M) :
    t.comp (B.tuple E h M f) = B.tuple E h N (f.map t ht) := by
  apply B.tuple_unique E h N _ _ (ht.comp _ (B.tuple_pd E h M f))
  · rw [RingHom.comp_assoc, tuple_base, ← RingHom.comp_assoc]
    rfl
  intro i a
  rw [RingHom.comp_apply, tuple_coord]
  rfl

section Reduction

local notation:max "pI" p:arg T:arg => Ideal.span {(p : T)}
local notation:max "obj" E:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object E)
local notation:max "bar" p:arg E:arg => (obj E ⧸ pI p (obj E))
local notation:max "q" p:arg E:arg => Ideal.Quotient.mk (pI p (obj E))

/-- Reduction of a vertex map. -/
def modMap
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (p : ℕ) (e : E.object →+* H.object) : bar p E →+* bar p H :=
  Ideal.quotientMap _ e (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)

theorem modMap_mk
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (p : ℕ) (e : E.object →+* H.object) (w : E.object) :
    modMap E H p e (q p E w) = q p H (e w) := by
  exact Ideal.quotientMap_mk

/-- Pull back a reduced PD cochain to the near tuples of the algebra. -/
def pull
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (p : ℕ) (hz : (p : Z) = 0) :
    bar p E →+* ((M : DividedPowerRing.{u}) → Points Z R n M → M) :=
  RingHom.pi fun M => RingHom.pi fun f =>
    Ideal.Quotient.lift _ (B.tuple E h M f) (show pI p (obj E) ≤ RingHom.ker (B.tuple E h M f) by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
      exact (map_natCast ((f.pt 0).comp (algebraMap Z R)) p).symm.trans (by rw [hz, map_zero]))

theorem pull_mk
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (p : ℕ) (hz : (p : Z) = 0)
    (w : E.object) (M : DividedPowerRing.{u}) (f : Points Z R n M) :
    B.pull E h p hz (q p E w) M f = B.tuple E h M f w := by
  unfold pull
  rfl

theorem pull_natural
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (h : B.Valid I) (p : ℕ) (hz : (p : Z) = 0) (w : bar p E) :
    Natural (B.pull E h p hz w) := by
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
  intro M N t ht f
  rw [pull_mk, pull_mk]
  exact RingHom.congr_fun (B.tuple_map E h M N t ht f) w

theorem pull_reindex
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hJ : S.ideal.map C ≤ J} (H : DividedPowerEnvelope S C J hJ)
    (h : B.Valid I) (k : B.Valid J) (p : ℕ) (hz : (p : Z) = 0)
    (u : Fin (n+1) → Fin (m+1))
    {e : E.object →+* H.object} (he : Reindex E H u e) (w : bar p E)
    (M : DividedPowerRing.{u}) (f : Points Z R m M) :
    B.pull H k p hz (modMap E H p e w) M f = B.pull E h p hz w M (f.reindex u) := by
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [modMap_mk, pull_mk, pull_mk]
  exact RingHom.congr_fun (B.tuple_reindex E H h k u he M f) w

/-- Every degree-zero cochain pulled to the initial vertex supplies
the coefficient for the successive product and coboundary formulas. -/
theorem pull_initial
    {I₀ : Ideal (MvPolynomial (Fin 1 × V) S)} {h₀ : S.ideal.map C ≤ I₀}
    (L : DividedPowerEnvelope S C I₀ h₀)
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    (l : B.Valid I₀) (h : B.Valid I) (p : ℕ) (hz : (p : Z) = 0)
    {e : L.object →+* E.object} (he : Reindex L E (fun _ => 0) e) (a : bar p L)
    (M : DividedPowerRing.{u}) (f : Points Z R n M) :
    B.pull E h p hz (modMap L E p e a) M f =
      f.pt 0 (B.pull L l p hz a (botDPRing R) (origin Z R)) := by
  have ht := HodgeTateZero.pd_vanish (botDPRing R) M (f.pt 0) bot_le
  rw [B.pull_reindex L E l h p hz _ he]
  have h₀' : f.reindex (fun _ : Fin 1 => 0) =
      (origin Z R).map (N := M) (f.pt 0) ht := by
    apply Points.ext
    funext i
    rfl
  rw [h₀']
  have hn := B.pull_natural L l p hz a (M := botDPRing R) (N := M) (f.pt 0) ht (origin Z R)
  exact hn.symm

variable {K : Ideal (MvPolynomial (Fin (n+2) × V) S)}

/-- Pullback intertwines the actual signed cofaces modulo p and the
signed omissions on near tuples. -/
theorem pull_coboundary
    {hI : S.ideal.map C ≤ I} (E : DividedPowerEnvelope S C I hI)
    {hK : S.ideal.map C ≤ K} (L : DividedPowerEnvelope S C K hK)
    (h : B.Valid I) (k : B.Valid K) (p : ℕ) (hz : (p : Z) = 0)
    (e : Fin (n+2) → E.object →+* L.object)
    (he : ∀ i, Reindex E L i.succAbove (e i)) (w : bar p E) :
    B.pull L k p hz (∑ i, (-1 : ℤ)^i.val • modMap E L p (e i) w) =
      coboundary (B.pull E h p hz w) := by
  rw [map_sum]
  funext M f
  simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, coboundary]
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·)
    (B.pull_reindex E L h k p hz _ (he i) w M f)

end Reduction

end Frame

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
