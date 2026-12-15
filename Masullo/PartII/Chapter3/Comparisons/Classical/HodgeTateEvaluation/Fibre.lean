module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Detection
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Smooth
public import Masullo.PartII.Chapter3.PrimewiseComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Roots
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Roots

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Test the actual closed crystalline envelopes of `CrystallineFibre`.
We take the scalar ring of the root test to be the residue algebra R/p,
which receives the closed Adams ring by relative Frobenius. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateZero MvPolynomial Set.powersetCard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (N : Normalization G) (V : Chart G R) {p : Nat.Primes}
    (W : CrystallineFibre G R p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap (B ⧸ J) Y)
  (RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B))
local notation "r" => pullbackCoordinate G R p
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "T" => R ⧸ pI R
local notation "qr" => Ideal.Quotient.mk (pI R)
local notation "base" => DividedPowerRing.of S (pI S) W.powers
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "P" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (P n))
local notation:max "bar" n:arg => (P n) ⧸ pI (P n)
local notation:max "xp" n:arg i:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n)) (MvPolynomial.X i)
local notation:max "cp" n:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (E n))
local notation "aug" n:arg => (eval₂Hom (CrystallineFibre.residue W)
  (fun i : Fin (n+1) × V.generators => qr (Subtype.val (Prod.snd i))))
local notation "K" n:arg => (Ideal.map (AlgHom.toRingHom (MvPolynomial.rename
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators))) (RingHom.ker (aug n)) ⊔
  Ideal.map MvPolynomial.C (pI S))
local notation:max "z" a:arg => Ideal.Quotient.mk IB (algebraMap A B a)
local notation:max "res" a:arg => qr (algebraMap A₀ R (Ideal.Quotient.mk G.I a))

section Coefficients

include N in
private theorem scalar_kernel (h : A) (hI : G.I = Ideal.span {h})
    (e : Y →+* T) (hc : ∀ a : A, e (ι a) = res a)
    (hx : ∀ i : V.generators, e (r i.val) = qr i.val ^ p.val) :
    RingHom.ker e = Ideal.span {ι h} := by
  obtain ⟨hz,b,hb,hy,hext⟩ := closed_coefficients N R p h hI
  have hh : Ideal.span {ι h} ≤ RingHom.ker e := by
    have h0 : Ideal.Quotient.mk G.I h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI.symm ▸ Ideal.mem_span_singleton_self _)
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hc, h0, map_zero, map_zero]
  let u := Ideal.Quotient.lift _ e hh
  have hu (a : A₀) : u (b a) = qr (algebraMap A₀ R a) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hb]
    exact hc a
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have he (a : R) : e (r a) = qr a ^ p.val := by
    have ha : a ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hx ⟨a,ha⟩
    | algebraMap a =>
      exact (congrArg u (hy a)).trans
        ((map_pow u _ _).trans (congrArg (· ^ p.val) (hu a)))
    | mul a b _ _ i j => rw [map_mul, map_mul, i, j, map_mul, mul_pow]
    | add a b _ _ i j =>
      obtain ⟨c,hc⟩ := exists_add_pow_prime_eq p.property (qr a) (qr b)
      rw [ht, zero_mul, zero_mul, zero_mul, add_zero] at hc
      rw [map_add, map_add, i, j, map_add, hc]
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  have inj := (frobenius_image p.val b ((Ideal.Quotient.mk (Ideal.span {ι h})).comp (r))
    (qr) u hz Ideal.Quotient.mk_surjective Ideal.mk_ker hy hu he hext).1
  exact le_antisymm (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp (inj
    ((RingHom.mem_ker.mp ha).trans (map_zero u).symm))) hh

include N in
private theorem scalar_ext (h : A) (hI : G.I = Ideal.span {h}) {M : Type u} [CommRing M]
    (f g : Y →+* M) (hc : ∀ a : A, f (ι a) = g (ι a))
    (hx : ∀ i : V.generators, f (r i.val) = g (r i.val)) (hg : g (ι h) = 0) : f = g := by
  obtain ⟨_,b,hb,hy,hext⟩ := closed_coefficients N R p h hI
  let L := Ideal.span {ι h}
  let f' := Ideal.Quotient.lift L f (show L ≤ RingHom.ker f by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hc, hg])
  let g' := Ideal.Quotient.lift L g (show L ≤ RingHom.ker g by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hg])
  have hb' (a : A₀) : f' (b a) = g' (b a) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hb]
    exact hc a
  suffices f' = g' from RingHom.ext (fun a => RingHom.congr_fun this (Ideal.Quotient.mk L a))
  apply hext _ _ hb'
  intro a
  change f (r a) = g (r a)
  have ha : a ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hx ⟨a,ha⟩
  | algebraMap a =>
    change f' (Ideal.Quotient.mk L (r _)) = g' (Ideal.Quotient.mk L (r _))
    rw [hy, map_pow, map_pow, hb']
  | mul a b _ _ i j => rw [map_mul, map_mul, map_mul, i, j]
  | add a b _ _ i j => rw [map_add, map_add, map_add, i, j]

end Coefficients

variable {L : Type u} [Fintype L] [LinearOrder L] (v : L → V.generators)
local notation "y" => fun i : L => qr (Subtype.val (v i)) ^ p.val
local notation "U" => MvPolynomial L T ⧸ rootIdeal p.val (y)
local notation "b" => algebraMap T U
local notation "F" => Frame (base) V.generators T U

/-- A single detecting frame for all degrees of the crystalline diagram.
Only the selected coordinates need to have dual derivations. -/
theorem fibre_frame (D : L → Derivation A₀ R R)
    (hD : ∀ i j, D i (v j).val = if j = i then 1 else 0) :
    ∃ F' : F, F'.base = W.residue ∧
      (∀ i, F'.coord (v i) = Ideal.Quotient.mk (rootIdeal p.val (y)) (X i)) ∧
      (∀ i : V.generators, F'.coord i ^ p.val = b (qr i.val ^ p.val)) ∧
      ∀ n, F'.Valid (K n) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨l,hl,ha,hp⟩ := rootMotion p.val (y) (qr) Ideal.Quotient.mk_surjective
    Ideal.mk_ker ht (fun i => (v i).val) (fun _ => rfl) D hD
  have hu : (p.val : U) = 0 := (map_natCast (b) _).symm.trans (by rw [ht, map_zero])
  have hc : l.comp W.residue = (b).comp W.residue := by
    apply coefficient_ext p hu
    apply RingHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk, W.residue_coeff, ha]
  let F' : F := ⟨W.residue,fun i => l (qr i.val)⟩
  refine ⟨F', rfl, hl, fun _ => hp _, fun n => ?_⟩
  exact F'.valid_of_lift W.residue (fun i : V.generators => qr i.val) l
    (RingHom.congr_fun hc) (fun _ => rfl) (toric_ideal V W n)

include N in
private theorem scalar_action {n : ℕ} (h : A) (hI : G.I = Ideal.span {h})
    (ht : (p.val : T) = 0) (C : F) (hc : C.Valid (K n))
    (hb : C.base = W.residue) (hx : ∀ i : V.generators, C.coord i ^ p.val = b (qr i.val ^ p.val))
    (a : Y →+* bar n) (ac : ∀ u : A, a (ι u) = q n (cp n (z u)))
    (ax : ∀ i : V.generators, a (r i.val) = q n (xp n (0,i)) ^ p.val) :
    ∃ e : Y →+* T, RingHom.ker e = Ideal.span {ι h} ∧
      ∀ t (M : DividedPowerRing.{u}) (f : Points T U n M),
        C.pull (E n) hc p.val ht (a t) M f = f.pt 0 (b (e t)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let g (M : DividedPowerRing.{u}) (f : Points T U n M) : Y →+* M :=
    (Pi.evalRingHom (fun _ : Points T U n M => M.carrier) f).comp
      ((Pi.evalRingHom (fun Y₁ : DividedPowerRing.{u} => Points T U n Y₁ → Y₁.carrier) M).comp
        ((C.pull (E n) hc p.val ht).comp a))
  have gc (M : DividedPowerRing.{u}) (f : Points T U n M) (u : A) :
      g M f (ι u) = f.pt 0 (b (res u)) := by
    change C.pull (E n) hc p.val ht (a (ι u)) M f = _
    rw [ac, C.pull_base p.val (y) (E n) ht hc, hb, W.residue_coeff]
  have gx (M : DividedPowerRing.{u}) (f : Points T U n M) (i : V.generators) :
      g M f (r i.val) = f.pt 0 (b (qr i.val ^ p.val)) := by
    change C.pull (E n) hc p.val ht (a (r i.val)) M f = _
    rw [ax, map_pow, Pi.pow_apply, Pi.pow_apply, Frame.pull_mk, Frame.tuple_coord, ← map_pow, hx]
  obtain ⟨l,hl,_⟩ := substitute p.val (y) (RingHom.id T) (fun i => qr (v i).val) (fun _ => rfl)
  let f₀ : Points T U n (botDPRing T) :=
    ⟨fun _ => l,fun _ _ => ⟨fun _ => rfl,fun _ => sub_self _⟩⟩
  let e : Y →+* T := g _ f₀
  have ec (u : A) : e (ι u) = res u := (gc _ f₀ u).trans (hl _)
  have ex (i : V.generators) : e (r i.val) = qr i.val ^ p.val := (gx _ f₀ i).trans (hl _)
  have hk := scalar_kernel N V h hI e ec ex
  refine ⟨e, hk,fun t M f => ?_⟩
  have he : g M f = (f.pt 0).comp ((b).comp e) := by
    apply scalar_ext N V h hI
    · intro u
      rw [gc, RingHom.comp_apply, RingHom.comp_apply, ec]
    · intro i
      rw [gx, RingHom.comp_apply, RingHom.comp_apply, ex]
    · have h0 : e (ι h) = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self _)
      rw [RingHom.comp_apply, RingHom.comp_apply, h0, map_zero, map_zero]
  exact RingHom.congr_fun he t

include N in
/-- On the actual crystalline fibre, any relation modulo p between
ordered products of the chosen coordinate symbols forces each Adams
coefficient to vanish modulo the parameter. The hypotheses on the
coefficient map specify it on the base and the marked generators. -/
theorem fibre_independent (h : A) (hI : G.I = Ideal.span {h})
    (D : L → Derivation A₀ R R) (hD : ∀ i j, D i (v j).val = if j = i then 1 else 0)
    (n : ℕ) (d : Fin (n+2) → P n →+* P (n+1))
    (hd : ∀ i, Frame.Reindex (E n) (E (n+1)) i.succAbove (d i))
    (a : Y →+* bar (n+1)) (ac : ∀ u : A, a (ι u) = q (n+1) (cp (n+1) (z u)))
    (ax : ∀ i : V.generators, a (r i.val) = q (n+1) (xp (n+1) (0,i)) ^ p.val)
    (t : Set.powersetCard L (n+1) → Y) (w : bar n)
    (hw : ∑ s, a (t s) * q (n+1) (Frame.symbol p.val (E (n+1))
        (v ∘ ofFinEmbEquiv.symm s)) =
      ∑ i, (-1 : ℤ)^i.val • Frame.modMap (E n) (E (n+1)) p.val (d i) w) :
    ∀ s, ι h ∣ t s := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨C,hb,hv,hx,hc⟩ := fibre_frame V W v D hD
  obtain ⟨e,he,ha⟩ := scalar_action N V W v h hI ht C (hc (n+1)) hb hx a ac ax
  have hg := Frame.diagonal_of_ker («S» := base) (E (n+1)) W.residue
    (fun i : V.generators => qr i.val) (toric_ideal V W (n+1))
  have hz := C.symbols_independent p.val (y) (E n) (E (n+1)) ht (hc n) (hc (n+1))
    hg d hd v hv (e ∘ t) (a ∘ t) (fun s => ha (t s)) w hw
  intro s
  rw [← Ideal.mem_span_singleton, ← he, RingHom.mem_ker]
  exact congrFun hz s

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
