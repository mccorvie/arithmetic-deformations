module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Map
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Closed
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Roots
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Identify the closed fibre of
the pullback inside R/p and evaluate the divided coboundaries of the
actual Adams lifts on infinitesimal pairs in the crystalline fibre. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

open Crystalline HodgeTateZero TrivSqZeroExt

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "dₚ" => algebraMap A B (N.d p)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "j" => RingHom.comp (π) (algebraMap A B)
local notation "ι" => RingHom.comp (algebraMap C Y) (j)
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "T" => R ⧸ pI R
local notation "qr" => Ideal.Quotient.mk (pI R)
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation:max "face" i:arg => CommAlgCat.Hom.hom (D.algebras.map (SimplexCategory.δ i))

variable (W : CrystallineFibre G R p)
local notation "I" n:arg => Ideal.map (algebraMap B (U n)) IB
local notation:max "pr" n:arg => Ideal.Quotient.mk (I n)
local notation:max "c" n:arg => algebraMap B (U n)
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "P" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (P n))
local notation:max "hat" Z:arg => AdicCompletion (pI Z) Z
local notation:max "ev" Z:arg => AlgHom.toRingHom (AdicCompletion.evalOneₐ (pI Z))
local notation:max "inc" Z:arg => algebraMap Z (hat Z)
local notation:max "varD" proof:arg n:arg =>
  fun i => MarkedDiagram.polynomialMap D proof ⦋n⦌ (MvPolynomial.X i)
local notation "v" => fun i : V.generators => qr (Subtype.val i)

section Coefficients

include V N in
private theorem residue_injective (h : A) (hI : G.I = Ideal.span {h})
    (e : Y →+* T) (he : ∀ a, e (ι a) = qr (algebraMap A₀ R (Ideal.Quotient.mk G.I a)))
    (hx : ∀ x ∈ V.generators, e (r x) = qr x ^ p.val) :
    RingHom.ker e = Ideal.span {ι h} ∧ (∀ x, e (r x) = qr x ^ p.val) ∧
    ∀ {Z : Type u} [CommRing Z] (b : T →+* Z) (f : T →+* DualNumber Z),
      (∀ a, f (qr (algebraMap A₀ R a)) = inlHom Z Z (b (qr (algebraMap A₀ R a)))) →
      (∀ x, (f x).fst ^ p.val = b (x ^ p.val)) →
      ∀ y, f (e y) = inlHom Z Z (b (e y)) := by
  obtain ⟨hz,b,hb,hy,hext⟩ := closed_coefficients N R p h hI
  let L := Ideal.span {ι h}
  let l := Ideal.Quotient.mk L
  have hk : L ≤ RingHom.ker e := by
    have hm : Ideal.Quotient.mk G.I h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI.symm ▸ Ideal.mem_span_singleton_self _)
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, he, hm, map_zero, map_zero]
  let u := Ideal.Quotient.lift L e hk
  have ub (a : A₀) : u (b a) = qr (algebraMap A₀ R a) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hb]
    exact he a
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have ux (x : R) : e (r x) = qr x ^ p.val := by
    have hm : x ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
    induction hm using Algebra.adjoin_induction with
    | mem x h => exact hx x h
    | algebraMap a =>
      exact (congrArg u (hy a)).trans ((map_pow u _ _).trans (congrArg (· ^ p.val) (ub a)))
    | mul x y _ _ x' y' => rw [map_mul, map_mul, x', y', map_mul, mul_pow]
    | add x y _ _ x' y' =>
      obtain ⟨a,ha⟩ := exists_add_pow_prime_eq p.property (qr x) (qr y)
      rw [ht, zero_mul, zero_mul, zero_mul, add_zero] at ha
      rw [map_add, map_add, x', y', map_add, ha]
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  have hi := (frobenius_image p.val b (l.comp r) (qr) u hz Ideal.Quotient.mk_surjective
    Ideal.mk_ker hy ub ux hext).1
  refine ⟨le_antisymm (fun y hy' => Ideal.Quotient.eq_zero_iff_mem.mp
    (hi ((RingHom.mem_ker.mp hy').trans (map_zero u).symm))) hk, ux, ?_⟩
  intro Z _ b' f hf hf' y
  have H : f.comp u = ((inlHom Z Z).comp b').comp u := by
    apply hext
    · intro a
      change f (u (b a)) = inlHom Z Z (b' (u (b a)))
      rw [ub]
      exact hf a
    intro a
    change f (e (r a)) = inlHom Z Z (b' (e (r a)))
    rw [ux, map_pow]
    apply TrivSqZeroExt.ext
    · rw [fst_pow, hf', inlHom_apply, fst_inl]
    · have hZ : (p.val : Z) = 0 := (map_natCast b' _).symm.trans (by rw [ht, map_zero])
      rw [snd_pow, nsmul_eq_mul, hZ, zero_mul, inlHom_apply, snd_inl]
  exact RingHom.congr_fun H (l y)

end Coefficients

section Symbols

/-- In degree zero the chosen Adams lift is the p-th power of the
unraised generator. Its two faces are the two corresponding p-th powers. -/
private theorem lift_difference (hD : D.IsAdamsDiagonal) (i : V.generators) :
    diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) =
      (varD hD 1 (1,i)) ^ p.val - (varD hD 1 (0,i)) ^ p.val := by
  have hl : D.lift ⦋0⦌ (0,i) = varD hD 0 (0,i) ^ p.val :=
    (hD.choose_spec.2.2.2.1 ⦋0⦌ (0,i)).trans (map_pow (D.polynomialMap hD ⦋0⦌) _ _)
  have hc (l : Fin 2) : (face l) (varD hD 0 (0,i)) =
      varD hD 1 ((SimplexCategory.δ l).toOrderHom 0, i) :=
    hD.choose_spec.2.2.2.2 (SimplexCategory.δ l) (0,i)
  rw [hl, diagonalDifferential_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, map_pow, hc]
  rfl

/-- A solution of the divided coboundary equation specializes to the
corresponding divided difference of p-th powers in the PD envelope.
Here regularity is used in the p-completion before reducing modulo p. -/
private theorem specialize (hD : D.IsAdamsDiagonal)
    (e : ((U 1) ⧸ I 1) ≃+* hat (P 1))
    (hr : IsLeftRegular (p.val : hat (P 1)))
    (eb : ∀ b, e (pr 1 (c 1 b)) = inc (P 1) ((E 1).structureMap.toRingHom (Ideal.Quotient.mk IB b)))
    (ex : ∀ t, e (pr 1 (varD hD 1 t)) = inc (P 1) ((E 1).algebraMap.toRingHom (MvPolynomial.X t)))
    (i : V.generators) (w : U 1) (z : P 1)
    (hw : diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) = c 1 dₚ * w)
    (hz : ((E 1).algebraMap.toRingHom (MvPolynomial.X (1,i))) ^ p.val -
      ((E 1).algebraMap.toRingHom (MvPolynomial.X (0,i))) ^ p.val = p.val * z) :
    ev (P 1) (e (pr 1 w)) = q 1 z := by
  have hd : Ideal.Quotient.mk IB dₚ = (p.val : S) := by
    have hm : N.d p - (p.val : A) ∈ G.I := Ideal.Quotient.eq.mp
      ((N.residue p).trans (map_natCast _ _).symm)
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_natCast (algebraMap A B),
      Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem _ hm
  suffices e (pr 1 w) = inc (P 1) z by rw [this]; rfl
  apply hr
  have he := congrArg (fun u => e (pr 1 u)) hw
  dsimp only at he
  rw [lift_difference D hD, map_sub, map_mul, map_pow, map_pow, map_sub, map_mul,
    map_pow, map_pow, eb, hd, map_natCast, map_natCast, ex, ex,
    ← map_pow (inc (P 1)), ← map_pow (inc (P 1)),
    ← map_sub (inc (P 1)), hz, map_mul, map_natCast] at he
  exact he.symm

end Symbols

section Tests

private theorem second_residue {Z : Type u} [CommRing Z] (b : T →+* Z)
    (f : T →+* DualNumber Z)
    (hf : ∀ a, f (qr (algebraMap A₀ R a)) = inlHom Z Z (b (qr (algebraMap A₀ R a)))) :
    ∀ a, f (W.residue a) = inlHom Z Z (f (W.residue a)).fst := by
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hz : (p.val : DualNumber Z) = 0 :=
    (map_natCast f _).symm.trans (by rw [ht, map_zero])
  let l := f.comp W.residue
  let l' := (inlHom Z Z).comp ((fstHom Z Z Z).toRingHom.comp l)
  have hl : l = l' := by
    apply coefficient_ext p hz
    apply RingHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    change f (W.residue (Ideal.Quotient.mk IB (algebraMap A B a))) =
      inlHom Z Z (f (W.residue (Ideal.Quotient.mk IB (algebraMap A B a)))).fst
    rw [W.residue_coeff, hf, inlHom_apply, fst_inl]
    rfl
  exact RingHom.congr_fun hl

include W in
/-- The closed-fibre augmentation of the marked Adams ring, together with
the dual-number evaluations of its double envelope. The alternating
difference goes to the infinitesimal part of a single evaluation. -/
theorem residue_pair (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ e : Y →+* T, RingHom.ker e = Ideal.span {ι h} ∧
      (∀ x, e (r x) = qr x ^ p.val) ∧
      ∀ {Z : Type u} [CommRing Z] (b : T →+* Z) (f : T →+* DualNumber Z),
      (∀ a, f (qr (algebraMap A₀ R a)) = inlHom Z Z (b (qr (algebraMap A₀ R a)))) →
      (∀ x, (f x).fst ^ p.val = b (x ^ p.val)) →
      ∃ g : Q 1 →+* DualNumber Z,
        (∀ y, g ((m 1) y) = inlHom Z Z (b (e y))) ∧
        (∀ w, ∃ t, (g (red 1 (diagonalDifferential D.algebras 0 w))).snd = (f t).snd) ∧
        ∀ (i : V.generators) (w : U 1),
          diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) = c 1 dₚ * w →
          (g (red 1 w)).snd = (f (qr i.val)).fst ^ (p.val-1) * (f (qr i.val)).snd := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e₀, ⟨eb, ex⟩, _⟩ := (crystalline_toric_equiv W D hD ⦋0⦌).2
  obtain ⟨k, hk, _⟩ := closed_map W D ⦋0⦌ h hI e₀
  obtain ⟨ε, _, hker, hpoly, hbase⟩ :=
    pd_augmentation («S» := DividedPowerRing.of S (pI S) W.powers)
      W.residue (v) (E 0) (toric_ideal V W 0) (toric_surjective V W)
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let s := Ideal.Quotient.lift (pI (P 0)) ε (by
    change pI (P 0) ≤ RingHom.ker ε
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ht])
  let e := s.comp (k.comp (m 0))
  have he (a : A) : e (ι a) = qr (algebraMap A₀ R (Ideal.Quotient.mk G.I a)) := by
    have hm : (m 0) (ι a) = red 0 (c 0 (algebraMap A B a)) := (D.point ⦋0⦌).over _
    change s (k ((m 0) (ι a))) = _
    rw [hm, hk, eb]
    exact (RingHom.congr_fun hbase _).trans (W.residue_coeff a)
  have hx (x : R) (hx' : x ∈ V.generators) : e (r x) = qr x ^ p.val := by
    let i : Fin 1 × V.generators := (0, ⟨x,hx'⟩)
    have hl : D.lift ⦋0⦌ i = varD hD 0 i ^ p.val :=
      (hD.choose_spec.2.2.2.1 ⦋0⦌ i).trans (map_pow (D.polynomialMap hD ⦋0⦌) _ _)
    change s (k ((m 0) (r i.2.val))) = _
    rw [← D.residue ⦋0⦌ i, hl, hk, map_pow, map_pow, ex, map_pow, map_pow]
    exact congrArg (· ^ p.val) ((RingHom.congr_fun hpoly (MvPolynomial.X i)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _))
  obtain ⟨hi, hp, hu⟩ := residue_injective (N := N) (V := V) h hI e he hx
  refine ⟨e, hi, hp, ?_⟩
  intro Z _ b f hf hf'
  obtain ⟨hr, e₁, ⟨eb',ex'⟩, _⟩ := crystalline_toric_equiv W D hD ⦋1⦌
  obtain ⟨k', hk', _⟩ := closed_map W D ⦋1⦌ h hI e₁
  choose d hdp hc hv using pd_face («S» := DividedPowerRing.of S (pI S) W.powers)
    W.residue (v) (E 0) (E 1) (toric_ideal V W 0) (toric_ideal V W 1)
  obtain ⟨g, g₀, g₁, gz⟩ := evaluate_pair («S» := DividedPowerRing.of S (pI S) W.powers)
    W.residue (v) p.val (E 0) (E 1) (toric_ideal V W 1) d hdp hc hv ε hker hpoly hbase f
    (second_residue W b f hf)
  have hz : (p.val : DualNumber Z) = 0 :=
    (map_natCast f _).symm.trans (by rw [ht, map_zero])
  let l := Ideal.Quotient.lift (pI (P 1)) g (by
    change pI (P 1) ≤ RingHom.ker g
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hz])
  let G' := l.comp k'
  have faces (w : U 0) : G' (red 1 ((face 0) w)) = f (s (k (red 0 w))) ∧
      G' (red 1 ((face 1) w)) = inlHom Z Z (f (s (k (red 0 w)))).fst := by
    obtain ⟨z, hw⟩ := Ideal.Quotient.mk_surjective (k (red 0 w))
    have eq (i : Fin 2) (j' : Fin 2) (hij : (SimplexCategory.δ i).toOrderHom 0 = j') :
        G' (red 1 ((face i) w)) = g (d j' z) := by
      rw [RingHom.comp_apply, hk', closed_face W D hD i (d j') (hc j') (by rw [hij]; exact hv j')
        e₀ e₁ eb ex eb' ex' w z ((hk w).symm.trans hw.symm)]
      rfl
    rw [eq 0 1 rfl, eq 1 0 rfl, g₀, g₁, ← hw]
    exact ⟨rfl, rfl⟩
  refine ⟨G', ?_, ?_, ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((m 0) y)
    rw [(D.compatible (SimplexCategory.δ (0 : Fin 2))).2 y w hw.symm, (faces w).1, hw]
    exact hu b f hf hf' y
  · intro w
    refine ⟨s (k (red 0 w)), ?_⟩
    rw [diagonalDifferential_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      ← sub_eq_add_neg, map_sub, (faces w).1, (faces w).2, snd_sub, inlHom_apply, snd_inl,
      sub_zero]
  · intro i w hw
    obtain ⟨z,hz,hz'⟩ := gz i
    rw [hv,hv] at hz
    rw [RingHom.comp_apply, hk', specialize D W hD e₁ hr eb' ex' i w z hw hz]
    exact hz'

end Tests

end Masullo.ADIV.PrimeComparison.HodgeTateForms
