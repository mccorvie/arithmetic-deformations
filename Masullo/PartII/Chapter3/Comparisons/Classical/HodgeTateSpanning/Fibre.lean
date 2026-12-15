module

public import Masullo.PartII.Chapter3.PrimewiseComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Reduction
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Descent
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Closed
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Roots

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1. Apply PD integration to the closed fibre
of the marked Adams diagonal. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory
open scoped Simplicial

universe u

open Crystalline HodgeTateZero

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
local notation:max "c" n:arg => algebraMap B (U n)
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "P" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (P n))
local notation "v" => fun i : V.generators => qr (Subtype.val i)

local notation:max "xp" n:arg i:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n)) (MvPolynomial.X i)
local notation:max "cp" n:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (E n))
local notation:max "bar" n:arg => (P n) ⧸ pI (P n)
local notation "base" => DividedPowerRing.of S (pI S) W.powers
local notation "ρ" => Ideal.quotientMap IB (algebraMap A B) Ideal.le_comap_map

local notation:max "δ" i:arg a:arg =>
  SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (i : Fin 3)) (a : Fin 2)
local notation:max "Z" h:arg => Y ⧸ Ideal.span {ι h}
local notation:max "l" h:arg => Ideal.Quotient.mk (Ideal.span {ι h})
local notation "roots" h:arg => fun i : V.generators => l h (r (Subtype.val i))

section Coefficients

private theorem closed_scalars (h : A) (hI : G.I = Ideal.span {h})
    (k : Q 0 →+* bar 0) (hk : RingHom.ker k = Ideal.span {(m 0) (ι h)})
    (hb : ∀ b, k (red 0 (c 0 b)) = q 0 (cp 0 (Ideal.Quotient.mk IB b))) :
    ∃ (z : S →+* Z h) (a : Z h →+* bar 0),
      (∀ s, a (z s) = q 0 (cp 0 s)) ∧ ∀ t, a (l h t) = k ((m 0) t) := by
  let t := (l h).comp ((algebraMap C Y).comp (π))
  have ht : IB ≤ RingHom.ker t := by
    rw [hI,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (ι h))
  let z := Ideal.Quotient.lift IB t ht
  have ha : Ideal.span {ι h} ≤ RingHom.ker (k.comp (m 0)) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,RingHom.comp_apply,
      ← RingHom.mem_ker,hk]
    exact Ideal.mem_span_singleton_self _
  let a := Ideal.Quotient.lift _ _ ha
  refine ⟨z,a,fun s => ?_,fun _ => rfl⟩
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective s
  have he : (m 0) (algebraMap C Y (π b)) = red 0 (c 0 b) := (D.point ⦋0⦌).over _
  exact (congrArg k he).trans (hb b)

include N in
private theorem coefficient_kernel (h : A) (hI : G.I = Ideal.span {h})
    (a : Z h →+* bar 0)
    (ha : ∀ t : A, a (l h (ι t)) = q 0 (cp 0 (Ideal.Quotient.mk IB (algebraMap A B t))))
    (hx : ∀ i : V.generators, a (l h (r i.val)) = q 0 (xp 0 (0,i)) ^ p.val)
    (ε : P 0 →+* T) (he : ∀ i, ε (xp 0 (0,i)) = qr i.val)
    (hc : ε.comp (cp 0) = W.residue) :
    ∀ u t, a u = q 0 t → ε t = 0 → u = 0 := by
  obtain ⟨hz,b,hb,hy,hext⟩ := closed_coefficients N R p h hI
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let s := Ideal.Quotient.lift (pI (P 0)) ε (show pI (P 0) ≤ RingHom.ker ε by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,ht])
  let e := s.comp a
  have eb (t : A₀) : e (b t) = qr (algebraMap A₀ R t) := by
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [hb,RingHom.comp_apply,ha]
    exact (RingHom.congr_fun hc _).trans (W.residue_coeff w)
  have ey (t : R) : e (l h (r t)) = qr t ^ p.val := by
    have ht' : t ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
    induction ht' using Algebra.adjoin_induction with
    | mem w hw =>
      let i : V.generators := ⟨w,hw⟩
      change s (a (l h (r i.val))) = _
      rw [hx,map_pow]
      exact congrArg (· ^ p.val) (he i)
    | algebraMap t => rw [hy,map_pow,eb]
    | mul x y _ _ h₁ h₂ => rw [map_mul,map_mul,map_mul,h₁,h₂,map_mul,mul_pow]
    | add x y _ _ h₁ h₂ =>
      obtain ⟨u,hv⟩ := exists_add_pow_prime_eq p.property (qr x) (qr y)
      rw [ht,zero_mul,zero_mul,zero_mul,add_zero] at hv
      rw [map_add,map_add,map_add,h₁,h₂,map_add,hv]
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  have hi := (frobenius_image p.val b ((l h).comp (r)) (qr) e hz
    Ideal.Quotient.mk_surjective Ideal.mk_ker hy eb ey hext).1
  intro u t hu ht'
  apply hi
  rw [map_zero,RingHom.comp_apply,hu]
  exact ht'

end Coefficients


section Integration

private theorem integrate_closed (h : A) (hI : G.I = Ideal.span {h})
    (k₀ : Q 0 →+* bar 0) (k₁ : Q 1 →+* bar 1)
    (hk : RingHom.ker k₀ = Ideal.span {(m 0) (ι h)})
    (hb : ∀ b, k₀ (red 0 (c 0 b)) = q 0 (cp 0 (Ideal.Quotient.mk IB b)))
    (hx : ∀ i : V.generators, k₀ ((m 0) (r i.val)) = q 0 (xp 0 (0,i)) ^ p.val)
    (d : Fin 2 → P 0 →+* P 1)
    (hd : ∀ i, (E 0).object.dividedPowers.IsDPMorphism (E 1).object.dividedPowers (d i))
    (dc : ∀ i, (d i).comp (cp 0) = cp 1)
    (dx : ∀ i t, d i (xp 0 (0,t)) = xp 1 (i,t))
    (f : Fin 2 → bar 0 →+* bar 1) (hf : ∀ i t, f i (q 0 t) = q 1 (d i t))
    (hm : ∀ i y, f i (k₀ ((m 0) y)) = k₁ ((m 1) y))
    (w : P 1)
    (L : (M : DividedPowerRing.{u}) → (P 0 →+* M) → (P 0 →+* M) → M)
    (hL : OnEnvelope p.val (E 0).object (cp 0) L)
    (hw : ∀ (M : DividedPowerRing.{u}) (t : P 1 →+* M),
      (E 1).object.dividedPowers.IsDPMorphism M.dividedPowers t →
      L M (t.comp (d 0)) (t.comp (d 1)) = t w) :
    ∃ (t : P 0) (a : V.generators → Y), q 1 w = q 1 (d 1 t - d 0 t) +
      ∑ i, k₁ ((m 1) (a i)) *
        q 1 (increment p.val (E 1).object (xp 1 (0,i)) (xp 1 (1,i))) := by
  classical
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  obtain ⟨z,a,az,at'⟩ := closed_scalars D W h hI k₀ hk hb
  have ha (t : A) : a (l h (ι t)) = q 0 (cp 0 (Ideal.Quotient.mk IB (algebraMap A B t))) := by
    have he : (m 0) (ι t) = red 0 (c 0 (algebraMap A B t)) := (D.point ⦋0⦌).over _
    rw [at',he,hb]
  have ax (i : V.generators) : a (l h (r i.val)) = q 0 (xp 0 (0,i)) ^ p.val :=
    (at' _).trans (hx i)
  obtain ⟨ε,_,hε,ep,ec⟩ := pd_augmentation («S» := base) W.residue (v) (E 0)
    (toric_ideal V W 0) (toric_surjective V W)
  have ex (i) : ε (xp 0 (0,i)) = qr i.val :=
    (RingHom.congr_fun ep _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have ea (t : A₀) : ε (cp 0 (ρ t)) = qr (algebraMap A₀ R t) := by
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact (RingHom.congr_fun ec _).trans (W.residue_coeff t)
  have hs : Function.Surjective (MvPolynomial.eval₂Hom (ε.comp (cp 0))
      (fun i : Fin 1 × V.generators => ε (xp 0 (0,i.2)))) := by
    rw [ec,show (fun i : Fin 1 × V.generators => ε (xp 0 (0,i.2))) =
      (fun i => qr i.2.val) from funext fun i => ex i.2]
    exact toric_surjective V W
  have he (u : Z h) : f 0 (a u) = f 1 (a u) := by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [at',hm,hm]
  have hz := (closed_coefficients N R p h hI).1
  let A' := MvPolynomial V.generators (Z h) ⧸ rootIdeal p.val (roots h)
  have hA : (p.val : A') = 0 := (map_natCast (algebraMap (Z h) A') _).symm.trans
    (by rw [hz,map_zero])
  have hn := near_vertices («S» := base) W.residue (v) (E 0) (E 1) d (toric_ideal V W 1) hd dc dx
  have hp (n : ℕ) : (E n).object.dividedPowers.IsSubDPIdeal (pI (P n)) :=
    pd_prime p.val rfl (cp n) (E n).structureMap.isDPMorphism
  obtain ⟨t,u,hu⟩ := smooth_envelope_span p.val (roots h) (E 0).object (E 1).object
    (cp 0) L (qr) Ideal.Quotient.mk_surjective Ideal.mk_ker (ρ)
    (coefficient_ext p hA) hz hL (hp 0) (hp 1) ε hε ea z a az
    (coefficient_kernel (N := N) W h hI a ha ax ε ex ec)
    (fun i => xp 0 (0,i)) (fun i => (ax i).symm) hs d hd hn f hf he w hw
  choose g hg using fun i => Ideal.Quotient.mk_surjective (u i)
  refine ⟨t,g,hu.trans ?_⟩
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hg,at',hm,dx,dx]

end Integration

section Transport

private theorem pd_cocycle (w : U 1) (hw : red 2 (diagonalDifferential D.algebras 1 w) = 0)
    (k : Q 2 →+* bar 2) (z : P 1)
    (e : Fin 3 → P 1 →+* P 2)
    (he : ∀ i, k (red 2 ((face i) w)) = q 2 (e i z)) :
    (p.val : P 2) ∣ e 0 z - e 1 z + e 2 z := by
  have hh : k (red 2 (diagonalDifferential D.algebras 1 w)) = 0 := by rw [hw,map_zero]
  rw [diagonalDifferential_apply, Fin.sum_univ_three] at hh
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl, pow_zero, pow_one,
    neg_one_sq, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, map_add, map_sub, he] at hh
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,map_add,map_sub]
  exact hh

private theorem lift_integral (h : A) (hI : G.I = Ideal.span {h})
    (k : (n : ℕ) → Q n →+* bar n) (hs : Function.Surjective (k 0))
    (hk : RingHom.ker (k 0) = Ideal.span {(m 0) (ι h)})
    (hb : ∀ b, k 0 (red 0 (c 0 b)) = q 0 (cp 0 (Ideal.Quotient.mk IB b)))
    (hx : ∀ i : V.generators, k 0 ((m 0) (r i.val)) = q 0 (xp 0 (0,i)) ^ p.val)
    (hf : ∀ (n : ℕ) (i : Fin (n+2)) (d : P n →+* P (n+1)),
      d.comp (cp n) = cp (n+1) →
      (∀ a t, d (xp n (a,t)) = xp (n+1) ((SimplexCategory.δ i).toOrderHom a,t)) →
      ∀ (w : U n) (z : P n), k n (red n w) = q n z →
        k (n+1) (red (n+1) ((face i) w)) = q (n+1) (d z))
    (w : U 1) (hw : red 2 (diagonalDifferential D.algebras 1 w) = 0) :
    ∃ (t : U 0) (a : V.generators → Y), k 1 (red 1 w) =
      k 1 (red 1 (diagonalDifferential D.algebras 0 t)) +
      ∑ i, k 1 ((m 1) (a i)) *
        q 1 (increment p.val (E 1).object (xp 1 (0,i)) (xp 1 (1,i))) := by
  classical
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (k 1 (red 1 w))
  choose d hd dc dx using pd_face («S» := base) W.residue (v) (E 0) (E 1)
    (toric_ideal V W 0) (toric_ideal V W 1)
  choose e he ec ex using fun i : Fin 3 => rename_pd («S» := base) W.residue (v) (E 1) (E 2)
    (toric_ideal V W 1) (toric_ideal V W 2) (fun a => δ i a)
  have hz' := pd_cocycle D W w hw (k 2) z e (fun i => hf 1 i (e i) (ec i) (ex i) w z hz.symm)
  obtain ⟨L,hL,hl⟩ := envelope_path («S» := base) W.residue (v) (E 0) (E 1) d (E 2) p.val
    (toric_ideal V W 0) (toric_ideal V W 1) (toric_ideal V W 2)
    hd dc dx e he ec ex z hz'
  have dp (i) : pI (P 0) ≤ (pI (P 1)).comap (d i) := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change d i (p.val : P 0) ∈ pI (P 1)
    rw [map_natCast]
    exact Ideal.mem_span_singleton_self _
  let f (i) := Ideal.quotientMap (pI (P 1)) (d i) (dp i)
  have fq (i x) : f i (q 0 x) = q 1 (d i x) := rfl
  have fc (i j' : Fin 2) (hij : (SimplexCategory.δ j').toOrderHom 0 = i) (t : U 0) :
      f i (k 0 (red 0 t)) = k 1 (red 1 ((face j') t)) := by
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (k 0 (red 0 t))
    rw [← ha,fq]
    exact (hf 0 j' (d i) (dc i) (fun o b => by
      obtain rfl : o = 0 := Fin.eq_zero _
      rw [hij,dx]) t a ha.symm).symm
  have hm (i : Fin 2) (y : Y) : f i (k 0 ((m 0) y)) = k 1 ((m 1) y) := by
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((m 0) y)
    rw [← ht]
    fin_cases i
    · exact (fc 0 1 rfl t).trans (congrArg (k 1)
        ((D.compatible (SimplexCategory.δ (1 : Fin 2))).2 y t ht.symm).symm)
    exact (fc 1 0 rfl t).trans (congrArg (k 1)
      ((D.compatible (SimplexCategory.δ (0 : Fin 2))).2 y t ht.symm).symm)
  obtain ⟨u,a,hu⟩ := integrate_closed D W h hI (k 0) (k 1) hk hb hx d hd dc dx f fq hm z L hL hl
  obtain ⟨t,ht⟩ := hs (q 0 u)
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨t,a,hz.symm.trans (hu.trans ?_)⟩
  congr 1
  rw [diagonalDifferential_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, map_sub]
  rw [← fc 1 0 rfl,← fc 0 1 rfl,ht,fq,fq]

end Transport

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Every liftable closed-fibre cocycle
differs by a boundary from a linear combination of the divided coboundaries
of the chosen generators. The coefficients lift to the Adams pullback. -/
theorem closed_spanning (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h})
    (w : U 1) (hw : red 2 (diagonalDifferential D.algebras 1 w) = 0) :
    ∃ (t : U 0) (a : V.generators → Y) (b : V.generators → U 1),
      (∀ i, diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) = c 1 dₚ * b i) ∧
      (m 1) (ι h) ∣ red 1 w - (red 1 (diagonalDifferential D.algebras 0 t) +
        ∑ i, (m 1) (a i) * red 1 (b i)) := by
  classical
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  obtain ⟨k,hs,hk,hb,hx,hd,hf⟩ := reduced_diagram D W hD h hI
  obtain ⟨t,a,ha⟩ := lift_integral D W h hI k (hs 0) (hk 0) hb hx hf w hw
  obtain ⟨_,hβ⟩ := markedBockstein_exists D
  choose b db _ using fun i : V.generators => (hβ _ _ (D.residue ⦋0⦌ (0,i))).exists
  refine ⟨t,a,b,db,?_⟩
  rw [← Ideal.mem_span_singleton,← hk,RingHom.mem_ker,map_sub,sub_eq_zero,map_add,map_sum,ha]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul]
  refine congrArg (_ * ·) (hd i (b i) _ (db i) ?_).symm
  apply increment_mul
  rw [← map_sub]
  apply (W.envelope (X := V) 1
    (id : Fin 2 × V.generators → Fin 2 × V.generators)).algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  rw [toric_ideal V W 1,RingHom.mem_ker,map_sub,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X',sub_self]

end Masullo.ADIV.PrimeComparison.HodgeTateForms
