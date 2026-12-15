module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Reduction

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Reduction of cochains, including all consecutive edges and their
coefficients, to the characteristic p PD calculation. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

open Crystalline SimplexCategory

section Intervals

private theorem subinterval_step (n : ℕ) (i : Fin (n+2)) :
    ∃ (k : Fin (n+1)) (l : Fin (n+3)),
      subinterval i.val 1 (by omega : i.val+1 ≤ n+2) =
        subinterval k.val 1 (by omega : k.val+1 ≤ n+1) ≫ δ l ∧
      (δ l).toOrderHom k.castSucc = i.castSucc ∧
      (δ l).toOrderHom k.succ = i.succ := by
  cases i using Fin.cases with
  | zero =>
    have last (x : Fin (n+2)) : (δ (Fin.last (n+2))).toOrderHom x = x.castSucc :=
      Fin.succAbove_last_apply x
    refine ⟨0,Fin.last (n+2),?_,?_,?_⟩
    · ext v : 3
      rw [comp_toOrderHom,OrderHom.comp_coe,Function.comp_apply,last]
      rfl
    · rw [last]; rfl
    · rw [last]; rfl
  | succ i =>
    refine ⟨i,0,?_,rfl,rfl⟩
    ext v : 3
    exact Fin.ext rfl

end Intervals

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "j" => RingHom.comp π (algebraMap A B)
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "P" => Ideal.span {(p.val : C)}

local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation:max "prodR" l:arg => List.prod (List.map (fun i : V.generators => i.val) l)
local notation:max "φ" n:arg => algebraicSymbol V p n

variable (Z : CrystallineFibre G R p)

local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "env" n:arg => CrystallineFibre.envelope Z (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "PD" n:arg => DividedPowerEnvelope.object (env n)
local notation "T" n:arg => DividedPowerRing.carrier (PD n)
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (T n))
local notation:max "xp" n:arg i:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (env n)) (MvPolynomial.X i)
local notation:max "cp" n:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (env n))
local notation:max "bar" n:arg => (T n) ⧸ pI (T n)
local notation:max "inc" n:arg a:arg b:arg t:arg =>
  increment p.val (PD n) (xp n (a,t)) (xp n (b,t))
local notation:max "face" i:arg =>
  CommAlgCat.Hom.hom (CategoryTheory.Functor.map (E) (SimplexCategory.δ i))
local notation:max "fd" n:arg => pdDifferential V Z n
local notation:max "fc" n:arg i:arg => pdCoface V Z n i

private def Compatible (k : (n : ℕ) → Q n →+* bar n) : Prop :=
  ∀ (n : ℕ) (i : Fin (n+2)) (x : Q n), k (n+1) (face i x) = fc n i (k n x)

section Edges

private theorem edge_reduction (k : (n : ℕ) → Q n →+* bar n)
    (hf : Compatible D Z k) (w : Q 1) (t : V.generators)
    (hw : k 1 w = q 1 (inc 1 0 1 t)) (n : ℕ) (i : Fin n) :
    k n (((E).map (subinterval i.val 1 (by omega : i.val+1 ≤ n))).hom w) =
      q n (inc n i.castSucc i.succ t) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : i = 0 := Fin.eq_zero _
      have he : subinterval 0 1 (by decide : 0+1 ≤ 1) = 𝟙 ⦋1⦌ := by
        ext x : 3
        exact Fin.ext rfl
      erw [he,CategoryTheory.Functor.map_id]
      exact hw
    | succ n =>
      obtain ⟨o,l,he,ha,hb⟩ := subinterval_step n i
      rw [he,Functor.map_comp]
      exact (hf _ l _).trans ((congrArg (fc _ l) (ih o)).trans
        ((pdCoface_increment V Z _ l _ _ t).trans (by rw [ha,hb])))

end Edges

section Coefficients

private theorem marked_coface (n : ℕ) (i : Fin (n+2)) (y : Y) :
    face i ((m n) y) = (m (n+1)) y := by
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective ((m n) y)
  rw [← hu]
  exact ((D.compatible (δ i)).2 y u hu.symm).symm

private theorem reduce_scalar (k : (n : ℕ) → Q n →+* bar n)
    (hf : Compatible D Z k)
    (hb : ∀ b, k 0 (red 0 (algebraMap B (U 0) b)) = q 0 (cp 0 (Ideal.Quotient.mk IB b)))
    (n : ℕ) (b : B) :
    k n (algebraMap C (Q n) (π b)) = q n (cp n (Ideal.Quotient.mk IB b)) := by
  induction n with
  | zero => exact hb b
  | succ n ih =>
    obtain ⟨d,_,hc,_,hq⟩ := pdCoface_spec V Z n 0
    have he : face (0 : Fin (n+2)) (algebraMap C (Q n) (π b)) =
        algebraMap C (Q (n+1)) (π b) := (face (0 : Fin (n+2))).commutes _
    rw [← he, hf n 0, ih, hq]
    exact congrArg (q (n+1)) (RingHom.congr_fun hc _)

private theorem reduce_coordinate (k : (n : ℕ) → Q n →+* bar n)
    (hf : Compatible D Z k)
    (hx : ∀ t : V.generators, k 0 ((m 0) (r t.val)) = q 0 (xp 0 (0,t)) ^ p.val)
    (n : ℕ) (t : V.generators) :
    k n ((m n) (r t.val)) = q n (xp n (0,t)) ^ p.val := by
  induction n with
  | zero => exact hx t
  | succ n ih =>
    obtain ⟨d,_,_,hv,hq⟩ := pdCoface_spec V Z n 1
    rw [← marked_coface D n 1, hf n 1, ih, map_pow, hq, hv]
    rfl

private theorem reduce_word (k : (n : ℕ) → Q n →+* bar n)
    (hf : Compatible D Z k)
    (hx : ∀ t : V.generators, k 0 ((m 0) (r t.val)) = q 0 (xp 0 (0,t)) ^ p.val)
    (n : ℕ) (l : List V.generators) :
    k n ((m n) (r (prodR l))) = (l.map (fun t => q n (xp n (0,t)) ^ p.val)).prod := by
  induction l with
  | nil => rw [List.map_nil,List.prod_nil,map_one,map_one,map_one,List.map_nil,List.prod_nil]
  | cons t l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,map_mul,map_mul,
      reduce_coordinate D Z k hf hx,ih,List.map_cons,List.prod_cons]

end Coefficients

section Symbols

private theorem reduce_edgeSymbol (k : (n : ℕ) → Q n →+* bar n)
    (hf : Compatible D Z k)
    (hb : ∀ b, k 0 (red 0 (algebraMap B (U 0) b)) = q 0 (cp 0 (Ideal.Quotient.mk IB b)))
    (hx : ∀ t : V.generators, k 0 ((m 0) (r t.val)) = q 0 (xp 0 (0,t)) ^ p.val)
    (b : V.generators → U 1) (hd : ∀ t, k 1 (red 1 (b t)) = q 1 (inc 1 0 1 t))
    (n : ℕ) (s : Term n) :
    k n (edgeSymbol D b n s) = pdSymbol V Z n s := by
  let e : Q n := edges E n (fun i => red 1 (b (s.2.2 i)))
  change k n (π s.1 • ((m n) (r (prodR s.2.1)) * e)) = _
  rw [Algebra.smul_def, map_mul, map_mul, reduce_scalar D Z k hf hb, reduce_word D Z k hf hx]
  unfold pdSymbol
  refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
  change k n (∏ i : Fin n, (((E).map (subinterval i.val 1
    (by omega : i.val+1 ≤ n))).hom (red 1 (b (s.2.2 i))) : Q n)) = _
  erw [map_prod]
  exact Finset.prod_congr rfl fun i _ => edge_reduction D Z k hf _ _ (hd _) n i

private theorem reduce_d (k : (n : ℕ) → Q n →+* bar n) (hf : Compatible D Z k)
    (n : ℕ) (x : Q n) :
    k (n+1) ((K).d n (n+1) x) = fd n (k n x) := by
  erw [affineCochains_d_apply E n x, diagonalDifferential_apply, pdDifferential_apply]
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_zsmul, hf n i x]

end Symbols

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Simultaneous quotient maps to the
uncompleted PD envelopes modulo p, with the differential, kernel, and
the reductions of the comparison on arbitrary sums of exterior generators. -/
theorem reduce_symbols (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∃ k : (n : ℕ) → Q n →+* bar n,
      (∀ n, Function.Surjective (k n)) ∧
      (∀ n (x : Q n), k n x = 0 ↔ ∃ y : Q n, x = j h • y) ∧
      (∀ n (x : Q n), k (n+1) ((K).d n (n+1) x) = fd n (k n x)) ∧
      ∀ n (l : List (Term n)), ∃ x : Q n,
        (K).homologyι n (continuous D hD n (AdicCompletion.of P _ (l.map (φ n)).sum)) =
          (K).pOpcycles n x ∧ k n x = (l.map (pdSymbol V Z n)).sum := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨k,hs,hk,hb,hx,hd,hf⟩ := reduced_diagram D Z hD h hI
  have hf' : Compatible D Z k := by
    intro n i x
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (k n (red n w))
    obtain ⟨d,_,hc,ht,hq⟩ := pdCoface_spec V Z n i
    rw [← hz,hq]
    exact hf n i d hc ht w z hz.symm
  refine ⟨k,hs,?_,reduce_d D Z k hf',?_⟩
  · intro n x
    have he : (m n) (((algebraMap C Y).comp (j)) h) = algebraMap C (Q n) (j h) :=
      (D.point ⦋n⦌).over _
    rw [← RingHom.mem_ker, hk, he, Ideal.mem_span_singleton]
    exact exists_congr fun y => by rw [Algebra.smul_def]
  obtain ⟨_,hβ⟩ := markedBockstein_exists D
  choose b db _ using fun t : V.generators => (hβ _ _ (D.residue ⦋0⦌ (0,t))).exists
  have hu (t : V.generators) : k 1 (red 1 (b t)) = q 1 (inc 1 0 1 t) := by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact hd t _ _ (db t) (increment_mul p.val _ (coordinate_sub_mem V Z 1 0 1 t))
  intro n l
  refine ⟨_,continuous_sum_edges D hD b db n l,?_⟩
  induction l with
  | nil => rw [List.map_nil,List.sum_nil,map_zero,List.map_nil,List.sum_nil]
  | cons s l ih =>
    rw [List.map_cons,List.sum_cons,map_add,ih,reduce_edgeSymbol D Z k hf' hb hx b hu,
      List.map_cons,List.sum_cons]

end Masullo.ADIV.PrimeComparison.HodgeTateCup
