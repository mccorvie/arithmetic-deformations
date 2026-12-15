module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Fibre
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Nerve
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Reduction
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The closed marking in every degree. Use the simultaneous reduction
of the Adams diagram to identify the base coefficients, the p-th
powers and the degree-one symbols on the crystalline side. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateZero CategoryTheory
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p) (W : CrystallineFibre G R p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap (B ⧸ J) Y)
  (RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B))
local notation "r" => pullbackCoordinate G R p
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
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
local notation:max "z" a:arg => Ideal.Quotient.mk IB (algebraMap A B a)
local notation "dₚ" => algebraMap A B (N.d p)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation:max "face" i:arg => CommAlgCat.Hom.hom (D.algebras.map (SimplexCategory.δ i))
local notation:max "c" n:arg => algebraMap B (U n)

variable (V) in
/-- The cofaces exist with the vertex convention used by the
alternating differential, in every crystalline degree. -/
theorem fibre_cofaces (n : ℕ) :
    ∃ d : Fin (n+2) → P n →+* P (n+1),
      ∀ i, Frame.Reindex (E n) (E (n+1)) i.succAbove (d i) := by
  choose d hd using fun i : Fin (n+2) => HodgeTateForms.rename_pd («S» := base) W.residue
    (fun j : V.generators => qr j.val) (E n) (E (n+1))
    (toric_ideal V W n) (toric_ideal V W (n+1)) i.succAbove
  exact ⟨d,hd⟩

variable (V) in
/-- All consecutive edge maps exist on the crystalline envelopes. -/
theorem fibre_edges (n : ℕ) :
    ∃ e : Fin n → P 1 →+* P n,
      ∀ i, Frame.Reindex (E 1) (E n) (Frame.adjacent i) (e i) := by
  choose e he using fun i : Fin n => HodgeTateForms.rename_pd («S» := base) W.residue
    (fun j : V.generators => qr j.val) (E 1) (E n)
    (toric_ideal V W 1) (toric_ideal V W n) (Frame.adjacent i)
  exact ⟨e,he⟩

variable (V) in
/-- The initial vertex map for the coefficient of an edge product. -/
theorem fibre_initial (n : ℕ) :
    ∃ e : P 0 →+* P n, Frame.Reindex (E 0) (E n) (fun _ => 0) e :=
  HodgeTateForms.rename_pd («S» := base) W.residue
    (fun j : V.generators => qr j.val) (E 0) (E n)
    (toric_ideal V W 0) (toric_ideal V W n) (fun _ => 0)

/-- The reduction maps transport the marking to a compatible family
of scalar maps. They also take all solutions of the degree-one divided
coboundary equation to the indicated increments, and their successive
edge products to the Cartesian symbols in all degrees. -/
theorem closed_marking (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ k : (n : ℕ) → Q n →+* bar n,
      (∀ n, Function.Surjective (k n)) ∧
      (∀ n, RingHom.ker (k n) = Ideal.span {(m n) (ι h)}) ∧
      (∀ (n : ℕ) (a : A), k n ((m n) (ι a)) = q n (cp n (z a))) ∧
      (∀ (n : ℕ) (i : V.generators), k n ((m n) (r i.val)) = q n (xp n (0,i)) ^ p.val) ∧
      (∀ (n : ℕ) (i : Fin (n+2)) (d : P n →+* P (n+1)),
        Frame.Reindex (E n) (E (n+1)) i.succAbove d → ∀ a,
        Frame.modMap (E n) (E (n+1)) p.val d (k n ((m n) a)) =
          k (n+1) ((m (n+1)) a)) ∧
      (∀ (n : ℕ) (d : Fin (n+2) → P n →+* P (n+1)),
        (∀ i, Frame.Reindex (E n) (E (n+1)) i.succAbove (d i)) → ∀ w : U n,
        k (n+1) (red (n+1) (diagonalDifferential D.algebras n w)) =
          ∑ i, (-1 : ℤ)^i.val • Frame.modMap (E n) (E (n+1)) p.val (d i) (k n (red n w))) ∧
      (∀ (i : V.generators) (w : U 1),
        diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) = c 1 dₚ * w →
        k 1 (red 1 w) = q 1 (increment p.val (E 1).object (xp 1 (0,i)) (xp 1 (1,i)))) ∧
      ∀ (n : ℕ) (e : Fin n → P 1 →+* P n),
        (∀ i, Frame.Reindex (E 1) (E n) (Frame.adjacent i) (e i)) →
        ∀ (v : Fin n → V.generators) (w : Fin n → U 1),
          (∀ i, diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,v i)) = c 1 dₚ * w i) →
          (∏ i, Frame.modMap (E 1) (E n) p.val (e i) (k 1 (red 1 (w i)))) =
            q n (Frame.symbol p.val (E n) v) := by
  obtain ⟨k,hs,hk,hb,hx,hd,hf⟩ := reduced_diagram D W hD h hI
  have hm (n : ℕ) (i : Fin (n+2)) (d : P n →+* P (n+1))
      (he : Frame.Reindex (E n) (E (n+1)) i.succAbove d) (a : Y) :
      Frame.modMap (E n) (E (n+1)) p.val d (k n ((m n) a)) = k (n+1) ((m (n+1)) a) := by
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((m n) a)
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (k n ((m n) a))
    have e := hf n i d he.2.1 he.2.2 t u (by rw [ht,hu])
    rw [← hu, Frame.modMap_mk, ← e]
    exact congrArg (k (n+1)) ((D.compatible (SimplexCategory.δ i)).2 a t ht.symm).symm
  have hd₁ (n : ℕ) :
      ∃ d : P n →+* P (n+1), Frame.Reindex (E n) (E (n+1)) (1 : Fin (n+2)).succAbove d := by
    obtain ⟨d,he⟩ := fibre_cofaces V W n
    exact ⟨d 1,he 1⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have diag := Frame.diagonal_of_ker («S» := base) (E 1) W.residue
    (fun j : V.generators => qr j.val) (toric_ideal V W 1)
  have inc (i : V.generators) (w : U 1)
      (hw : diagonalDifferential D.algebras 0 (D.lift ⦋0⦌ (0,i)) = c 1 dₚ * w) :
      k 1 (red 1 w) = q 1 (increment p.val (E 1).object (xp 1 (0,i)) (xp 1 (1,i))) :=
    hd i w _ hw (increment_mul p.val (E 1).object (diag 0 1 i))
  refine ⟨k,hs,hk,?_,?_,hm,?_,inc,?_⟩
  · intro n a
    induction n with
    | zero =>
      have he : (m 0) (ι a) = red 0 (c 0 (algebraMap A B a)) := (D.point ⦋0⦌).over _
      rw [he,hb]
    | succ n ih =>
      obtain ⟨d,he⟩ := hd₁ n
      rw [← hm n 1 d he, ih, Frame.modMap_mk]
      exact congrArg (q (n+1)) (RingHom.congr_fun he.2.1 _)
  · intro n i
    induction n with
    | zero => exact hx i
    | succ n ih =>
      obtain ⟨d,he⟩ := hd₁ n
      rw [← hm n 1 d he, ih, map_pow, Frame.modMap_mk, he.2.2, Fin.one_succAbove_zero]
  · intro n d he w
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (k n (red n w))
    rw [diagonalDifferential_apply, ← hu]
    simp only [map_sum, map_zsmul, Frame.modMap_mk]
    exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ)^i.val • ·)
      (hf n i (d i) (he i).2.1 (he i).2.2 w u hu.symm)
  · intro n e he v w hw
    simp only [fun i => inc (v i) (w i) (hw i)]
    exact Frame.symbol_edges p.val (E n) (E 1) diag e he v

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
