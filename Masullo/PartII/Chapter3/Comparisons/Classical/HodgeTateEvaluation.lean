module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Classes
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation.Marked
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre

/-!
# Evaluation of crystalline cochains in characteristic p

ADIV v1, Theorem 5.4.1, pp. 31–32 (`thm:p-ht`), and Complete,
Theorem II.3.8.3.1, p. 209 (`2:thm:p-ht`). This is the closed-fibre
calculation for the product step of the comparison.

* `Frame.compare_coboundary` compares the signed PD cofaces with
  `HodgeTateCartier.formDTo` on the root algebra.
* `Frame.compare_edges` and `Frame.compare_edges_coboundary` identify
  evaluation on successive one-cocycles and their coboundaries.
  Use `Frame.pull_initial` for a coefficient from degree zero.
* `Frame.coordinate_inverseCartier` identifies the cohomology class
  of an evaluated coordinate symbol. `Frame.detect` reads its residues.
* `closed_classes` gives linear independence in the actual crystalline
  envelopes modulo p, for any selected coordinates with dual derivations.
  The coefficients act through the reduced marking of `closed_marking`.
  The cofaces and consecutive edge maps exist by
  `fibre_cofaces` and `fibre_edges`.

No comparison with completed forms or lifting of cohomology is used.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open Crystalline HodgeTateForms HodgeTateZero Set.powersetCard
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
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation:max "Z" h:arg => Y ⧸ Ideal.span {ι h}
local notation:max "π" h:arg => Ideal.Quotient.mk (Ideal.span {ι h})
local notation:max "face" n:arg => Frame.modMap (E n) (E (n+1)) p.val

/-- The actual scalar maps over the closed Adams quotient, in all
degrees simultaneously, and their compatibility with all cofaces. -/
theorem closed_scalars (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ a : (n : ℕ) → Z h →+* bar n,
      (∀ n (u : A), a n (π h (ι u)) = q n (cp n (z u))) ∧
      (∀ n (i : V.generators), a n (π h (r i.val)) = q n (xp n (0,i)) ^ p.val) ∧
      ∀ (n : ℕ) (i : Fin (n+2)) (d : P n →+* P (n+1)),
        Frame.Reindex (E n) (E (n+1)) i.succAbove d → ∀ t,
          face n d (a n t) = a (n+1) t := by
  obtain ⟨k,_,hk,hb,hx,hm,_⟩ := closed_marking D W hD h hI
  have ha (n : ℕ) : Ideal.span {ι h} ≤ RingHom.ker ((k n).comp (m n)) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
      ← RingHom.mem_ker, hk]
    exact Ideal.mem_span_singleton_self _
  let a (n : ℕ) := Ideal.Quotient.lift _ _ (ha n)
  refine ⟨a,hb,hx,fun n i d hd t => ?_⟩
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
  exact hm n i d hd t

/-- Square-zero for the signed differentials on the reduced envelopes,
by descent of the alternating differential along the surjective reductions. -/
theorem closed_square (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h})
    (n : ℕ) (d : Fin (n+2) → P n →+* P (n+1))
    (e : Fin (n+3) → P (n+1) →+* P (n+2))
    (hd : ∀ i, Frame.Reindex (E n) (E (n+1)) i.succAbove (d i))
    (he : ∀ i, Frame.Reindex (E (n+1)) (E (n+2)) i.succAbove (e i)) (w : bar n) :
    ∑ i, (-1 : ℤ)^i.val • face (n+1) (e i)
      (∑ j, (-1 : ℤ)^j.val • face n (d j) w) = 0 := by
  obtain ⟨k,hs,_,_,_,_,hf,_⟩ := closed_marking D W hD h hI
  obtain ⟨w,rfl⟩ := hs n w
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← hf n d hd, ← hf (n+1) e he, diagonalDifferential_square, map_zero, map_zero]

variable {L : Type u} [LinearOrder L] [Fintype L] (v : L → V.generators)

include N in
private theorem test_classes (h : A) (hI : G.I = Ideal.span {h})
    (δ : L → Derivation A₀ R R) (hδ : ∀ i j, δ i (v j).val = if j = i then 1 else 0)
    (n : ℕ) (d : Fin (n+2) → P n →+* P (n+1))
    (hd : ∀ i, Frame.Reindex (E n) (E (n+1)) i.succAbove (d i))
    (a : Z h →+* bar (n+1)) (ac : ∀ u : A, a (π h (ι u)) = q (n+1) (cp (n+1) (z u)))
    (ax : ∀ i : V.generators, a (π h (r i.val)) = q (n+1) (xp (n+1) (0,i)) ^ p.val)
    (t : Set.powersetCard L (n+1) → Z h) (w : bar n)
    (hw : ∑ s, a (t s) * q (n+1) (Frame.symbol p.val (E (n+1))
        (v ∘ ofFinEmbEquiv.symm s)) =
      ∑ i, (-1 : ℤ)^i.val • face n (d i) w) :
    ∀ s, t s = 0 := by
  choose u hu using fun s => Ideal.Quotient.mk_surjective (t s)
  have ht : t = (π h) ∘ u := funext fun s => (hu s).symm
  rw [ht] at hw
  have ha := fibre_independent N V W v h hI δ hδ n d hd (a.comp (π h)) ac ax u w hw
  intro s
  rw [← hu s, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ha s

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Closed-fibre independence in
every positive degree. The closed Adams quotient acts compatibly on
the PD cochains, and the increasing Cartesian symbols of coordinates
with dual derivations are linearly independent in cohomology.

The incoming and outgoing maps are the signed cofaces of these same
envelopes. Their composite vanishes by `closed_square`. -/
theorem closed_classes (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h})
    (δ : L → Derivation A₀ R R) (hδ : ∀ i j, δ i (v j).val = if j = i then 1 else 0) :
    ∃ a : (n : ℕ) → Z h →+* bar n,
      (∀ n (u : A), a n (π h (ι u)) = q n (cp n (z u))) ∧
      (∀ n (i : V.generators), a n (π h (r i.val)) = q n (xp n (0,i)) ^ p.val) ∧
      ∀ (n : ℕ) (d : Fin (n+2) → P n →+* P (n+1))
        (e : Fin (n+3) → P (n+1) →+* P (n+2)),
      (∀ i, Frame.Reindex (E n) (E (n+1)) i.succAbove (d i)) →
      (∀ i, Frame.Reindex (E (n+1)) (E (n+2)) i.succAbove (e i)) →
      let f := fun i => face n (d i)
      let g := fun i => face (n+1) (e i)
      ∃ (hf : ∀ i t, f i (a n t) = a (n+1) t) (hg : ∀ i t, g i (a (n+1) t) = a (n+2) t),
      letI := (a n).toAlgebra
      letI := (a (n+1)).toAlgebra
      letI := (a (n+2)).toAlgebra
      let K := LinearMap.ker (signed (a (n+1)) (a (n+2)) g hg)
      let J' := (LinearMap.range (signed (a n) (a (n+1)) f hf)).comap K.subtype
      ∃ u : Set.powersetCard L (n+1) → K,
        (∀ s, (u s).val = q (n+1) (Frame.symbol p.val (E (n+1)) (v ∘ ofFinEmbEquiv.symm s))) ∧
        LinearIndependent (Z h) (fun s => (Submodule.Quotient.mk (u s) : K ⧸ J')) := by
  obtain ⟨a,ac,ax,ha⟩ := closed_scalars D W hD h hI
  refine ⟨a,ac,ax,fun n d e hd he => ?_⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have diag (j : ℕ) := Frame.diagonal_of_ker («S» := base) (E j) W.residue
    (fun i : V.generators => qr i.val) (toric_ideal V W j)
  have hf := fun i => ha n i (d i) (hd i)
  have hg := fun i => ha (n+1) i (e i) (he i)
  exact ⟨hf,hg, independent_classes (a n) (a (n+1)) (a (n+2))
    (fun i => face n (d i)) (fun i => face (n+1) (e i)) hf hg
    (fun s : Set.powersetCard L (n+1) =>
      q (n+1) (Frame.symbol p.val (E (n+1)) (v ∘ ofFinEmbEquiv.symm s)))
    (fun _ => Frame.mod_symbol_closed p.val (E (n+1)) (E (n+2)) (diag _) (diag _) e he _)
    (test_classes (N := N) W v h hI δ hδ n d hd (a (n+1)) (ac _) (ax _))⟩

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
