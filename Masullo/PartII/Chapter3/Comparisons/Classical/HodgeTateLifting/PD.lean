module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Symbols
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Line
public import Masullo.PartII.Chapter3.PrimewiseComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Nerve
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The closed-fibre calculation stated solely on ordinary PD envelopes
modulo p and the base change of algebraic forms. No choice of diagonal
or comparison map occurs in the tests. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open HodgeTateForms
open scoped TensorProduct

universe u

open Crystalline HodgeTateZero

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    (V : Chart G R) {p : Nat.Primes}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "j" => RingHom.comp π (algebraMap A B)
local notation "Ω" => KaehlerDifferential A₀ R
local notation "F" n:arg => C ⊗[A₀] (⋀[R]^n Ω)
local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation:max "φ" n:arg => algebraicSymbol V p n

variable (Z : CrystallineFibre G R p)

local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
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
local notation:max "skip" i:arg => SimplexCategory.Hom.toOrderHom (SimplexCategory.δ i)

section Faces

local notation "base" => DividedPowerRing.of S (pI S) Z.powers
local notation "v" => fun i : V.generators => Ideal.Quotient.mk (pI R) (Subtype.val i)

private theorem exists_face (n : ℕ) (i : Fin (n+2)) :
    ∃ d : T n →+* T (n+1),
      (PD n).dividedPowers.IsDPMorphism (PD (n+1)).dividedPowers d ∧
      d.comp (cp n) = cp (n+1) ∧
      ∀ a t, d (xp n (a,t)) = xp (n+1) (skip i a,t) :=
  rename_pd («S» := base) Z.residue (v) (env n) (env (n+1))
    (toric_ideal V Z n) (toric_ideal V Z (n+1)) (fun a => skip i a)

/-- Reindex the vertices by the injective map missing vertex i and
reduce the resulting PD morphism modulo p. -/
def pdCoface (n : ℕ) (i : Fin (n+2)) : bar n →+* bar (n+1) :=
  Ideal.quotientMap _ (exists_face V Z n i).choose (by
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_natCast]
    exact Ideal.mem_span_singleton_self _)

/-- The defining integral PD substitution for a closed coface. -/
theorem pdCoface_spec (n : ℕ) (i : Fin (n+2)) :
    ∃ d : T n →+* T (n+1),
      (PD n).dividedPowers.IsDPMorphism (PD (n+1)).dividedPowers d ∧
      d.comp (cp n) = cp (n+1) ∧
      (∀ a t, d (xp n (a,t)) = xp (n+1) (skip i a,t)) ∧
      ∀ z, pdCoface V Z n i (q n z) = q (n+1) (d z) := by
  obtain ⟨hd,hc,hx⟩ := (exists_face V Z n i).choose_spec
  exact ⟨_,hd,hc,hx,fun _ => rfl⟩

/-- Alternating coface differential of the PD envelopes modulo p. -/
@[expose] def pdDifferential (n : ℕ) : bar n →+ bar (n+1) :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • (pdCoface V Z n i).toAddMonoidHom

private theorem alt_apply {L M : Type u} [CommRing L] [CommRing M] {n : ℕ}
    (g : Fin n → L →+* M) (x : L) :
    (∑ i, (-1 : ℤ) ^ i.val • (g i).toAddMonoidHom) x = ∑ i, (-1 : ℤ) ^ i.val • g i x := by
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
  rfl

/-- Evaluate the alternating sum on a PD cochain. -/
theorem pdDifferential_apply (n : ℕ) (x : bar n) :
    pdDifferential V Z n x = ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • pdCoface V Z n i x :=
  alt_apply (pdCoface V Z n) x

/-- The coordinates at any two vertices agree modulo the PD ideal. -/
theorem coordinate_sub_mem (n : ℕ) (a b : Fin (n+1)) (t : V.generators) :
    xp n (b,t) - xp n (a,t) ∈ (PD n).ideal := by
  rw [← map_sub]
  apply (env n).algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  rw [toric_ideal V Z n, RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X', sub_self]

/-- Increments are functorial under the cofaces, including at p = 2. -/
theorem pdCoface_increment (n : ℕ) (i : Fin (n+2)) (a b : Fin (n+1)) (t : V.generators) :
    pdCoface V Z n i (q n (inc n a b t)) =
      q (n+1) (inc (n+1) (skip i a) (skip i b) t) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨d,hd,_,hx,hq⟩ := pdCoface_spec V Z n i
  rw [hq, increment_natural p.val d hd (coordinate_sub_mem V Z n a b t), hx, hx]

end Faces

/-- A scalar reduced from B, a monomial in the p-th powers at vertex
zero, and the product of the PD increments on consecutive edges. -/
@[expose] def pdSymbol (n : ℕ) (s : Term n) : bar n :=
  q n (cp n (Ideal.Quotient.mk IB s.1)) *
    ((s.2.1.map (fun t => q n (xp n (0,t)) ^ p.val)).prod *
      ∏ i : Fin n, q n (inc n i.castSucc i.succ (s.2.2 i)))

/-- Every closed PD cochain of positive degree is a finite sum of
the indicated symbols modulo a PD boundary. -/
@[expose] def PDSpans (n : ℕ) : Prop :=
  ∀ x : bar (n+1), pdDifferential V Z (n+1) x = 0 →
    ∃ (l : List (Term (n+1))) (y : bar n),
      x = (l.map (pdSymbol V Z (n+1))).sum + pdDifferential V Z n y

/-- Only the relations of the reduced exterior power occur. One tests
divisibility of the algebraic form by the image of h in C. -/
@[expose] def PDIndependent (h : A) (n : ℕ) : Prop :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  ∀ (l : List (Term (n+1))) (y : bar n),
    (l.map (pdSymbol V Z (n+1))).sum = pdDifferential V Z n y →
      ∃ z : F (n+1), (l.map (φ (n+1))).sum = j h • z

end Masullo.ADIV.PrimeComparison.HodgeTateCup
