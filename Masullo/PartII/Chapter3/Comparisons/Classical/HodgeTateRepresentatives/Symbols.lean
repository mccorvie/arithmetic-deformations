module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRepresentatives.Comparison
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRepresentatives.Edges

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32 (Complete II.3.8.3.1, p. 209).
The explicit integral Cartier wedge for a PD symbol, then its class
under the reduction of the ordered crystalline cochain map. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open Crystalline CategoryTheory MvPolynomial HodgeTateForms
open scoped TensorProduct Pointwise

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
    (N : Normalization G) (Z : CrystallineFibre G R p) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "𝓢" => CrystallineFibre.situation N Z
local notation "ε" => CrystallineFibre.presentation N Z V
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p.val : S)) (ComplexShape.up ℕ)
local notation "env" n:arg => CrystallineFibre.envelope Z (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "PD" n:arg => DividedPowerEnvelope.object (env n)
local notation "T" n:arg => DividedPowerRing.carrier (PD n)
local notation:max "q" n:arg => Ideal.Quotient.mk (pI (T n))
local notation:max "j" n:arg => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (env n))

local notation "L" => TensorProduct A₀ S R
local notation "Ω" => KaehlerDifferential S L
local notation "D" => KaehlerDifferential.D S L
local notation "x" => (fun t : V.generators => (1 ⊗ₜ[A₀] t.val : L))
local notation "Term" n:arg => B × List V.generators × (Fin n → V.generators)
local notation "P" => MvPolynomial V.generators S
local notation "ev" => aeval (R := S) x
local notation:max "xp" n:arg i:arg => j n (MvPolynomial.X i)
local notation:max "cp" n:arg => DividedPowers.DPMorphism.toRingHom
  (DividedPowerEnvelope.structureMap (env n))
local notation:max "inc" n:arg i:arg t:arg =>
  increment p.val (PD n) (xp n (Fin.castSucc i,t)) (xp n (Fin.succ i,t))
private def vertexMap (n : ℕ) (i : Fin (n+1)) : P →+* T n :=
  (j n).comp (mvPolynomialCoprojection S i).toRingHom

local notation:max "vertex" n:arg i:arg => vertexMap Z V n i
local notation "g" => crystallineOrdinaryForms N Z V
local notation "f" => CategoryTheory.Functor.map red g
local notation:max "π" n:arg => Submodule.mkQ ((p.val : S) • (⊤ : Submodule S (⋀[L]^n Ω)))

section Integral

private theorem ordered_word (n : ℕ) (a : Fin (n+1) → P) :
    letI := (ρ).toAlgebra
    (g).f n (pdOrdinaryEquiv N Z V n (∏ i, vertex n i (a i))) =
      ev (a 0) • exteriorPower.ιMulti L n (fun i => D (ev (a i.succ))) := by
  let := (ρ).toAlgebra
  refine Eq.trans (congrArg ((g).f n) ?_) (crystallineOrdinaryForms_word N Z V n a)
  change pdOrdinaryEquiv N Z V n _ = crystallineWord 𝓢 ε a
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    RingHom.congr_fun (pdOrdinaryEquiv_spec N Z V n).2 (mvPolynomialCoprojection S i (a i))

private theorem vertex_X (n : ℕ) (i : Fin (n+1)) (t : V.generators) :
    vertex n i (X t) = xp n (i,t) := by
  exact congrArg (j n) (rename_X (fun y => (i,y)) t)

/-- The ordered map on any polynomial initial factor and the consecutive
divided increments. The PD identity is applied before reduction. -/
theorem crystallineOrdinaryForms_increments (n : ℕ) (b : P) (v : Fin n → V.generators) :
    letI := (ρ).toAlgebra
    (g).f n (pdOrdinaryEquiv N Z V n
      (j n (mvPolynomialCoprojection S (0 : Fin (n+1)) b) * ∏ i, inc n i (v i))) =
      ev b • exteriorPower.ιMulti L n (fun i => x (v i) ^ (p.val-1) • D (x (v i))) := by
  let := (ρ).toAlgebra
  have : Fact p.val.Prime := ⟨p.property⟩
  let a : T n →+ ⋀[L]^n Ω :=
    ((g).f n).hom.toAddMonoidHom.comp (pdOrdinaryEquiv N Z V n).toAddEquiv.toAddMonoidHom
  have h := ordered_increment_product («S» := S) (ev).toRingHom p.val (PD n)
    (fun i : Fin (n+1) => vertex n i) a (ordered_word N Z V n)
    (crystallineLift_regular p N V n) b (fun i => X (v i)) (fun i => by
      rw [vertex_X, vertex_X]
      exact coordinate_sub_mem V Z n i.castSucc i.succ (v i))
  simp only [vertex_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X] at h
  exact h

end Integral

variable (p) in
/-- The ordinary form on the smooth lift. The base scalar is reduced
modulo IB and the word is evaluated in the p-th powers. -/
@[expose] def cartierRepresentative (n : ℕ) (s : Term n) :
    letI := (ρ).toAlgebra
    ⋀[L]^n Ω := by
  let := (ρ).toAlgebra
  exact (algebraMap S L (Ideal.Quotient.mk IB s.1) *
      (s.2.1.map (fun t => x t ^ p.val)).prod) •
    exteriorPower.ιMulti L n (fun i => x (s.2.2 i) ^ (p.val-1) • D (x (s.2.2 i)))

local notation:max "coeff" s:arg =>
  (MvPolynomial.C (Ideal.Quotient.mk IB (Prod.fst s)) *
    List.prod (List.map (fun t => MvPolynomial.X t ^ (Subtype.val p)) (Prod.fst (Prod.snd s))) : P)

private theorem map_coefficient {U M H Y W : Type u} [CommRing U] [CommRing M]
    [CommRing H] [CommRing Y] (c : U →+* M) (b : U →+* H) (v : M →+* H)
    (q₀ : H →+* Y) (r : W → M) (z : W → H)
    (hc : ∀ a, v (c a) = b a) (hv : ∀ t, v (r t) = z t)
    (m : ℕ) (a : U) (l : List W) (n : ℕ) (f₀ : Fin n → H) :
    q₀ (b a) * ((l.map (fun t => q₀ (z t) ^ m)).prod * ∏ i, q₀ (f₀ i)) =
      q₀ (v (c a * (l.map (fun t => r t ^ m)).prod) * ∏ i, f₀ i) := by
  simp only [map_mul, hc, map_list_prod, List.map_map, Function.comp_def, map_pow, hv,
    map_prod, mul_assoc]

private theorem symbol_mk (n : ℕ) (s : Term n) :
    pdSymbol V Z n s =
      q n (vertex n 0 (coeff s) * ∏ i, inc n i (s.2.2 i)) := by
  have hc (z : S) : vertex n 0 (MvPolynomial.C z) = cp n z := by
    refine Eq.trans ?_ (RingHom.congr_fun (env n).algebraMap_comp z)
    exact congrArg (j n) (rename_C (fun y => ((0 : Fin (n+1)),y)) z)
  exact map_coefficient MvPolynomial.C (cp n) (vertex n 0) (q n) X (fun t => xp n (0,t))
    hc (vertex_X Z V n 0) p.val (Ideal.Quotient.mk IB s.1) s.2.1 n (fun i => inc n i (s.2.2 i))

/-- The reduced ordered cochain map sends the toric symbol to the
Cartier representative modulo p. This includes the empty wedge. -/
theorem crystallineOrdinaryForms_pdSymbol (n : ℕ) (s : Term n) :
    letI := (ρ).toAlgebra
    (f).f n (pdReductionEquiv N Z V n (pdSymbol V Z n s)) =
      π n (cartierRepresentative p V n s) := by
  let := (ρ).toAlgebra
  rw [symbol_mk, pdReductionEquiv_mk]
  refine congrArg (π n) ((crystallineOrdinaryForms_increments N Z V n (coeff s) s.2.2).trans ?_)
  simp only [cartierRepresentative, map_mul, aeval_C, map_list_prod, List.map_map,
    Function.comp_def, map_pow, aeval_X]
  rfl

end Masullo.ADIV.PrimeComparison.HodgeTateCup
