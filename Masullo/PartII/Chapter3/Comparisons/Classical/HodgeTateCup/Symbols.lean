module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Squares
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Products

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Natural alternating symbols on functions, with a cochain formula, and
the exterior power map on degree-one cohomology. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation "unitClass" => structureMap D 1
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.map (algebraMap B (U n)) J)

theorem unit_cup (n : ℕ) (a : H n) : cup E (Nat.zero_add n) unitClass a = a := by
  rw [structure_cup, map_one]
  rfl

theorem cup_unit (n : ℕ) (a : H n) : cup E (Nat.add_zero n) a unitClass = a := by
  rw [cup_structure, map_one]
  rfl

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. In the normalized orientation, the
symbol of a tuple of functions on the completed pullback. -/
def symbol (n : ℕ) : Y [⋀^Fin n]→ₗ[C] (H n) :=
  alternatingProducts E unitClass (fun k => algebraMap C (Module.End C (H k)))
    (fun k c a b => by
      change cup E _ (c • a) b = c • cup E _ a b
      rw [map_smul, LinearMap.smul_apply])
    (fun k c a b => (cup E (Nat.add_comm 1 k) a).map_smul c b)
    (beta D).toAddMonoidHom (beta D).map_smul (beta_square D) n

theorem symbol_apply (n : ℕ) (v : Fin n → Y) :
    symbol D n v = products E unitClass n (fun i => beta D (v i)) := by
  unfold symbol
  rfl

theorem symbol_single (v : Fin 1 → Y) : symbol D 1 v = beta D (v 0) := by
  rw [symbol_apply, products_succ, products_zero]
  exact cup_unit D _ _

/-- Multiplicativity of the symbols under a cut at any vertex. -/
theorem symbol_split {i j n : ℕ} (h : i+j = n) (v : Fin n → Y) :
    symbol D n v = cup E h (symbol D i (fun k => v ⟨k.val, by omega⟩))
      (symbol D j (fun k => v ⟨i+k.val, by omega⟩)) := by
  rw [symbol_apply, symbol_apply, symbol_apply]
  exact products_split E unitClass h (unit_cup D j) _

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. The representative of a wedge of
exact differentials is the product of the divided differences pulled
onto consecutive edges of the n-simplex. This holds for any lifts. -/
theorem symbol_edges (n : ℕ) (v : Fin n → Y) (w : Fin n → U 0) (b : Fin n → U 1)
    (hw : ∀ i, red 0 (w i) = (D.point ⦋0⦌).mark (v i))
    (hb : ∀ i, diagonalDifferential D.algebras 0 (w i) =
      algebraMap B (U 1) (algebraMap A B (N.d p)) * b i) :
    (K).homologyι n (symbol D n v) = (K).pOpcycles n (edges E n (fun i => red 1 (b i))) := by
  have he : ((K).homologyι 0).hom unitClass = project E 0 1 := by
    have e := structureMap_apply D 1
    rw [map_one (D.point ⦋0⦌).mark] at e
    exact e
  rw [symbol_apply]
  exact products_apply E unitClass he n _ _ (fun i => beta_apply D _ _ _ (hw i) (hb i))

section Naturality

variable {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {V' : Chart G R'}
    (D' : MarkedDiagram N V' p) (ρ : R →ₐ[A ⧸ G.I] R')

/-- Naturality for the same marked restrictions as the degree-one comparison. -/
theorem symbol_natural (f : D.algebras ⟶ D'.algebras) (a : Y →ₐ[C] adamsPullback G R' p)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (n : ℕ) (v : Fin n → Y) :
    homologyMap ((affineCochains C).map (Functor.whiskerRight f (cartierFibre J))) n
      (symbol D n v) = symbol D' n (a ∘ v) := by
  rw [symbol_apply, symbol_apply, products_natural, structureMap_natural D D' ρ f a hρ hf, map_one]
  exact congrArg (products _ _ n) (funext fun i => beta_natural D D' ρ f a hρ hf (v i))

end Naturality

section Exterior

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 32. Exterior products over the full ring
of functions on the Adams pullback, acting via the markings. -/
def wedge (hD : D.IsAdamsDiagonal) (n : ℕ) :
    let := Module.compHom (H 1) (markedAction D 1).toRingHom
    let := Module.compHom (H n) (markedAction D n).toRingHom
    (⋀[Y]^n (H 1)) →ₗ[Y] (H n) :=
  let := Module.compHom (H 1) (markedAction D 1).toRingHom
  let := Module.compHom (H n) (markedAction D n).toRingHom
  exteriorPower.alternatingMapLinearEquiv
    (alternatingProducts E unitClass (fun k => (markedAction D k).toRingHom)
      (fun k => cup_action_left D (Nat.add_comm 1 k))
      (fun k => cup_action_right D (Nat.add_comm 1 k)) (AddMonoidHom.id (H 1))
      (fun _ _ => rfl) (cup_square D hD) n)

theorem wedge_apply (hD : D.IsAdamsDiagonal) (n : ℕ) (v : Fin n → H 1) :
    let := Module.compHom (H 1) (markedAction D 1).toRingHom
    let := Module.compHom (H n) (markedAction D n).toRingHom
    wedge D hD n (exteriorPower.ιMulti Y n v) = products E unitClass n v := by
  let := Module.compHom (H 1) (markedAction D 1).toRingHom
  let := Module.compHom (H n) (markedAction D n).toRingHom
  unfold wedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem wedge_beta (hD : D.IsAdamsDiagonal) (n : ℕ) (v : Fin n → Y) :
    let := Module.compHom (H 1) (markedAction D 1).toRingHom
    let := Module.compHom (H n) (markedAction D n).toRingHom
    wedge D hD n (exteriorPower.ιMulti Y n (fun i => beta D (v i))) = symbol D n v := by
  let := Module.compHom (H 1) (markedAction D 1).toRingHom
  let := Module.compHom (H n) (markedAction D n).toRingHom
  rw [wedge_apply, symbol_apply]

end Exterior

end Masullo.ADIV.PrimeComparison.HodgeTateCup
