module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.DeRham
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.Two
import Mathlib.LinearAlgebra.Isomorphisms

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32 (`thm:p-ht`), and Complete,
Theorem II.3.8.3.1, p. 209 (`2:thm:p-ht`). Algebraic Cartier calculation
for the closed-fibre model used in `Sec5b_HodgeTateSpanning_Fibre`.

Write `U = Z[Xᵢ]/(Xᵢᵖ - yᵢ)` with `p = 0` in the coefficient ring `Z`.
Choose an order of the finite coordinate set to write the wedge coefficients.
The differential `dTo D j` into degree `j` uses the coordinate partials
(`partials p y hz`, or any family with the same values on the roots).

* `root_integrate_forms` gives existence and uniqueness of the scalar
  family for any closed relative Kähler form. The differential satisfies
  the de Rham rule `formDTo_ιMulti`.
* `root_homotopy_degree` gives a linear homotopy. For a closed family of
  coefficients `root_integrate_degree` gives a primitive and the residues.
* `root_integrate_two` uses alternating arrays without an order on `W`.
* `cartierEquiv` identifies closed forms modulo exact forms with the free
  coefficient module on the sets of `j` coordinates.
* `cartierBasis_apply` and `cartierGenerator_wedge` identify the basis
  classes with exterior products of the degree-one Cartier representatives.
* `inverseCartier_ιMulti` computes the map on arbitrary pure wedges.

These are calculations on the root quotient, before transport to PD cochains. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

open MvPolynomial

universe u

section Classes

variable {Z W : Type u} [CommRing Z] [LinearOrder W] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
  (D : W → Derivation Z (MvPolynomial W Z ⧸ rootIdeal p y) (MvPolynomial W Z ⧸ rootIdeal p y))
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)

private def cycleResidue (j : ℕ) : cycles D j →ₗ[Z] (Set.powersetCard W j → Z) :=
  (residueAt p y j).comp (cycles D j).subtype

private theorem cycleResidue_surjective
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) :
    Function.Surjective (cycleResidue p y D j) := by
  intro z
  exact ⟨⟨representativeAt p y j z, (mem_cycles D j _).mpr
    (representativeAt_closed p y D hx j z)⟩, residueAt_representativeAt p y j z⟩

/-- The closed coefficient family supported at one wedge, with the
Cartier exponents on its roots. -/
def cartierGenerator (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (j : ℕ) (s : Set.powersetCard W j) : cycles D j :=
  ⟨representativeAt p y j (Pi.single s 1), (mem_cycles D j _).mpr
    (representativeAt_closed p y D hx j _)⟩

theorem cartierGenerator_apply (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (j : ℕ) (s t : Set.powersetCard W j) :
    (cartierGenerator p y D hx j s).val t =
      if t = s then ∏ i ∈ s.val, (x i) ^ (p-1) else 0 := by
  change representativeAt p y j (Pi.single s 1) t = _
  rw [representativeAt_apply]
  split
  next h => rw [h, Pi.single_eq_same, map_one, one_mul]
  next h => rw [Pi.single_eq_of_ne h, map_zero, zero_mul]

variable [Fintype W]

/-- Identification of each cocycle generator with the ordered wedge of
the inverse Cartier one-forms in the exterior power of relative differentials. -/
theorem cartierGenerator_wedge (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (j : ℕ) (s : Set.powersetCard W j) :
    (cartierGenerator p y D hx j s).val =
      wedgeCoefficients p y hz j (exteriorPower.ιMulti_family U j
        (fun i : W => (x i) ^ (p-1) • KaehlerDifferential.D Z U (x i)) s) :=
  (wedgeCoefficients_cartier p y hz j s).symm

private theorem cycleResidue_ker (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) :
    boundaries D j = LinearMap.ker (cycleResidue p y D j) := by
  ext a
  rw [mem_boundaries, LinearMap.mem_ker]
  change (∃ g, dTo D j g = a.val) ↔ residueAt p y j a.val = 0
  constructor
  · rintro ⟨g,hg⟩
    rw [← hg, residueAt_dTo p y D hz hx]
  · intro h
    obtain ⟨g,hg⟩ := root_integrate_degree p y D hz hx j a.val ((mem_cycles D j _).mp a.prop)
    rw [h, map_zero, add_zero] at hg
    exact ⟨g,hg.symm⟩

/-- The degree-`j` Cartier isomorphism on the root algebra. The quotient
of closed coefficient families by exact ones is a free `Z`-module with
one coordinate for every increasing wedge. -/
def cartierEquiv (hz : (p : Z) = 0) (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (j : ℕ) : (cycles D j ⧸ boundaries D j) ≃ₗ[Z] (Set.powersetCard W j → Z) :=
  (Submodule.quotEquivOfEq _ _ (cycleResidue_ker p y D hz hx j)).trans
    ((cycleResidue p y D j).quotKerEquivOfSurjective (cycleResidue_surjective p y D hx j))

theorem cartierEquiv_mk (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) (a : cycles D j) :
    cartierEquiv p y D hz hx j (Submodule.Quotient.mk a) = residueAt p y j a.val := by
  rw [cartierEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem cartierEquiv_symm_apply (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) (z : Set.powersetCard W j → Z) :
    (cartierEquiv p y D hz hx j).symm z = Submodule.Quotient.mk
      (⟨representativeAt p y j z, (mem_cycles D j _).mpr
        (representativeAt_closed p y D hx j z)⟩ : cycles D j) := by
  apply (cartierEquiv p y D hz hx j).injective
  rw [LinearEquiv.apply_symm_apply, cartierEquiv_mk, residueAt_representativeAt]

/-- Free basis of cohomology represented by the Cartier monomials. -/
def cartierBasis (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) :
    Module.Basis (Set.powersetCard W j) Z (cycles D j ⧸ boundaries D j) :=
  (Pi.basisFun Z (Set.powersetCard W j)).map (cartierEquiv p y D hz hx j).symm

theorem cartierBasis_apply (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) (s : Set.powersetCard W j) :
    cartierBasis p y D hz hx j s = Submodule.Quotient.mk (cartierGenerator p y D hx j s) := by
  rw [cartierBasis, Module.Basis.map_apply, Pi.basisFun_apply, cartierEquiv_symm_apply]
  rfl

/-- Inverse Cartier in increasing coordinates, from the exterior power
over the original scalar ring to the cohomology of the root quotient. -/
def inverseCartier (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) :
    (⋀[Z]^j (W → Z)) ≃ₗ[Z] (cycles D j ⧸ boundaries D j) :=
  ((Pi.basisFun Z W).exteriorPower j).equivFun.trans (cartierEquiv p y D hz hx j).symm

/-- On pure coordinate wedges the isomorphism sends each basis differential
to its degree-one Cartier representative and wedges the results. -/
theorem inverseCartier_wedge (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) (s : Set.powersetCard W j) :
    inverseCartier p y D hz hx j (exteriorPower.ιMulti_family Z j (Pi.basisFun Z W) s) =
      Submodule.Quotient.mk (cartierGenerator p y D hx j s) := by
  rw [← exteriorPower.basis_apply, inverseCartier, LinearEquiv.trans_apply,
    Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single,
    cartierEquiv_symm_apply]
  rfl

/-- The exterior product of the degree-one Cartier representatives is closed. -/
theorem cartierOne_wedge_closed (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) {j : ℕ} (z : Fin j → W → Z) :
    wedgeCoefficients p y hz j (exteriorPower.ιMulti U j (fun i => cartierOne p y (z i))) ∈
      cycles D j := by
  rw [mem_cycles, wedgeCoefficients_cartierOne, representativeAt_closed p y D hx]

/-- Inverse Cartier sends arbitrary decomposable elements to the class
of the corresponding wedge of degree-one representatives. -/
theorem inverseCartier_ιMulti (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) {j : ℕ} (z : Fin j → W → Z) :
    inverseCartier p y D hz hx j (exteriorPower.ιMulti Z j z) =
      Submodule.Quotient.mk (⟨wedgeCoefficients p y hz j
        (exteriorPower.ιMulti U j (fun i => cartierOne p y (z i))),
        cartierOne_wedge_closed p y D hz hx z⟩ : cycles D j) := by
  rw [inverseCartier, LinearEquiv.trans_apply, cartierEquiv_symm_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (wedgeCoefficients_cartierOne p y hz z).symm)

end Classes

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
