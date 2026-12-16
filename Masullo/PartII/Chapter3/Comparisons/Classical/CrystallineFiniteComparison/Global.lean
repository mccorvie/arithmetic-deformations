module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseChange
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Sections
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePDTower

/-!
ADIV 5.3.1, pp. 30–31 and Complete II.3.8.2.1, pp. 207–208.
Finite PD sections are the derived sections of the ordinary affine
de Rham diagram on all charts. The comparison is linear at finite level.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "R" m:arg => S ⧸ Iₚ ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m

/-- Derived sections of the ordinary de Rham diagram at exponent m. -/
@[expose] public def affineSections (m : ℕ) : DerivedCategory (ModuleCat.{u} (R m)) :=
  sectionsOfComplex (assemble (finiteForms p f m))

variable [Smooth f]

/-- The map on the complex of diagrams, prior to taking derived sections. -/
@[expose] public def diagramMap (m : ℕ) :
    simplexComplex.obj (PD m) ⟶ assemble (finiteForms p f m) :=
  assembleMap (D := PD m) (pdToDeRham p f N m)

/-- The map is a quasi-isomorphism of complexes of diagrams. -/
public theorem diagramMap_quasiIso (m : ℕ) : QuasiIso (diagramMap p f N m) :=
  assembleMap_quasiIso (D := PD m) (pdToDeRham p f N m)
    (pdToDeRham_quasiIso p f N m)

/-- Paper: ADIV 5.3.1, p. 30. Comparison of the global PD sections with
the derived limit over charts of ordinary de Rham forms at finite precision.
It works with any resolution of the original diagram. -/
public def pdSectionsIso {m : ℕ} (K : InjectiveResolution (PD m)) :
    pdSections p f N K ≅ affineSections p f m :=
  simplexSectionsIso K ≪≫ sectionsIso (diagramMap p f N m) (diagramMap_quasiIso p f N m)

/-- Global affine de Rham sections in the module universe of the small
crystalline site, with the tower indexing convention. -/
@[expose] public def affineLevel (n : ℕ) : DerivedCategory (ModuleCat.{u+1} (R (n+1))) :=
  (ModuleCat.uliftFunctor.{u+1,u} _).mapDerivedCategory.obj (affineSections p f (n+1))

/-- Paper: ADIV 5.3.1, p. 30. Complete II.3.8.2.1, p. 208. The source
of the finite comparison is canonically computed by the affine de Rham diagram. -/
public def pdLevelIso (n : ℕ) (K : InjectiveResolution (PD (n+1))) :
    pdLevel p f N n K ≅ affineLevel p f n :=
  (ModuleCat.uliftFunctor.{u+1,u} _).mapDerivedCategory.mapIso (pdSectionsIso p f N K)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
