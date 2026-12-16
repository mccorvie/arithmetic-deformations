module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ModelNatural
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Families

/-!
# Geometric reduction for the linear finite crystalline comparison

ADIV v1, §5.3, pp. 30–31. Complete II.3.8.2.1, pp. 207–208.
The adjacent transition is constructed from maps of PD liftings, base
change of the PD differential and derived sections. See
`modelRestrictionIso_natural` for the explicit linear presentation,
`finiteGeometricIso_natural` for the actual coefficient complexes, and
`quotientTransition_resolution` for the higher-linear resolution map.
`quotientTransition_iff_resolution` tests the source square on that resolution.
The final criteria retain the single-level formulas and the source
square on coefficient complexes as explicit hypotheses.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

private theorem inverse_natural {C : Type*} [Category* C] {X Y U V : C}
    (e : X ≅ Y) (d : U ≅ V) {i : X ⟶ U} {j : Y ⟶ V}
    (h : i ≫ d.hom = e.hom ≫ j) :
    j ≫ d.inv = e.inv ≫ i := by
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local instance canonicalTransitionFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalization G) (n : ℕ)

local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => CompletedBase G p ⧸ IB
local notation "P" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "γ" => crystallineBasePowers p N

local notation:max "res" k:arg => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (Ideal.Quotient.mk (P ^ (k+1))))
local notation:max "cmp" k:arg => canonicalQuotientIso p f N k
local notation "t" => quotientTransition p γ fibre n
local notation "d" => deRhamTransition p γ ρ f n

/-- Paper: ADIV §5.3, p. 30 and Complete II.3.8.2.1, p. 207.
The comparison over S/pⁿ⁺¹ commutes in D(S) with the geometrically
defined de Rham transition, given the single-level formulas and the
compatibility of the source identification on linear coefficients. -/
theorem canonicalQuotientIso_naturality :
    letI := crystallineBaseAlgebra p N
    ∀ (h₁ : LevelFormulas p γ ρ f (n+1)) (h₀ : LevelFormulas p γ ρ f n),
      CoefficientSquare p γ ρ f n h₁.action h₀.action →
      t ≫ (res n).map (cmp n).hom =
        (res (n+1)).map (cmp (n+1)).hom ≫ d h₁.action h₀.action := by
  let := crystallineBaseAlgebra p N
  exact quotient_naturality p γ ρ f n

/-- The same criterion in the direction needed for composition with a
map from a PD level, as in crystalline_comparison_of_pdLevels. -/
theorem canonicalQuotientIso_inv_naturality :
    letI := crystallineBaseAlgebra p N
    ∀ (h₁ : LevelFormulas p γ ρ f (n+1)) (h₀ : LevelFormulas p γ ρ f n),
      CoefficientSquare p γ ρ f n h₁.action h₀.action →
      d h₁.action h₀.action ≫ (res n).map (cmp n).inv =
        (res (n+1)).map (cmp (n+1)).inv ≫ t := by
  let := crystallineBaseAlgebra p N
  intro h₁ h₀ hi
  exact inverse_natural ((res (n+1)).mapIso (cmp (n+1))) ((res n).mapIso (cmp n))
    (canonicalQuotientIso_naturality p f N n h₁ h₀ hi)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
