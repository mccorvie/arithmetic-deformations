module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLiftSite.Geometry
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLiftSite.Forget
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.SmoothLiftingCrisDeRhamIso07MW
import StacksFrontier.RingTheory.Dualizing.DerivedHomBaseChange.Conservative

/-!
ADIV v1 §5.3, pp. 30–31 and Complete II.3.8.2, pp. 207–208.
Finite crystalline sections of the ordinary fibre via the global smooth lift.
The smooth lifting comparison here takes values in the derived category of abelian groups.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory AlgebraicGeometry Crystalline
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

section Comparison

variable {U : GlobalCrystallineSituation.{u}} (L : Situation07MW U)

local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf U)

/-- Derived global sections on the smooth lift of the ambient PD de Rham
complex of the structure crystal, as in Stacks 07LP. -/
@[expose] def structureDeRham : Plus AddCommGrpCat.{u+1} :=
  (CrystallineThickening.derivedAmbientGlobalSectionsFunctor L.crystallineThickening).obj
    (Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj
      ((crystalDeRhamSheafData hO).ambientComplexPlus L.crystallineThickening)))

/-- Stacks 07MW for the unit crystal. The forward arrow is the canonical
restriction and de Rham comparison of Stacks 07LP in D⁺(Ab). -/
@[expose] def structureIso :
    (derivedGlobalSections U).obj (abelianSheaf (SheafOfModules.unit (structureSheaf U))) ≅
      structureDeRham L :=
  @asIso _ _ _ _ (crystallineToAmbientDeRham hO L.crystallineThickening)
    (L.isIso_crystallineToAmbientDeRham hO)

/-- The chosen isomorphism uses the actual Stacks comparison map. -/
theorem structureIso_hom :
    (structureIso L).hom = crystallineToAmbientDeRham hO L.crystallineThickening :=
  rfl

end Comparison

section Finite

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance comparisonLiftFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n

/-- At each positive precision the crystalline sections of the structure
sheaf on the finite site are computed on the smooth base change of X. -/
def finiteStructureIso (n : ℕ) :
    (derivedGlobalSections (T n)).obj
      (abelianSheaf (SheafOfModules.unit (structureSheaf (T n)))) ≅
        structureDeRham (smoothLifting p γ ρ f n) :=
  structureIso (smoothLifting p γ ρ f n)

/-- The finite term with its original quotient-ring coefficients, after
forgetting scalars. The right side is the image of the 07MW complex in D(Ab). -/
def quotientLevelDeRham (n : ℕ) :
    (forget₂ (ModuleCat.{u+1} (D ⧸ P ^ (n+1))) AddCommGrpCat).mapDerivedCategory.obj
        (quotientLevel p γ fibre n) ≅
      Plus.ι.obj (structureDeRham (smoothLifting p γ ρ f n)) :=
  quotientLevelForget p γ fibre n ≪≫ Plus.ι.mapIso (finiteStructureIso p γ ρ f n)

/-- The level used in the Milnor triangle gives the same abelian complex.
The comparison passes through the actual restriction of scalars isomorphism. -/
def levelDeRham (n : ℕ) :
    (forget₂ (ModuleCat.{u+1} D) AddCommGrpCat).mapDerivedCategory.obj (level p γ fibre n) ≅
      Plus.ι.obj (structureDeRham (smoothLifting p γ ρ f n)) :=
  (forget₂ (ModuleCat.{u+1} D) AddCommGrpCat).mapDerivedCategory.mapIso (levelIso p γ fibre n) ≪≫
    forgetRestriction (Ideal.Quotient.mk (P ^ (n+1))) (quotientLevel p γ fibre n) ≪≫
    quotientLevelDeRham p γ ρ f n

end Finite

section Canonical

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local instance canonicalLiftFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalization G)

local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => CompletedBase G p ⧸ IB
local notation "P" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "γ" => crystallineBasePowers p N

/-- Paper: Complete §II.3.8.2 and §6.1, p. 33. The global smooth lift over S/pⁿ⁺¹
for S = B/IB with its canonical divided powers. The underlying Xₖ is the
ordinary fibre using the completion map A₀ → S followed by reduction. -/
@[expose] def canonicalLifting (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    Situation07MW (finiteSite p γ fibre n) :=
  letI := crystallineBaseAlgebra p N
  smoothLifting p γ ρ f n

/-- Paper: Complete §II.3.8.2. The forgotten finite term of the canonical
crystalline tower is computed by the structure-crystal de Rham complex
on the global lift. This is an isomorphism in D(Ab). -/
def canonicalQuotientLevelDeRham (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    (forget₂ (ModuleCat.{u+1} (S ⧸ P ^ (n+1))) AddCommGrpCat).mapDerivedCategory.obj
        (quotientLevel p γ fibre n) ≅
      Plus.ι.obj (structureDeRham (canonicalLifting p f N n)) :=
  letI := crystallineBaseAlgebra p N
  quotientLevelDeRham p γ ρ f n

end Canonical

end Masullo.ADIV.PrimeComparison.CrystallineTower
