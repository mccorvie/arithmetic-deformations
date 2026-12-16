module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ModelIso
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.FiniteGeometric

/-!
Unconditional compatibility of restriction to smooth liftings with the
geometric transition on the explicit linear presentation.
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

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance modelGeometricFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n
local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "red" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "spec" k:arg => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation:max "stage" k:arg => overBase (red k) (spec k)
local notation "b" => baseStep p γ ρ f n
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))
local notation "σ" => step p γ ρ f n
local notation "g" => stepReduction p γ ρ f n
local notation "η" => baseStep_scalars p γ ρ f n
local notation "mv" => overBaseMap (red (n+1)) (spec (n+1)) (red n) (spec n) r η

/-- Transition of the explicit linear de Rham resolutions on the
crystalline sites, over the original ring. -/
def modelSiteTransition :
    (stage (n+1)).obj (modelSiteSections (T (n+1))) ⟶ (stage n).obj (modelSiteSections (T n)) :=
  mv (siteMap σ (stepMap p γ ρ f n))

/-- The square of restriction isomorphisms for the explicit linear
complexes commutes in D(D), with no single-level identification required. -/
theorem modelRestrictionIso_natural :
    modelSiteTransition p γ ρ f n ≫ (stage n).map (modelRestrictionIso (L n)).hom =
      (stage (n+1)).map (modelRestrictionIso (L (n+1))).hom ≫ modelTransition p γ ρ f n :=
  transport_square (stage (n+1)) (stage n) (ModuleCat.restrictScalars r).mapDerivedCategoryPlus
    (overBaseIso (red (n+1)) (spec (n+1)) (red n) (spec n) r η)
    (siteMap_restriction σ (L n).crystallineThickening g (stepMap p γ ρ f n)).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
