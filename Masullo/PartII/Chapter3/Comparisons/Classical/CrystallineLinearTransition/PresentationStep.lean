module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.PresentationSquare

/-!
Identification of the de Rham transition with the reduction of the
explicit linear presentation over the original ring.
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
local instance ambientPresentationFact : Fact p.val.Prime := ⟨p.property⟩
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

/-- Compatibility with the de Rham transition after restriction of scalars
from the two quotient rings to the original base. -/
theorem ambientPresentation_step
    (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    deRhamTransition p γ ρ f n h₁ h₀ ≫ (stage n).map (ambientPresentation (L n) h₀).hom =
      (stage (n+1)).map (ambientPresentation (L (n+1)) h₁).hom ≫ modelTransition p γ ρ f n :=
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  transport_square (stage (n+1)) (stage n) (ModuleCat.restrictScalars r).mapDerivedCategoryPlus
    (overBaseIso (red (n+1)) (spec (n+1)) (red n) (spec n) r η)
    (ambientPresentation_natural σ (L n) (L (n+1)) g h₁ h₀)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
