module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Tower
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartModelTower
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.PresentationSequence

/-! The tower of PD chart sections computes crystalline sections. -/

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

open CategoryTheory.Pretriangulated
attribute [local instance] products HasExt.standard
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local instance modelTowerPrime : Fact p.val.Prime := ⟨p.property⟩
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalization G) (n : ℕ)

local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => CompletedBase G p ⧸ IB
local notation "P" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "γ" => crystallineBasePowers p N

open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

/-- The presentation isomorphism on the tower of canonical lifts. -/
def deRhamModelTowerIso : deRhamTower p f N ≅ modelTower p f N := by
  let := crystallineBaseAlgebra p N
  exact deRhamSequenceIso p γ ρ f

/-- Paper: Complete II.3.8.2.1, p. 208. The crystalline tower is naturally
isomorphic to the derived sections of the PD chart diagrams. -/
def crystallineChartTowerIso :
    letI := crystallineBaseAlgebra p N
    tower p γ fibre ≅ pdChartTower p f N := by
  let := crystallineBaseAlgebra p N
  exact canonicalTowerIso p f N ≪≫ deRhamModelTowerIso p f N ≪≫ (pdChartModelTowerIso p f N).symm

/-- Crystalline sections are a derived inverse limit of the tower obtained
by first passing to the simplex cochains on each PD chart. -/
theorem crystallineSections_pdChartTower :
    letI := crystallineBaseAlgebra p N
    IsDerivedLimit (pdChartTower p f N) (crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  let := crystallineBaseAlgebra p N
  obtain ⟨δ, hδ⟩ := milnor_of_towerIso (transition p γ fibre) (leg p γ fibre)
    (crystallineChartTowerIso p f N) (milnor p γ fibre)
  exact ⟨_, δ, hδ⟩

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
