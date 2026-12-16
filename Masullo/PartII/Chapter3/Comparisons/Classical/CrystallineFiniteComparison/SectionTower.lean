module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.PresentationTower
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ProductTower
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits

/-! The tower of PD quotient sections computes crystalline cohomology. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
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

open Crystalline.GlobalCrystallineSituation.SmallSite
local instance pdSectionTowerFact : Fact p.val.Prime := ⟨p.property⟩
variable [Smooth f]

attribute [local instance] HasDerivedCategory.standard
local notation "Index" => DiagonalChart f × SimplexCategory
local notation:max "r" k:arg => ModuleCat.restrictScalars (red (k+1))

private def baseResolution (n : ℕ) : InjectiveResolution (PD (n+1) ⋙ r n) :=
  letI := CoefficientReduction.diagram_injectives Index S
  InjectiveResolution.of _

/-- The section maps induced on product diagrams by reduction of PD
envelopes agree with the transitions on simplex cochains, at all precisions. -/
def pdSectionChartIso (K : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    pdSectionTower p f N K ≅ pdChartTower p f N := by
  let I := baseResolution p f N
  let cmp := fun n => productBaseIso (red (n+1)) (I n) (K n)
  let α : pdSectionTower p f N K ⟶ pdChartTower p f N :=
    NatTrans.ofOpSequence (fun n => (cmp n).hom) (fun n => by
      unfold pdSectionTower pdChartTower chartTower
      erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
      exact productBaseIso_step (red (n+1+1)) (Ideal.Quotient.factorPow Iₚ (Nat.le_succ (n+1)))
        (I (n+1)) (I n) (K (n+1)) (K n) (pdReduction p f N (Nat.le_succ (n+1))))
  exact NatIso.ofComponents (fun n => cmp n.unop) (fun i => α.naturality i)

local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The tower of ordinary PD
sections is canonically identified up to isomorphism with the finite crystalline tower. -/
def pdSectionCrystallineIso (K : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    letI := crystallineBaseAlgebra p N
    pdSectionTower p f N K ≅ tower p γ fibre := by
  let := crystallineBaseAlgebra p N
  exact pdSectionChartIso p f N K ≪≫ (crystallineChartTowerIso p f N).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
