module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.PDChartTower
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartSmoothStep

/-! Descent of the finite PD diagram to the tower of linear models. -/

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
local instance chartModelTowerFact : Fact p.val.Prime := ⟨p.property⟩
variable [Smooth f]

local notation:max "q" m:arg => RingHom.comp (red m) ρ
local notation:max "l" m:arg => Spec.map (CommRingCat.ofHom (q m))
local notation:max "g" m:arg => pullback.fst f (l m)
local notation:max "h" m:arg => pullback.snd f (l m)
local notation:max "r" m:arg => chartOpens f (g m)

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] openLimits
local notation "γ" => crystallineBasePowers p N
local notation:max "Tk" k:arg => Situation07MW.crystallineThickening (canonicalLifting p f N k)
local notation:max "e" k:arg => Iso.commRingCatIsoToRingEquiv
  (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (R (k+1)))))
local notation:max "res" k:arg => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (red (k+1)))
local notation:max "stage" k:arg => overBase (red (k+1)) (RingEquiv.toRingHom (e k))

/-- The tower on derived sections of the explicit linear models. -/
@[expose] def modelTower : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  letI := crystallineBaseAlgebra p N
  Functor.ofOpSequence (X := fun k => (stage k).obj (modelSections (Tk k)))
    (modelTransition p γ ρ f)

/-- Passage from an affine chart cover to the ambient smooth lifting
commutes with every reduction in the tower. -/
def ambientChartTowerIso : ambientChartTower p f N ≅ modelTower p f N := by
  let := crystallineBaseAlgebra p N
  let cmp := fun k => (res k).mapIso
    (chartModelSectionsIso (Tk k) (r (k+1)) (e k)
      (chartOpens_filtered f N (g (k+1))) (chartOpen_affine f (q (k+1))))
  let α : ambientChartTower p f N ⟶ modelTower p f N :=
    NatTrans.ofOpSequence (fun k => (cmp k).hom) (fun k => by
      unfold ambientChartTower chartTower modelTower
      erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
      exact smoothModelDiagramStep_descent p γ ρ f k (r (k+1)) (r (k+1+1))
        (liftMap_chart p f (Nat.le_succ (k+1)))
        (chartOpens_filtered f N (g (k+1))) (chartOpens_filtered f N (g (k+1+1)))
        (chartOpen_affine f (q (k+1))) (chartOpen_affine f (q (k+1+1))))
  exact NatIso.ofComponents (fun k => cmp k.unop) (fun j => α.naturality j)

/-- The canonical reduction of PD cochains computes the reduction on the linear models. -/
def pdChartModelTowerIso : pdChartTower p f N ≅ modelTower p f N :=
  pdAmbientChartTowerIso p f N ≪≫ ambientChartTowerIso p f N

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
