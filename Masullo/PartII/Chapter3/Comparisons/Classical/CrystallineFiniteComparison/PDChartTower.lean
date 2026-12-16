module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.PDAmbient
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartTower

/-! The comparison of the towers of derived chart sections. -/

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
local instance pdChartTowerFact : Fact p.val.Prime := ⟨p.property⟩
variable [Smooth f]

local notation:max "q" m:arg => RingHom.comp (red m) ρ
local notation:max "l" m:arg => Spec.map (CommRingCat.ofHom (q m))
local notation:max "g" m:arg => pullback.fst f (l m)
local notation:max "h" m:arg => pullback.snd f (l m)
local notation:max "r" m:arg => chartOpens f (g m)

attribute [local instance] HasDerivedCategory.standard

/-- The tower computed by resolving the simplex direction first. -/
@[expose] def pdChartTower : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  chartTower Iₚ (fun k => largeDiagram (simplexComplex.obj (PD (k+1))))
    (fun k => largeStep _ (simplexStep _ (pdReduction p f N (Nat.le_succ (k+1)))))

/-- The tower computed by the complexes on the smooth lifts, restricted to the affine charts. -/
@[expose] def ambientChartTower : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  chartTower Iₚ
    (fun k => modelAmbientDiagram (Situation07MW.crystallineThickening (canonicalLifting p f N k))
      (r (k+1)) (Iso.commRingCatIsoToRingEquiv
        (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (R (k+1)))))))
    (canonicalModelStep p f N)

/-- Paper: Complete II.3.8.2.1, p. 208. Compatibility at all precisions on
the towers of derived chart sections, over the completed base modulo the prism ideal. -/
def pdAmbientChartTowerIso : pdChartTower p f N ≅ ambientChartTower p f N :=
  chartTowerIso Iₚ _ _ _ _ (pdAmbientComparison p f N) (pdAmbientComparison_quasiIso p f N)
    (pdAmbientComparison_step p f N)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
