module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartPullMap
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartScalarMap
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Step

/-! Compatibility of the geometric chart transition with derived descent. -/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
universe u

attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)
    (A : CrystallineThickening S) {B : CrystallineThickening T}

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "A'" => Functor.obj j A
variable (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj A) B)
local notation "H" => Homeomorph.opensCongr (IsHomeomorph.homeomorph
  g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
open CrystallineThickening
local notation:max "base" Z:arg => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S Z)))))) (op ⊤))
local notation:max "ho" Z:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf Z)
local notation:max "M" Z:arg => model (ho Z)
local notation:max "abF" Z:arg => underlying (base Z) (smallTopology Z)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
variable {C : Type u} [Preorder C]
    (s : C ⥤ A.obj.thickening.target.scheme.Opensᵒᵖ)
    (t : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
    (i : ∀ c, (s.obj c).unop ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ (t.obj c).unop)

local notation "F" => Equivalence.functor (OrderIso.equivalence H)
local notation "J" => onCharts t (base T)
local notation "K" => onCharts s (base T)
local notation "L" => onCharts s (base S)
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars r)

attribute [local instance] chartEnough chartAdd chartConst additiveMapΓ
local notation "R" => base T
local notation "D" => base S
local notation "Q₀" => HomotopyCategory.Plus.quotient _
local notation:max "rf" P:arg => Functor.rightDerivedFunctorPlus P
local notation:max "ambient" P:arg Q:arg => Functor.obj
  (Functor.mapCochainComplexPlus (restrictAmbient Q)) (M P)
local notation "X" => ambient T B
local notation "Y" => ambient S A
variable [IsAffine T.S.scheme]

/-- The ambient reduction under the derived global sections functor. -/
theorem descend_model_eq :
    descend σ A g (modelMap σ) =
      (push (pull g) (onSections g)).app ((Q₀).obj X) ≫
        (rf (ambientΓ (A'))).map (Plus.Qh.map ((Q₀).map (restrictedForms σ A g))) ≫
          (ambientScalars r A ((Q₀).obj Y)).hom := by
  erw [descend, reduceSections_eq, transferSections, restrictedForms, Category.assoc,
    ← Category.assoc _ _ (ambientScalars r A ((Q₀).obj Y)).hom,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem pasteDescent {E : Type*} [Category* E]
    {P H₁ O N L₀ M₀ : E} {a : P ⟶ H₁} {b : H₁ ⟶ O} {c : O ⟶ N}
    {j₀ : H₁ ⟶ L₀} {d : L₀ ⟶ N} {k : P ⟶ M₀} {e : M₀ ⟶ L₀}
    (h : b ≫ c = j₀ ≫ d) (h' : a ≫ j₀ = k ≫ e) :
    (a ≫ b) ≫ c = k ≫ e ≫ d := by
  rw [Category.assoc, h, ← Category.assoc, h', Category.assoc]

/-- Descent from the geometric transition over the actual base rings of the sites. -/
theorem restrictedDiagram_descent
    (hs : ∀ x : A.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (s.obj c).unop})
    (ht : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (t.obj c).unop}) :
    chartLimitStep r («Y» := (mc L).obj Y) (restrictedDiagram σ A g s t i) ≫
        (ModuleCat.restrictScalars r).mapDerivedCategory.map
          (Plus.ι.map ((chartMap s D hs).app ((Q₀).obj Y))) =
      Plus.ι.map ((chartMap t R ht).app ((Q₀).obj X)) ≫
        Plus.ι.map (descend σ A g (modelMap σ)) := by
  let a := pullChartMap g s t (chartImage σ A g s t i) X
  let b := (mc K).map (restrictedForms σ A g)
  have h : restrictedDiagram σ A g s t i = a ≫ b := rfl
  have h₁ := chartMap_semilinear A s r hs (restrictedForms σ A g)
  have h₂ := pullChartMap_square g s t (chartImage σ A g s t i) hs ht X
  have hx : chartLimitStep r («Y» := (mc L).obj Y) (a ≫ b) =
      chartLimitMap a ≫ chartLimitStep r («Y» := (mc L).obj Y) b := by
    erw [chartLimitStep, chartLimitMap_comp, Category.assoc, chartLimitStep]
  erw [h, hx, descend_model_eq, Plus.ι.map_comp, Plus.ι.map_comp]
  exact pasteDescent h₁ h₂

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
