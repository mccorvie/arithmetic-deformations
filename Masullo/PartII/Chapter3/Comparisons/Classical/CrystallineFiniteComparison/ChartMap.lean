module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartFamily
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.RestrictedDiagram

/-! Derived descent from the chart opens with the original base action. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear Linear.Transition
universe u
attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] composeModules sheafifyModules enoughModules
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (TopologicalSpace.Opens Y)ᵒᵖ)
  (R : Type u) [CommRing R]
local notation "J" => Opens.grothendieckTopology Y
local notation "U" => underlying R J
local notation "V" => onCharts r R

local instance additiveMapΓ : (Sheaf.Γ J AddCommGrpCat.{u+1}).Additive :=
  Stacks.Cohomology.GlobalSections.additive_Γ.{u+1,u,u} J

attribute [local instance] chartEnough chartConst chartAdd

/-- Restricting a linear injective sheaf to chart sections preserves injectivity. -/
theorem chartInjective (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (I : Sheaf J (ModuleCat.{u+1} R)) (h : Injective I) :
    Injective ((V).obj I) := onCharts_injective r I hf

/-- Descent from the chart opens with the original ring action. -/
@[expose] def chartMap (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop}) :
    (V).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙
        (lim («J» := C) (C := ModuleCat.{u+1} R)).rightDerivedFunctorPlus ⟶
      Plus.Qh ⋙ (sectionsOver.{u+1} («J» := J) R
        (Sheaf.Γ J AddCommGrpCat.{u+1})).rightDerivedFunctorPlus :=
  chartDescent _ _ _ (familyRestriction r R) (familyRestriction_isIso r R hf)
    (chartInjective r R hf)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
