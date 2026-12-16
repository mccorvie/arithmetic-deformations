module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.RestrictedDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartReduction

/-! Restriction to charts on the actual complexes. -/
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

variable {T : GlobalCrystallineSituation.{u}} {A B : CrystallineThickening T}

variable (g : Reduction A B)
local notation "H" => Homeomorph.opensCongr (IsHomeomorph.homeomorph
  g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
open CrystallineThickening
local notation:max "base" Z:arg => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S Z)))))) (op ⊤))
variable {C : Type u} [Preorder C]
    (s : C ⥤ A.obj.thickening.target.scheme.Opensᵒᵖ)
    (t : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)


local notation "F" => Equivalence.functor (OrderIso.equivalence H)
local notation "J" => onCharts t (base T)
local notation "K" => onCharts s (base T)
local notation "R" => base T
local notation "D" => Opens.grothendieckTopology B.obj.thickening.target.scheme
local notation "V" => underlying R D


attribute [local instance] chartEnough chartAdd chartConst additiveMapΓ
local notation:max "mh" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "rf" P:arg => Functor.rightDerivedFunctorPlus P

local notation:max "mc" P:arg => Functor.mapCochainComplexPlus P
local notation "Q₀" => HomotopyCategory.Plus.quotient _

/-- Restriction to corresponding chart opens at the cochain level. -/
@[expose] def pullChartMap (i : t ⟶ s ⋙ (F).op) (X : CochainComplex.Plus (Sheaf D (ModuleCat.{u+1} R))) :
    (mc J).obj X ⟶ (mc K).obj ((mc (pull g)).obj X) :=
  ObjectProperty.homMk (((pullCharts g s t i).mapHomologicalComplex (.up ℤ)).app X.obj)

/-- Derived square for the pullback part of the chart transition. -/
theorem pullChartMap_square (i : t ⟶ s ⋙ (F).op)
    (hs : ∀ x : A.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (s.obj c).unop})
    (ht : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (t.obj c).unop})
    (X : CochainComplex.Plus (Sheaf D (ModuleCat.{u+1} R))) :
    chartLimitMap (pullChartMap g s t i X) ≫
      Plus.ι.map ((chartMap s R hs).app ((Q₀).obj ((mc (pull g)).obj X))) =
      Plus.ι.map ((chartMap t R ht).app ((Q₀).obj X)) ≫
        Plus.ι.map ((push (pull g) (onSections g)).app ((Q₀).obj X)) := by
  have he := chartMap_pull g s t i hs ht ((Q₀).obj X)
  have e : (chartComparisonMap J K (pull g) (pullCharts g s t i)).app ((Q₀).obj X) =
      (Q₀).map (pullChartMap g s t i X) := by
    erw [chartComparisonMap, NatTrans.comp_app,
      (rfl : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (pull g ⋙ K))).inv.app
        ((Q₀).obj X) = 𝟙 _), Category.comp_id]
    rfl
  rw [e] at he
  exact (Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map he).trans (Plus.ι.map_comp _ _))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
