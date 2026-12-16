module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.SiteMap
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Level
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Families

/-! Computation of the semilinear site map on units of derived sections. -/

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

open CrystallineThickening
variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S T)))))) (op ⊤))
local notation "D" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r
local notation "U" => sitePull σ
variable (A : CrystallineThickening S)
local notation "q" => HomotopyCategory.Plus.quotient _
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
local notation:max "RG" F:arg => Functor.rightDerivedFunctorPlus F

local notation "FA" => siteΓ R S
local notation "F" => crystallineΓ T
local notation "sr" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars r)
local notation "G" => crystallineΓ S

local notation "M" => ModuleCat.restrictScalars r
local notation:max "mh" H:arg => Functor.mapHomotopyCategoryPlus H
local notation:max "on" H:arg => Functor.mapHomologicalComplex H (ComplexShape.up ℤ)

local notation "C" => coefficients T
local notation "C₀" => coefficients S
local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation:max "L" A:arg => baseModuleGlobalSections A

variable (E : SheafOfModules.{u} (structureSheaf T))
  (H : SheafOfModules.{u} (structureSheaf S))
  (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (ModuleSheaf T) 0).obj
    ((moduleULift T).obj E)))
  (I₀ : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (ModuleSheaf S) 0).obj
    ((moduleULift S).obj H)))
local notation "X₁" => (ObjectProperty.FullSubcategory.mk I.cocomplex I.boundedBelow :
  CochainComplex.Plus (ModuleSheaf T))
local notation "X₀" => (ObjectProperty.FullSubcategory.mk I₀.cocomplex I₀.boundedBelow :
  CochainComplex.Plus (ModuleSheaf S))
local notation "A₁" => Functor.obj (mc C) X₁
local notation "A₀" => Functor.obj (mc C₀) X₀
local notation "s₁" => sectionsChain T E I
local notation "s₀" => sectionsChain S H I₀
local notation "l" => DerivedCategory.Q
local notation "Y₁" => Functor.obj (mc (L T)) X₁
local notation "Y₀" => Functor.obj (mc (L S)) X₀

/-- Evaluating in each degree gives the square on the actual, unbounded
derived category of base modules. -/
theorem familiesUnit_change (φ : (mc U).obj A₁ ⟶ (mc W).obj A₀)
    (m : (on (L T)).obj I.cocomplex ⟶ (on M).obj ((on (L S)).obj I₀.cocomplex))
    (hm : ∀ i : ℤ, ∀ x : (I.cocomplex.X i).sections, ∀ X : CrystallineThickening S,
      (ab R).map ((φ.hom.f i).hom.app (op X)) (x.eval (op ((j).obj X))) =
        ((m.f i).hom x).val (op X)) :
    familiesUnit T E I ≫ Plus.ι.map (siteMap σ φ) =
      (l).map m ≫ (M).mapDerivedCategoryFactors.inv.app ((on (L S)).obj I₀.cocomplex) ≫
        (M).mapDerivedCategory.map (familiesUnit S H I₀) := by
  let z : Y₁ ⟶ (mc M).obj Y₀ := ObjectProperty.homMk m
  have hc : s₁ ≫ siteChain σ φ = z ≫
      (mc M).map s₀ := by
    refine ObjectProperty.hom_ext _ (HomologicalComplex.Hom.ext (funext fun i => ?_))
    exact families_section σ (E := I.cocomplex.X i) (H := I₀.cocomplex.X i)
      (φ.hom.f i) (m.f i) (hm i)
  erw [familiesUnit_localization, familiesUnit_localization]
  refine Coefficient.unit_square M Y₁ Y₀ m ((q).map s₁) ((q).map s₀)
    ((F).rightDerivedFunctorPlusUnith.app ((q).obj A₁))
    ((G).rightDerivedFunctorPlusUnith.app ((q).obj A₀)) (siteMap σ φ) ?_
  erw [siteMap_unit, ← Category.assoc, ← Plus.Qh.map_comp, ← Functor.map_comp, hc,
    Functor.map_comp (q), Plus.Qh.map_comp, Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
