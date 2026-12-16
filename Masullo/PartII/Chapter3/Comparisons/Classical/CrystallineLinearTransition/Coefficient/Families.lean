module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Site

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
local notation "V" => underlying R J
local notation "VK" => underlying R K

/-- Evaluation detects compatibility of linear sections with a change
of site and a map of the coefficient sheaves. -/
theorem families_section {E : ModuleSheaf T} {H : ModuleSheaf S}
    (α : (U).obj ((C).obj E) ⟶ (W).obj ((C₀).obj H))
    (m : (baseModuleGlobalSections T).obj E ⟶ (M).obj ((baseModuleGlobalSections S).obj H))
    (hm : ∀ x : E.sections, ∀ X : CrystallineThickening S,
      (ab R).map (α.hom.app (op X)) (x.eval (op ((j).obj X))) = (m.hom x).val (op X)) :
    (coefficientSectionsIso T).hom.app E ≫ (siteSections σ).app ((C).obj E) ≫
      (FA).map α ≫ (scalarIso J r (globalSections S)).hom.app ((C₀).obj H) =
        m ≫ (M).map ((coefficientSectionsIso S).hom.app H) := by
  apply (ab R).map_injective
  apply (Sheaf.isLimitConeΓ ((toAbelianSheaf S).obj H)).hom_ext
  intro X
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  let t := (coefficientSectionsIso T).hom.app E x
  let z := (siteSections σ).app ((C).obj E) t
  have hn := ConcreteCategory.congr_hom (Sheaf.ΓRes_naturality ((V).map α) X) z
  have hs := ConcreteCategory.congr_hom (siteSections_eval σ X.unop ((C).obj E)) t
  have h₁ : Sheaf.ΓRes ((V).obj ((U).obj ((C).obj E))) X z = x.eval (op ((j).obj X.unop)) :=
    hs.trans (sectionsIso_eval T E _ x)
  exact hn.trans ((congrArg ((ab R).map (α.hom.app X)) h₁).trans
    ((hm x X.unop).trans (sectionsIso_eval S H X (m.hom x)).symm))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
