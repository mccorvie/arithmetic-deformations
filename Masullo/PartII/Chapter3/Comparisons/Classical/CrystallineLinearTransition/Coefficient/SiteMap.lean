module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Geometric
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.UnitSquare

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

section

variable {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian E]
  {F : A ⥤ E} [F.Additive] {G : B ⥤ D} [G.Additive] {P : C ⥤ E} [P.Additive]
  {U : A ⥤ C} [U.Additive] {W : B ⥤ C} [W.Additive] {M : D ⥤ E} [M.Additive]
  (t : F ⟶ U ⋙ P) (s : W ⋙ P ≅ G ⋙ M)
  {X : CochainComplex.Plus A} {Y : CochainComplex.Plus B}
  (φ : U.mapCochainComplexPlus.obj X ⟶ W.mapCochainComplexPlus.obj Y)

local notation "q" => HomotopyCategory.Plus.quotient _

/-- Compose change of site, the termwise map of coefficients, and scalar change. -/
@[expose] def sectionChain :
    F.mapCochainComplexPlus.obj X ⟶ M.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj Y) :=
  ObjectProperty.homMk ((t.mapHomologicalComplex _).app X.obj ≫
    (P.mapHomologicalComplex _).map φ.hom ≫ (s.hom.mapHomologicalComplex _).app Y.obj)

/-- The image of this chain map in the bounded-below homotopy category. -/
theorem sectionChain_map :
    (Functor.mapHomotopyCategoryPlusNatTrans t).app ((q).obj X) ≫
      P.mapHomotopyCategoryPlus.map ((q).map φ) ≫
        (Functor.mapHomotopyCategoryPlusNatIso s).hom.app ((q).obj Y) =
      (q).map (sectionChain t s φ) := by
  apply ObjectProperty.hom_ext
  change _ = (HomotopyCategory.quotient _ _).map ((t.mapHomologicalComplex _).app X.obj ≫
    (P.mapHomologicalComplex _).map φ.hom ≫ (s.hom.mapHomologicalComplex _).app Y.obj)
  rw [Functor.map_comp, Functor.map_comp]
  rfl

end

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
local notation "pU" => push (U) (siteSections σ)
local notation "sr" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars r)
local notation "G" => crystallineΓ S

local notation "M" => ModuleCat.restrictScalars r
local notation:max "mh" H:arg => Functor.mapHomotopyCategoryPlus H
local notation:max "on" H:arg => Functor.mapHomologicalComplex H (ComplexShape.up ℤ)
local notation:max "un" H:arg => Functor.rightDerivedFunctorPlusUnith H

/-- Termwise action of change of site and of a coefficient map on sections. -/
@[expose] def siteChain {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (mc F).obj X ⟶ (mc M).obj ((mc G).obj Y) :=
  sectionChain («F» := F) («G» := G) («P» := FA) («M» := M) («U» := U) («W» := W)
    (siteSections σ) (scalarIso J r (globalSections S)) φ

/-- The semilinear map on derived sections agrees with the termwise map
on the derived unit. -/
theorem siteMap_unit {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (un F).app ((q).obj X) ≫ siteMap σ φ =
      Plus.Qh.map ((q).map (siteChain σ φ)) ≫
        (M).mapDerivedCategoryPlusFactorsh.inv.app ((mh G).obj ((q).obj Y)) ≫
          (sr).map ((un G).app ((q).obj Y)) := by
  have hc := sectionChain_map («F» := F) («G» := G) («P» := FA) («M» := M) («U» := U) («W» := W)
    (siteSections σ) (scalarIso J r (globalSections S)) φ
  erw [siteChain, ← hc, Plus.Qh.map_comp, Plus.Qh.map_comp, Category.assoc,
    siteMap, push_map_unit, siteScalars_unit r ((q).obj Y)]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
