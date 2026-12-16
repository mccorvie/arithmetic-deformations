module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Comparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Geometric

/-!
Naturality of the linear smooth comparison reduces to a square on
the single complexes. The other inputs describe individual definitions
whose bodies are hidden by the exporting modules.
-/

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

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "J" => smallTopology S
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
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

local notation "sr" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars r)

local notation "c" => complex hO
local notation "c'" => complex hO'
local notation "Y" => Functor.obj q c
local notation "Y'" => Functor.obj q c'
local notation "s" => sourceIso S O
local notation "s'" => sourceIso T O'

/-- The degree-zero square on linear derived sections, using the formula
for the existing augmentation at each end. -/
theorem siteMap_augmentation (φ : (mc U).obj (c') ⟶ (mc W).obj (c))
    (ht : ProjectionFormula T) (hs : ProjectionFormula S) :
    augmentation T ≫ siteMap σ (coefficientMap σ φ) =
      siteMap σ φ ≫ (sr).map (augmentation S) := by
  unfold ProjectionFormula at ht hs
  rw [ht, hs]
  exact siteMap_projection σ φ

variable {C : CrystallineThickening T}
  (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj A) C)

/-- Compatibility of the derived change of lifting with the original
restriction, given its unit formula on each of the two sites. -/
theorem comparison_restriction (φ : (mc U).obj (c') ⟶ (mc W).obj (c))
    (ht : RestrictionUnit C) (hs : RestrictionUnit A) :
    (restriction C).app (Y') ≫ descend σ A g φ =
      siteMap σ φ ≫ (sr).map ((restriction A).app (Y)) := by
  rw [restriction_eq C ht, restriction_eq A hs]
  exact siteMap_restriction σ A g φ

/-- If a transition of crystalline inputs respects the identification on
coefficients, it respects the smooth comparison. No isomorphism of ambient
de Rham sections is used to define either transition. -/
theorem comparison_naturality {E : Type*} [Category* E]
    (H₁ : Plus (ModuleCat.{u+1} R) ⥤ E) (H₀ : Plus (ModuleCat.{u+1} D) ⥤ E)
    (z : sr ⋙ H₁ ≅ H₀)
    (φ : (mc U).obj (c') ⟶ (mc W).obj (c))
    (i : H₁.obj (moduleULiftDerivedGlobalSections T O') ⟶
      H₀.obj (moduleULiftDerivedGlobalSections S O))
    (pt : ProjectionFormula T) (ps : ProjectionFormula S)
    (rt : RestrictionUnit C) (rs : RestrictionUnit A)
    (input : i ≫ H₀.map (s).hom = H₁.map (s').hom ≫
      move H₁ H₀ (sr) z (siteMap σ (coefficientMap σ φ))) :
    i ≫ H₀.map (comparison A) =
      H₁.map (comparison C) ≫ move H₁ H₀ (sr) z (descend σ A g φ) :=
  comparison_square H₁ H₀ (sr) z (s').hom (s).hom (augmentation T) (augmentation S)
    ((restriction C).app (Y')) ((restriction A).app (Y))
    i (siteMap σ (coefficientMap σ φ)) (siteMap σ φ) (descend σ A g φ) input
    (siteMap_augmentation σ φ pt ps) (comparison_restriction σ A g φ rt rs)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
