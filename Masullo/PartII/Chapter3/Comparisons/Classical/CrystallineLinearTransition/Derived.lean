module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Site
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Square

/-!
Deriving the base change square with linear coefficients.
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

private theorem paste {𝒜 : Type*} [Category* 𝒜]
    {X Y Z W V : 𝒜} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ W} {d : W ⟶ Z}
    {m : Z ⟶ V} {N : 𝒜} {f : Y ⟶ N} {g : N ⟶ V}
    (h : a ≫ b = c ≫ d) (k : f ≫ g = b ≫ m) :
    c ≫ d ≫ m = a ≫ f ≫ g := by rw [k, ← Category.assoc, ← h, Category.assoc]

open CrystallineThickening
variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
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
local notation "B" => Functor.obj j A
local notation "q" => HomotopyCategory.Plus.quotient _
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
local notation:max "RG" F:arg => Functor.rightDerivedFunctorPlus F
local notation "LB" => ambientΓ B
local notation "PB" => restrictAmbient B
local notation "PA" => ambientAt R A

local notation "FA" => siteΓ R S
local notation "F" => crystallineΓ T
local notation "pB" => push (PB) (restrictSections B : F ⟶ PB ⋙ LB)
local notation "pA" => push (PA) (restrictAt R A : FA ⟶ PA ⋙ LB)
local notation "pU" => push (U) (siteSections σ)
local notation "sr" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars r)
local notation "LA" => ambientΓ A
local notation "P₀" => restrictAmbient A

/-- The square of linear derived restrictions on an arbitrary complex. -/
theorem change_square (X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))) :
    (pU).app ((q).obj X) ≫ (pA).app ((q).obj ((mc U).obj X)) =
      (pB).app ((q).obj X) ≫
        (RG LB).map (Plus.Qh.map ((q).map (changeOnComplex σ A X))) :=
  @push_square _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F FA LB
    (additiveCris T) (additiveSiteΓ R) (additiveAmbient B) U PA PB
    (additiveSitePull σ) (additiveAmbientAt R A) (additiveRestrictAmbient B)
    (limitsSitePull σ) (colimitsSitePull σ) (limitsAmbientAt R A) (colimitsAmbientAt R A)
    (limitsRestrict B) (colimitsRestrict B) (siteSections σ) (restrictAt R A : FA ⟶ PA ⋙ LB)
    (baseRestriction σ A) (restrictSections B : F ⟶ PB ⋙ LB)
    (site_square σ A) ((q).obj X)

/-- The derived restriction square also incorporates any semilinear map
of complexes, in particular reduction of the PD forms. -/
theorem transfer_square {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (pB).app ((q).obj X) ≫ (RG LB).map (Plus.Qh.map ((q).map (transfer σ A φ))) =
      (pU).app ((q).obj X) ≫ (RG FA).map (Plus.Qh.map ((q).map φ)) ≫
        (pA).app ((q).obj ((mc W).obj Y)) := by
  have hn := (pA).naturality ((q).map φ)
  dsimp only [Functor.comp_map] at hn
  erw [transfer, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact paste (change_square σ A X) hn

variable {C : CrystallineThickening T}
  (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj A) C)
local notation "PC" => restrictAmbient C
local notation "LC" => ambientΓ C
local notation "pC" => push (PC) (restrictSections C : F ⟶ PC ⋙ LC)

/-- The geometric reduction on derived sections for any map of linear
sheaf complexes along the site inclusion. -/
@[expose] def descend {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (RG LC).obj (Plus.Qh.obj ((q).obj ((mc PC).obj X))) ⟶
      (sr).obj ((RG LA).obj (Plus.Qh.obj ((q).obj ((mc P₀).obj Y)))) :=
  reduceSections g X ≫ transferSections σ A φ

/-- Compatibility of the entire geometric transition with restriction,
in the higher base's derived category. On the right we first pull back
on the crystalline site, then evaluate on the lower ambient opens. -/
theorem descend_restriction {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (pC).app ((q).obj X) ≫ descend σ A g φ =
      (pU).app ((q).obj X) ≫ (RG FA).map (Plus.Qh.map ((q).map φ)) ≫
        (pA).app ((q).obj ((mc W).obj Y)) ≫
          (ambientScalars r A ((q).obj ((mc P₀).obj Y))).hom := by
  erw [descend, ← Category.assoc, reduceSections_restriction, transferSections, ← Category.assoc,
    transfer_square, Category.assoc, Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
