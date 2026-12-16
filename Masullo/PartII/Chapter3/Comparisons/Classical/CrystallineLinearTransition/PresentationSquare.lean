module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ModelNatural
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Natural

/-!
Naturality of the comparison between the two linear presentations under
change of sites and reduction of the lifting.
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

private theorem threeSquares {C D : Type*} [Category* C] [Category* D] (R : D ⥤ C)
    {X Y Z W : C} {X' Y' Z' W' : D}
    (a : X ⟶ Y) (b : X' ⟶ Y') [IsIso a] [IsIso b]
    (c : X ⟶ Z) (d : X' ⟶ Z') (e : Z ⟶ W) (f : Z' ⟶ W')
    {x : X ⟶ R.obj X'} {y : Y ⟶ R.obj Y'} {z : Z ⟶ R.obj Z'} {w : W ⟶ R.obj W'}
    (hy : a ≫ y = x ≫ R.map b) (hz : c ≫ z = x ≫ R.map d) (hw : e ≫ w = z ≫ R.map f) :
    y ≫ R.map (inv b ≫ d ≫ f) = (inv a ≫ c ≫ e) ≫ w := by
  apply (cancel_epi a).mp
  rw [← Category.assoc, hy, Category.assoc, ← R.map_comp, IsIso.hom_inv_id_assoc,
    ← Category.assoc, IsIso.hom_inv_id_assoc, R.map_comp, ← Category.assoc, ← hz,
    Category.assoc, ← hw, Category.assoc]

section
variable {S : GlobalCrystallineSituation.{u}} (B : Situation07MW S)
local notation "A" => Situation07MW.crystallineThickening B
local notation "F" => crystallineΓ S
local notation "P" => restrictAmbient A
local notation "K" => Functor.obj (HomotopyCategory.Plus.quotient _)
  (complex (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)))
local notation "w" => push P (restrictSections A : F ⟶ P ⋙ ambientΓ A)
local notation "q" => HomotopyCategory.Plus.quotient _
local notation "P₀" => Functor.rightDerivedFunctorPlus F

/-- Compare the two derived ambient presentations via the restriction
isomorphisms on either side of the linear identification. -/
@[expose] def ambientPresentation (hs : ActionCompatible S) :
    ambientSections A ≅ modelSections A :=
  (@asIso _ _ _ _ ((w).app K) (smooth_push_isIso B)).symm ≪≫
    (P₀).mapIso (Plus.Qh.mapIso ((q).mapIso (presentation S hs))) ≪≫ modelRestrictionIso B

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)
  (A : Situation07MW S) (B : Situation07MW T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars (smallTopology S) r
local notation "U" => sitePull σ
local notation "sr" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars r)
local notation "L" => Situation07MW.crystallineThickening A
local notation "H" => Situation07MW.crystallineThickening B
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
variable [IsAffine T.S.scheme]

/-- The change-of-site map intertwines the two ambient presentations. -/
theorem ambientPresentation_natural
    (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj L) H)
    (ht : ActionCompatible T) (hs : ActionCompatible S) :
    descend σ L g (onComplex σ ht hs) ≫ (sr).map (ambientPresentation A hs).hom =
      (ambientPresentation B ht).hom ≫ descend σ L g (modelMap σ) := by
  have ha := smooth_push_isIso A
  have hb := smooth_push_isIso B
  have h : (mc U).map (presentation T ht).hom ≫ modelMap σ =
      onComplex σ ht hs ≫ (mc W).map (presentation S hs).hom := by
    rw [onComplex, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  exact @threeSquares _ _ _ _ (sr) _ _ _ _ _ _ _ _ _ _ hb ha _ _ _ _ _ _ _ _
    (siteMap_restriction σ L g (onComplex σ ht hs))
    (siteMap_natural σ _ _ _ _ h)
    (siteMap_restriction σ L g (modelMap σ))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
