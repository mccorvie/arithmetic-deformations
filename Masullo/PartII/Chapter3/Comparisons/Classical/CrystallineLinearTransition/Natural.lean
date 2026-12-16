module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Smooth
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Augment

/-!
Naturality for the linear comparison defined by deriving the displayed
arrows on sheaf complexes. The two sites can have different base rings.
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

private theorem compose_square {C D : Type*} [Category* C] [Category* D] (R : D ⥤ C)
    {X Y Z : C} {X' Y' Z' : D} (a : X ⟶ Y) (b : X' ⟶ Y') [IsIso a] [IsIso b]
    (c : X ⟶ Z) (d : X' ⟶ Z') {x : X ⟶ R.obj X'} {y : Y ⟶ R.obj Y'} {z : Z ⟶ R.obj Z'}
    (hy : a ≫ y = x ≫ R.map b) (hz : c ≫ z = x ≫ R.map d) :
    y ≫ R.map (inv b ≫ d) = (inv a ≫ c) ≫ z := by
  apply (cancel_epi a).mp
  rw [← Category.assoc, hy, Category.assoc, ← R.map_comp, IsIso.hom_inv_id_assoc,
    ← Category.assoc, IsIso.hom_inv_id_assoc, hz]

section
variable (S : GlobalCrystallineSituation.{u})

/-- Derived sections of the imported linear complex concentrated at zero. -/
@[expose] def singleSections : Plus (ModuleCat.{u+1} Γ(S.S.scheme, ⊤)) :=
  (crystallineΓ S).rightDerivedFunctorPlus.obj (Plus.Qh.obj
    ((HomotopyCategory.Plus.quotient _).obj (single (SheafOfModules.unit (structureSheaf S)))))
end

section
variable {S : GlobalCrystallineSituation.{u}} (B : Situation07MW S)
local notation "A" => Situation07MW.crystallineThickening B
local notation "F" => crystallineΓ S
local notation "P" => restrictAmbient A
local notation "K" => Functor.obj (HomotopyCategory.Plus.quotient _)
  (complex (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)))
local notation "w" => push P (restrictSections A : F ⟶ P ⋙ ambientΓ A)

/-- Smooth comparison on the actual linear complexes, using the derived
images of the projection to degree zero and restriction to the lifting. -/
@[expose] def geometricIso : singleSections S ≅ ambientSections A :=
  (@asIso _ _ _ _ (projectSections S) (projectSections_isIso S)).symm ≪≫
    @asIso _ _ _ _ ((w).app K) (smooth_push_isIso B)

/-- Identification with the existing comparison under the two single-site
formulas, without imposing any compatibility between levels. -/
theorem comparison_geometricIso (hp : ProjectionFormula S) (hr : RestrictionUnit A) :
    comparison A =
      (sourceIso S (SheafOfModules.unit (structureSheaf S))).hom ≫ (geometricIso B).hom := by
  have h : augmentation S = projectSections S := hp
  have := projectSections_isIso S
  have hi : inv (augmentation S) = inv (projectSections S) := by
    apply (cancel_epi (augmentation S)).mp
    rw [IsIso.hom_inv_id, h, IsIso.hom_inv_id]
  change ((sourceIso S _).hom ≫ inv (augmentation S)) ≫ (restriction A).app K =
    (sourceIso S _).hom ≫ inv (projectSections S) ≫ (w).app K
  rw [hi, restriction_eq A hr, Category.assoc]
  rfl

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

/-- The geometric comparisons commute with change of sites, lifting
and base module structure, for every map of the linear de Rham complexes.
This equality holds in the derived category over the higher base. -/
theorem geometricIso_natural
    (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj L) H)
    (φ : (U).mapCochainComplexPlus.obj (complex hO') ⟶
      (W).mapCochainComplexPlus.obj (complex hO)) :
    siteMap σ (coefficientMap σ φ) ≫ (sr).map (geometricIso A).hom =
      (geometricIso B).hom ≫ descend σ L g φ := by
  have := projectSections_isIso S
  have := projectSections_isIso T
  exact compose_square (sr) (projectSections T) (projectSections S) _ _
    (siteMap_projection σ φ) (siteMap_restriction σ L g φ)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
