module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Resolution
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Restriction

/-!
Sections of the ambient de Rham complex. We use the restriction presentation
of the complex on the ambient Zariski site. On forgetting, 07IZ identifies
this presentation with the ambient PD forms used in 07LP.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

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


variable {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
  (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
    (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "V" => underlying A (smallTopology S)
local notation "W" => Functor.mapDerivedCategoryPlus (ab A)
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "K" => Functor.obj (HomotopyCategory.Plus.quotient _) (complex hO)
local notation "C" => crystalDeRhamSheafData hO
local notation "K'" => Functor.obj (HomotopyCategory.Plus.quotient _)
  (CrystalDeRhamSheafData.complexPlus C)
local notation "RG" => derivedGlobalSectionsFunctor S
local notation "RH" => CrystallineThickening.derivedAmbientGlobalSectionsFunctor B
local notation "RR" => CrystallineThickening.derivedAmbientRestriction B
local notation "η" => CrystallineThickening.derivedGlobalSectionsToAmbient B
local notation "e" => CrystallineThickening.derivedAmbientRestrictionFactorsh B
local notation "P" => restrictAmbient B
local notation "L" => ambientΓ B
local notation "k" => Functor.obj (Functor.mapHomotopyCategoryPlus V) K
local notation "pK" => Functor.obj (Functor.mapHomotopyCategoryPlus P) K

/-- The base-linear model on the ambient site, obtained by restricting the
linear crystal complex to the opens of the chosen thickening. -/
@[expose] def ambientComplex : CochainComplex.Plus
    (Sheaf (Opens.grothendieckTopology B.obj.thickening.target.scheme) (ModuleCat.{u+1} A)) :=
  (P).mapCochainComplexPlus.obj (complex hO)

/-- Already on complexes of sheaves, forgetting the base action on this
presentation gives the ambient PD forms with their 07LP differential. -/
def ambientComplexForget :
    (underlying A (Opens.grothendieckTopology B.obj.thickening.target.scheme)).mapCochainComplexPlus.obj
        (ambientComplex B) ≅ (C).ambientComplexPlus B :=
  (CrystallineThickening.abelianAmbientRestriction B).mapCochainComplexPlus.mapIso
    (complexForget hO) ≪≫ ObjectProperty.isoMk _ ((C).restrictComplexIso B)

/-- Derived global sections on the ambient scheme with their base action. -/
@[expose] def ambientSections : Plus (ModuleCat.{u+1} A) :=
  (L).rightDerivedFunctorPlus.obj
    (Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (ambientComplex B)))

/-- The abelian realization of the module-valued ambient sections. The
last factor is the identification with the ambient PD differential forms. -/
def targetForget :
    (W).obj (ambientSections B) ≅ (RH).obj (Plus.Qh.obj
      ((HomotopyCategory.Plus.quotient _).obj ((C).ambientComplexPlus B))) :=
  (forgetAmbient B).app pK ≪≫ (RH).mapIso
    (((e).app k).symm ≪≫ (RR).mapIso (resolutionForget S) ≪≫
      (C).derivedRestrictComplexIso B)

/-- The identification on sections comes from the preceding isomorphism of
complexes of sheaves. The localization factors in the 07LP formula cancel. -/
theorem targetForget_hom :
    (targetForget B).hom = (forgetAmbient B).hom.app pK ≫
      (RH).map (Plus.Qh.map
        ((HomotopyCategory.Plus.quotient _).map (ambientComplexForget B).hom)) := by
  let R := CrystallineThickening.abelianAmbientRestriction B
  let a := (HomotopyCategory.Plus.quotient _).map (complexForget hO).hom
  let j : R.mapCochainComplexPlus.obj (C).complexPlus ≅ (C).ambientComplexPlus B :=
    ObjectProperty.isoMk _ ((C).restrictComplexIso B)
  let b := (HomotopyCategory.Plus.quotient _).map j.hom
  have hb : ((C).derivedRestrictComplexIso B).hom =
      (e).hom.app K' ≫ Plus.Qh.map b := by
    refine congrArg ((e).hom.app K' ≫ ·) (congrArg Plus.Qh.map ?_)
    refine ObjectProperty.hom_ext _ ?_
    exact Category.id_comp _
  have hn := (e).inv.naturality a
  dsimp only [Functor.comp_map] at hn
  change (forgetAmbient B).hom.app pK ≫ (RH).map
    ((e).inv.app k ≫ (RR).map (Plus.Qh.map a) ≫ ((C).derivedRestrictComplexIso B).hom) = _
  erw [hb, ← Category.assoc ((e).inv.app k), ← hn, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← Functor.map_comp]
  refine congrArg ((forgetAmbient B).hom.app pK ≫ ·) (congrArg (RH).map (congrArg Plus.Qh.map ?_))
  change (HomotopyCategory.Plus.quotient _).map
      (R.mapCochainComplexPlus.map (complexForget hO).hom) ≫
      (HomotopyCategory.Plus.quotient _).map j.hom = _
  erw [← Functor.map_comp]
  rfl

private theorem restriction_square :
    (W).map ((restriction B).app K) ≫ (targetForget B).hom =
      (sectionsForget S).hom ≫ (η).app (Plus.Qh.obj K') ≫
        (RH).map ((C).derivedRestrictComplexIso B).hom := by
  have hn := CrystallineThickening.derivedGlobalSectionsToAmbient_naturality B
    (resolutionForget S).hom
  change (W).map ((restriction B).app K) ≫ (forgetAmbient B).hom.app pK ≫
      (RH).map ((e).inv.app k ≫ (RR).map (resolutionForget S).hom ≫
        ((C).derivedRestrictComplexIso B).hom) =
    ((forgetCris S).hom.app K ≫ (RG).map (resolutionForget S).hom) ≫ _
  erw [← Category.assoc, restriction_forget, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_app_assoc, Functor.map_comp,
    Category.assoc, ← Category.assoc ((RG).map (resolutionForget S).hom), hn, Category.assoc]
  rfl

/-- The linear 07LP arrow for the structure crystal on any thickening.
Invert the crystalline projection and then restrict to the ambient site. -/
@[expose] def comparison : moduleULiftDerivedGlobalSections S O ⟶ ambientSections B :=
  (resolutionIso S).hom ≫ (restriction B).app K

/-- The linear map recovers the specific 07LP arrow under the comparisons
of the source and target. Neither identification uses 07MW. -/
theorem comparison_forget :
    (W).map (comparison B) ≫ (targetForget B).hom =
      (inputForget S).hom ≫ crystallineToAmbientDeRham hO B := by
  apply (cancel_epi ((W).map (resolutionIso S).inv)).1
  erw [← Category.assoc, ← Functor.map_comp, comparison, Iso.inv_hom_id_assoc,
    restriction_square, ← Category.assoc ((W).map (resolutionIso S).inv),
    resolutionIso_inv_forget]
  symm
  refine (Category.assoc (sectionsForget S).hom _ _).trans ?_
  exact congrArg ((sectionsForget S).hom ≫ ·)
    ((Category.assoc _ _ _).trans (truncation_comp_crystallineToAmbientDeRham hO B))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
