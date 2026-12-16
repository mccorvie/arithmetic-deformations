module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Model

/-!
Compare the two ambient calculations through crystalline cohomology.
The derived restriction is an isomorphism for the explicit model because
this is detected after forgetting, where the resolutions are isomorphic.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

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
local notation "K₁" => Functor.obj (HomotopyCategory.Plus.quotient _) (Model.complex hO)
local notation "η" => CrystallineThickening.derivedGlobalSectionsToAmbient B
local notation "P" => restrictAmbient B
local notation "L" => ambientΓ B

/-- Linear ambient resolution with the explicit action on sections. -/
@[expose] public def explicitComplex : CochainComplex.Plus
    (Sheaf (Opens.grothendieckTopology B.obj.thickening.target.scheme) (ModuleCat.{u+1} A)) :=
  (P).mapCochainComplexPlus.obj (Model.complex hO)

/-- Derived sections of the explicit presentation. -/
@[expose] public def explicitSections : Plus (ModuleCat.{u+1} A) :=
  (L).rightDerivedFunctorPlus.obj
    (Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (explicitComplex B)))

private theorem restrict_iff
    (M : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A))) :
    IsIso ((restriction B).app M) ↔
      IsIso ((η).app (Plus.Qh.obj ((V).mapHomotopyCategoryPlus.obj M))) := by
  let X := (V).mapHomotopyCategoryPlus.obj M
  let i := (forgetCris S).app M
  let j := (CrystallineThickening.derivedAmbientGlobalSectionsFunctor B).mapIso
    ((CrystallineThickening.derivedAmbientRestrictionFactorsh B).app X)
  let k := (forgetAmbient B).app ((P).mapHomotopyCategoryPlus.obj M)
  let f := (η).app (Plus.Qh.obj X)
  have hi : IsIso (i.hom ≫ f ≫ j.hom) ↔ IsIso f :=
    (isIso_comp_left_iff i.hom (f ≫ j.hom)).trans (isIso_comp_right_iff f j.hom)
  have hf : IsIso ((W).map ((restriction B).app M)) ↔ IsIso f :=
    (isIso_comp_right_iff _ k.hom).symm.trans
      ((iff_of_eq (congrArg IsIso (restriction_forget B M))).trans hi)
  exact ⟨fun h => hf.mp (by infer_instance), fun h => by
    have := hf.mpr h
    exact reflectIso _ this⟩

private theorem switch_object {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (a : F ⟶ G) {X Y : C} (u : X ≅ Y) (ha : IsIso (a.app X)) :
    IsIso (a.app Y) := by
  have : IsIso (F.map u.hom ≫ a.app Y) := by rw [a.naturality]; infer_instance
  exact IsIso.of_isIso_comp_left (F.map u.hom) _

variable (T : Situation07MW S)
local notation "Z" => Situation07MW.crystallineThickening T

private theorem original_restrict : IsIso ((restriction Z).app K) := by
  have : IsIso ((resolutionIso S).hom ≫ (restriction Z).app K) := comparison_isIso T
  exact IsIso.of_isIso_comp_left (resolutionIso S).hom _

private theorem model_restrict : IsIso ((restriction Z).app K₁) := by
  have h := (restrict_iff Z K).mp (original_restrict T)
  apply (restrict_iff Z K₁).mpr
  exact switch_object (CrystallineThickening.derivedGlobalSectionsToAmbient Z)
    (Plus.Qh.mapIso ((HomotopyCategory.Plus.quotient _).mapIso
      (complexForget hO ≪≫ (Model.complexForget hO).symm))) h

/-- On a smooth lift the ambient derived sections for the canonical
linear comparison agree with those of the explicit resolution. -/
public def transportIso : ambientSections Z ≅ explicitSections Z :=
  (@asIso _ _ _ _ ((restriction Z).app K) (original_restrict T)).symm ≪≫
    Model.sectionsIso S ≪≫ @asIso _ _ _ _ ((restriction Z).app K₁) (model_restrict T)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
