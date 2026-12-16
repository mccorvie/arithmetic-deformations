module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Source

/-!
The degree-zero projection of the structure crystal becomes invertible
after applying derived crystalline sections with the base action.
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

variable (S : GlobalCrystallineSituation.{u})
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
  (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
    (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "V" => underlying A (smallTopology S)
local notation "Γc" => crystallineΓ S
local notation "W" => Functor.mapDerivedCategoryPlus (ab A)
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "K" => Functor.obj (HomotopyCategory.Plus.quotient _) (complex hO)
local notation "K₀" => Functor.obj (HomotopyCategory.Plus.quotient _) (single O)
local notation "C" => crystalDeRhamSheafData hO
local notation "K'" => Functor.obj (HomotopyCategory.Plus.quotient _)
  (CrystalDeRhamSheafData.complexPlus C)
local notation "K₀'" => Functor.obj (HomotopyCategory.Plus.quotient _)
  (sheafPlusComplex S (CrystalDeRhamSheafData.singleComplex (F := O)))
local notation "τ" => CategoryTheory.Functor.map (HomotopyCategory.Plus.quotient _) (truncation hO)
local notation "τ'" => CategoryTheory.Functor.map (HomotopyCategory.Plus.quotient _)
  (sheafPlusTruncation S (CrystalDeRhamSheafData.complex C)
    (CrystalDeRhamSheafData.singleComplex (F := O)) (CrystalDeRhamSheafData.truncation C))
local notation "RG" => derivedGlobalSectionsFunctor S
local notation "RF" => Functor.rightDerivedFunctorPlus Γc

/-- Forgetting the base action on the localized resolution. -/
@[expose] def resolutionForget : Plus.Qh.obj ((V).mapHomotopyCategoryPlus.obj K) ≅ Plus.Qh.obj K' :=
  Plus.Qh.mapIso ((HomotopyCategory.Plus.quotient _).mapIso (complexForget hO))

private def degreeZeroForget :
    Plus.Qh.obj ((V).mapHomotopyCategoryPlus.obj K₀) ≅ Plus.Qh.obj K₀' :=
  Plus.Qh.mapIso ((HomotopyCategory.Plus.quotient _).mapIso (singleForget O))

private theorem projection_square :
    Plus.Qh.map ((V).mapHomotopyCategoryPlus.map τ) ≫ (degreeZeroForget S).hom =
      (resolutionForget S).hom ≫ Plus.Qh.map τ' := by
  let Q := HomotopyCategory.Plus.quotient (Sheaf (smallTopology S) AddCommGrpCat.{u+1})
  have h := congrArg (fun f => Plus.Qh.map (Q.map f)) (truncation_forget hO)
  simp only [Functor.map_comp] at h
  exact h

/-- Underlying derived global sections of the resolution. -/
@[expose] def sectionsForget : (W).obj ((RF).obj (Plus.Qh.obj K)) ≅ (RG).obj (Plus.Qh.obj K') :=
  (forgetCris S).app K ≪≫ (RG).mapIso (resolutionForget S)

private def singleSectionsForget :
    (W).obj ((RF).obj (Plus.Qh.obj K₀)) ≅ (RG).obj (Plus.Qh.obj K₀') :=
  (forgetCris S).app K₀ ≪≫ (RG).mapIso (degreeZeroForget S)

/-- The map to the degree-zero term after applying linear crystalline sections. -/
def augmentation : (RF).obj (Plus.Qh.obj K) ⟶ (RF).obj (Plus.Qh.obj K₀) :=
  (RF).map (Plus.Qh.map τ)

private theorem augmentation_square :
    (W).map (augmentation S) ≫ (singleSectionsForget S).hom =
      (sectionsForget S).hom ≫ (RG).map (Plus.Qh.map τ') := by
  have hn := (forgetCris S).hom.naturality τ
  dsimp only [Functor.comp_map] at hn
  simp only [augmentation, singleSectionsForget, sectionsForget]
  erw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.map_comp,
    projection_square, Functor.map_comp]
  rfl

/-- Linear 07LM on global sections. Conservativity is used on the actual
image of the linear projection. -/
instance augmentation_isIso : IsIso (augmentation S) := by
  have : IsIso ((RG).map (Plus.Qh.map τ')) :=
    (C).isIso_derivedGlobalSections_map_truncation
      (satisfiesVanishingHypotheses_of_isQuasicoherentOnSite O hO).1
      (satisfiesVanishingHypotheses_of_isQuasicoherentOnSite O hO).2
  apply reflectIso
  have : IsIso ((W).map (augmentation S) ≫ (singleSectionsForget S).hom) := by
    rw [augmentation_square]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (singleSectionsForget S).hom

/-- The source identification uses the comparison on compatible families and
the degree-zero complex. It is independent of any choice of smooth lifting. -/
def inputForget :
    (W).obj (moduleULiftDerivedGlobalSections S O) ≅
      (derivedGlobalSections S).obj (abelianSheaf O) :=
  (W).mapIso (sourceIso S O) ≪≫ singleSectionsForget S ≪≫
    (RG).mapIso (CrystalDeRhamSheafData.singleFunctorIsoSingleComplex (F := O)).symm

/-- Linear crystalline sections of the structure sheaf computed by the
base-linear de Rham resolution on the crystalline site. -/
@[expose] def resolutionIso : moduleULiftDerivedGlobalSections S O ≅ (RF).obj (Plus.Qh.obj K) :=
  sourceIso S O ≪≫ (asIso (augmentation S)).symm

/-- The inverse comparison is the image of the actual 07LM projection. -/
theorem resolutionIso_inv_forget :
    (W).map (resolutionIso S).inv ≫ (inputForget S).hom =
      (sectionsForget S).hom ≫ (RG).map (Plus.Qh.map τ') ≫
        (RG).map (CrystalDeRhamSheafData.singleFunctorIsoSingleComplex (F := O)).inv := by
  change (W).map (augmentation S ≫ (sourceIso S O).inv) ≫
      (W).map (sourceIso S O).hom ≫ (singleSectionsForget S).hom ≫ _ = _
  erw [Functor.map_comp, Category.assoc, ← Category.assoc ((W).map (sourceIso S O).inv),
    ← Functor.map_comp, Iso.inv_hom_id, (W).map_id, Category.id_comp, ← Category.assoc,
    augmentation_square, Category.assoc]
  rfl

/-- The augmentation is obtained by applying derived crystalline sections
to the image of the actual degree-zero truncation in the localization. -/
theorem augmentation_eq_map_truncation :
    augmentation S = (RF).map (Plus.Qh.map τ) := by rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
