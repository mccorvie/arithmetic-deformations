module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Resolution

/-!
The derived image of the actual chain projection is invertible.
We adapt the verification in Sec5b_CrystallineLinear_Resolution directly
to the displayed morphism, independently of the hidden augmentation.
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
local notation "K₀'" => Functor.obj (HomotopyCategory.Plus.quotient _)
  (sheafPlusComplex S (CrystalDeRhamSheafData.singleComplex (F := O)))
local notation "τ" => CategoryTheory.Functor.map (HomotopyCategory.Plus.quotient _) (truncation hO)
local notation "τ'" => CategoryTheory.Functor.map (HomotopyCategory.Plus.quotient _)
  (sheafPlusTruncation S (CrystalDeRhamSheafData.complex C)
    (CrystalDeRhamSheafData.singleComplex (F := O)) (CrystalDeRhamSheafData.truncation C))
local notation "RG" => derivedGlobalSectionsFunctor S
local notation "RF" => Functor.rightDerivedFunctorPlus Γc

private def linearSingleForget :
    Plus.Qh.obj ((V).mapHomotopyCategoryPlus.obj K₀) ≅ Plus.Qh.obj K₀' :=
  Plus.Qh.mapIso ((HomotopyCategory.Plus.quotient _).mapIso (singleForget O))

private theorem projection_square :
    Plus.Qh.map ((V).mapHomotopyCategoryPlus.map τ) ≫ (linearSingleForget S).hom =
      (resolutionForget S).hom ≫ Plus.Qh.map τ' := by
  let Q := HomotopyCategory.Plus.quotient (Sheaf (smallTopology S) AddCommGrpCat.{u+1})
  have h := congrArg (fun f => Plus.Qh.map (Q.map f)) (truncation_forget hO)
  simp only [Functor.map_comp] at h
  exact h

private def coefficientForget :
    (W).obj ((RF).obj (Plus.Qh.obj K₀)) ≅ (RG).obj (Plus.Qh.obj K₀') :=
  (forgetCris S).app K₀ ≪≫ (RG).mapIso (linearSingleForget S)

/-- The map to the degree-zero term after applying linear crystalline sections. -/
@[expose] def projectSections : (RF).obj (Plus.Qh.obj K) ⟶ (RF).obj (Plus.Qh.obj K₀) :=
  (RF).map (Plus.Qh.map τ)

private theorem projectSections_square :
    (W).map (projectSections S) ≫ (coefficientForget S).hom =
      (sectionsForget S).hom ≫ (RG).map (Plus.Qh.map τ') := by
  have hn := (forgetCris S).hom.naturality τ
  dsimp only [Functor.comp_map] at hn
  simp only [projectSections, coefficientForget, sectionsForget]
  erw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.map_comp,
    projection_square, Functor.map_comp]
  rfl

/-- Linear 07LM on global sections. Conservativity is used on the actual
image of the linear projection. -/
theorem projectSections_isIso : IsIso (projectSections S) := by
  have : IsIso ((RG).map (Plus.Qh.map τ')) :=
    (C).isIso_derivedGlobalSections_map_truncation
      (satisfiesVanishingHypotheses_of_isQuasicoherentOnSite O hO).1
      (satisfiesVanishingHypotheses_of_isQuasicoherentOnSite O hO).2
  apply reflectIso
  have : IsIso ((W).map (projectSections S) ≫ (coefficientForget S).hom) := by
    rw [projectSections_square]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (coefficientForget S).hom

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
