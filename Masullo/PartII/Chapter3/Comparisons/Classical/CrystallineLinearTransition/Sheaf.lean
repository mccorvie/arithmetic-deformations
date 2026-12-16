module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Forms
public import StacksFrontier.AlgebraicGeometry.Crystalline.FiniteLevelTower

/-!
Sheafify the genuine map on PD forms. Restriction along the change
of base commutes with sheafification since it is continuous and
cocontinuous (Stacks 00XR). The differential is tested on the dense
subcategory of affine-over-affine objects.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open scoped TensorProduct MonoidalCategory AlgebraicGeometry

universe u

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "P" => structurePresheaf S ⋙ forget₂ CommRingCat RingCat
local notation "P'" => structurePresheaf T ⋙ forget₂ CommRingCat RingCat
local notation:max "forms" i:arg => tensorDifferentialForms
  (SheafOfModules.val O : PresheafOfModules P) i
local notation:max "forms'" i:arg => tensorDifferentialForms
  (SheafOfModules.val O' : PresheafOfModules P') i
local notation:max "t" i:arg => tensorFormsULift O i
local notation:max "t'" i:arg => tensorFormsULift O' i
local notation:max "d" i:arg => crystalDeRhamDifferential hO i
local notation:max "d'" i:arg => crystalDeRhamDifferential hO' i
local notation:max "cmp" i:arg => tensorPresheafMap σ i

local instance kan (L : (CrystallineThickening S)ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :
    (j).op.HasPointwiseRightKanExtension L := fun _ => inferInstance

/-- Restriction commutes with sheafification at the universe of the
linear complexes. -/
def sheafification :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (j).op ⋙
        presheafToSheaf J AddCommGrpCat.{u+1} ≅
      presheafToSheaf K AddCommGrpCat.{u+1} ⋙
        (j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K :=
  (j).pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u+1} J K

private theorem unit (i : ℕ) :
    toSheafify J ((j).op ⋙ t' i) ≫ ((sheafification σ).hom.app (t' i)).hom =
      Functor.whiskerLeft (j).op (toSheafify K (t' i)) :=
  (j).toSheafify_pullbackSheafificationCompatibility AddCommGrpCat.{u+1} J K (t' i)

/-- Reduction of tensor differential forms on the small crystalline sites. -/
def sheafMap (i : ℕ) :
    ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).obj
        (tensorDifferentialFormsSheaf O' i) ⟶ tensorDifferentialFormsSheaf O i :=
  (sheafification σ).inv.app (t' i) ≫ (presheafToSheaf J AddCommGrpCat).map (cmp i)

/-- On the input to sheafification the map is the exterior power of the
comparison of PD differentials, with the unit crystal as coefficients. -/
theorem sheafMap_unit (i : ℕ) :
    Functor.whiskerLeft (j).op (toSheafify K (t' i)) ≫ (sheafMap σ i).hom =
      cmp i ≫ toSheafify J (t i) := by
  have a : (sheafification σ).hom.app (t' i) ≫ sheafMap σ i =
      (presheafToSheaf J AddCommGrpCat).map (cmp i) :=
    Iso.hom_inv_id_assoc ((sheafification σ).app (t' i)) _
  have c := congrArg (fun f => f.hom) a
  erw [← unit, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, c]
  exact (toSheafify_naturality J (cmp i)).symm

/-- Test maps out of the restricted sheaf on elementary sections over
affine-over-affine objects. -/
theorem sheafMap_ext (i : ℕ) {E : Sheaf J AddCommGrpCat.{u+1}}
    {f g : ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).obj
      (tensorDifferentialFormsSheaf O' i) ⟶ E}
    (e : ∀ (A : AffineOverAffineCrystallineThickening S)
      (z : (forms' i).obj (op ((j).obj A.obj))),
      f.hom.app (op A.obj) ((toSheafify K (t' i)).app (op ((j).obj A.obj)) (ULift.up z)) =
      g.hom.app (op A.obj) ((toSheafify K (t' i)).app (op ((j).obj A.obj)) (ULift.up z))) :
    f = g := by
  refine (cancel_epi ((sheafification σ).hom.app (t' i))).mp ?_
  refine Sheaf.hom_ext (sheafify_hom_ext J _ _ E.property ?_)
  change toSheafify J ((j).op ⋙ t' i) ≫ ((sheafification σ).hom.app (t' i)).hom ≫ f.hom =
    toSheafify J ((j).op ⋙ t' i) ≫ ((sheafification σ).hom.app (t' i)).hom ≫ g.hom
  erw [← Category.assoc, unit, ← Category.assoc, unit]
  exact hom_ext_of_app S (fun A => AddCommGrpCat.ext fun z => e A z.down)

theorem sheafMap_app (i : ℕ) (A : CrystallineThickening S)
    (z : (forms' i).obj (op ((j).obj A))) :
    (sheafMap σ i).hom.app (op A)
      ((toSheafify K (t' i)).app (op ((j).obj A)) (ULift.up z)) =
    (toSheafify J (t i)).app (op A)
      (ULift.up (((tensorMap σ i).app (op A)).hom z)) := by
  have e := NatTrans.congr_app (sheafMap_unit σ i) (op A)
  have f := ConcreteCategory.congr_hom e (ULift.up z)
  have r := congrArg ((toSheafify J (t i)).app (op A)) (tensorPresheafMap_app σ i A z)
  exact f.trans r

/-- The reduction of sheafified forms commutes with the 07LM differential. -/
theorem sheafMap_d [IsAffine T.S.scheme] (i : ℕ) :
    ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).map (d' i) ≫
      sheafMap σ (i+1) = sheafMap σ i ≫ d i := by
  refine sheafMap_ext σ i (fun A z => ?_)
  change (sheafMap σ (i+1)).hom.app (op A.obj)
    ((d' i).hom.app (op ((j).obj A.obj))
      ((toSheafify K (t' i)).app (op ((j).obj A.obj)) (ULift.up z))) =
    (d i).hom.app (op A.obj) ((sheafMap σ i).hom.app (op A.obj)
      ((toSheafify K (t' i)).app (op ((j).obj A.obj)) (ULift.up z)))
  erw [crystalDeRhamDifferential_app_toSheafify hO' i (affineImage σ A) z,
    sheafMap_app, sheafMap_app, crystalDeRhamDifferential_app_toSheafify hO i A,
    tensorMap_affine σ i A z]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
