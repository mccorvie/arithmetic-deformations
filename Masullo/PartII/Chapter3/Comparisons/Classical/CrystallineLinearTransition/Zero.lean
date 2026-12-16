module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Model

/-!
The structure-crystal comparison is the identity on coefficients.
The calculations with the zeroth exterior power and sheafification
use the formulas in StacksFrontier, CrystalConnectionCrisDeRham.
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

open scoped TensorProduct

section
variable {S : GlobalCrystallineSituation.{u}}

/-- The unit section `1 ∈ Ω^0_{X/S}(B) = 𝒪_{X/S}(B)`, read in the zeroth exterior power. -/
private def formsZeroOne (B : CrystallineThickening S) :
    ⋀[GlobalCrystallineSituation.crysFormRing S B.obj]^0
      ↥((GlobalCrystallineSituation.crysDifferentials S).obj (op B.obj)) :=
  SmallSite.crysFormSections S 0 B
    ((SmallSite.crysFormsZeroIso S).hom.app (op B) (1 : SmallSite.crysFormRing S B))

/-- The unit section is `1` of the exterior algebra. -/
private theorem formsZeroOne_coe (B : CrystallineThickening S) :
    (formsZeroOne B : ExteriorAlgebra (GlobalCrystallineSituation.crysFormRing S B.obj)
      ↥((GlobalCrystallineSituation.crysDifferentials S).obj (op B.obj))) = 1 :=
  map_one (algebraMap (GlobalCrystallineSituation.crysFormRing S B.obj)
    (ExteriorAlgebra (GlobalCrystallineSituation.crysFormRing S B.obj)
      ↥((GlobalCrystallineSituation.crysDifferentials S).obj (op B.obj))))

private theorem from_wedge (B : CrystallineThickening S)
    (v : Fin 0 → ↥((GlobalCrystallineSituation.crysDifferentials S).obj (op B.obj))) :
    exteriorPower.ιMulti (GlobalCrystallineSituation.crysFormRing S B.obj) 0 v =
      formsZeroOne B := by
  apply Subtype.ext
  rw [formsZeroOne_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    List.ofFn_zero, List.prod_nil]

variable (F : SheafOfModules.{u} (structureSheaf S))

private theorem zero_unit :
    CategoryTheory.toSheafify (smallTopology S) (tensorFormsULift F 0) ≫
        (tensorDifferentialFormsSheafZeroIso S F).hom.hom =
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (tensorDifferentialFormsZeroIso
        (F.val : PresheafOfModules.{u} (structurePresheaf S ⋙ forget₂ CommRingCat RingCat))).hom)
        AddCommGrpCat.uliftFunctor.{u + 1, u} := by
  have h1 : (tensorDifferentialFormsSheafZeroIso S F).hom.hom =
      sheafifyMap (smallTopology S) (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map
        (tensorDifferentialFormsZeroIso (F.val : PresheafOfModules.{u}
          (structurePresheaf S ⋙ forget₂ CommRingCat RingCat))).hom)
        AddCommGrpCat.uliftFunctor.{u + 1, u}) ≫
      (isoSheafify (smallTopology S) (abelianSheaf F).property).inv := by
    change _ ≫ (sheafToPresheaf (smallTopology S) AddCommGrpCat.{u + 1}).map
      ((sheafToPresheaf (smallTopology S) AddCommGrpCat.{u + 1}).preimage _) = _
    rw [Functor.map_preimage]
    rfl
  have h2 : CategoryTheory.toSheafify (smallTopology S) (abelianSheaf F).obj ≫
      (isoSheafify (smallTopology S) (abelianSheaf F).property).inv = 𝟙 _ :=
    (isoSheafify (smallTopology S) (abelianSheaf F).property).hom_inv_id
  refine (congrArg (CategoryTheory.toSheafify (smallTopology S) (tensorFormsULift F 0) ≫ ·)
    h1).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ (isoSheafify (smallTopology S) (abelianSheaf F).property).inv)
    (toSheafify_naturality (smallTopology S) (Functor.whiskerRight
      ((PresheafOfModules.toPresheaf _).map (tensorDifferentialFormsZeroIso
        (F.val : PresheafOfModules.{u} (structurePresheaf S ⋙ forget₂ CommRingCat RingCat))).hom)
      AddCommGrpCat.uliftFunctor.{u + 1, u})).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)
local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "P" => structurePresheaf S ⋙ forget₂ CommRingCat RingCat
local notation "P'" => structurePresheaf T ⋙ forget₂ CommRingCat RingCat
local notation:max "forms" i:arg => tensorDifferentialForms
  (SheafOfModules.val O : PresheafOfModules P) i
local notation:max "forms'" i:arg => tensorDifferentialForms
  (SheafOfModules.val O' : PresheafOfModules P') i

local notation "e" => tensorDifferentialFormsZeroIso (SheafOfModules.val O : PresheafOfModules P)
local notation "e'" => tensorDifferentialFormsZeroIso (SheafOfModules.val O' : PresheafOfModules P')

private theorem exterior_one (A : CrystallineThickening S) :
    exterior σ A 0 (formsZeroOne ((j).obj A)) = formsZeroOne A := by
  rw [← from_wedge ((j).obj A) Fin.elim0, exterior_wedge, from_wedge]

private theorem h_inv (A : CrystallineThickening S)
    (z : (forms 0).obj (op A)) :
    (e).inv.app (op A) ((e).hom.app (op A) z) = z :=
  ConcreteCategory.congr_hom (congrArg (fun k => PresheafOfModules.Hom.app k (op A))
    (e).hom_inv_id) z

private theorem inv_h (A : CrystallineThickening S)
    (s : (O).val.obj (op A)) :
    (e).hom.app (op A) ((e).inv.app (op A) s) = s :=
  ConcreteCategory.congr_hom (congrArg (fun k => PresheafOfModules.Hom.app k (op A))
    (e).inv_hom_id) s

private theorem tensor_inv (A : CrystallineThickening S)
    (s : (O').val.obj (op ((j).obj A))) :
    ((tensorMap σ 0).app (op A)).hom ((e').inv.app (op ((j).obj A)) s) =
      (e).inv.app (op A) s := by
  have ht := tensorMap_tmul σ A 0 s (formsZeroOne ((j).obj A))
  rw [exterior_one] at ht
  exact ht

/-- The map on tensor presheaves is the identity in degree zero under
the two unit identifications. -/
theorem tensorMap_zero (A : CrystallineThickening S)
    (z : (forms' 0).obj (op ((j).obj A))) :
    (e).hom.app (op A) (((tensorMap σ 0).app (op A)).hom z) =
      (e').hom.app (op ((j).obj A)) z := by
  let s := (e').hom.app (op ((j).obj A)) z
  have hs : (e').inv.app (op ((j).obj A)) s = z :=
    h_inv ((j).obj A) z
  refine (congrArg (fun t => (e).hom.app (op A) (((tensorMap σ 0).app (op A)).hom t))
    hs.symm).trans ?_
  exact (congrArg ((e).hom.app (op A)) (tensor_inv σ A s)).trans (inv_h A s)

private theorem zero_eval {S : GlobalCrystallineSituation.{u}}
    (F : SheafOfModules.{u} (structureSheaf S)) (A : CrystallineThickening S)
    (z : (tensorDifferentialForms (F.val : PresheafOfModules
      (structurePresheaf S ⋙ forget₂ CommRingCat RingCat)) 0).obj (op A)) :
    (tensorDifferentialFormsSheafZeroIso S F).hom.hom.app (op A)
      ((toSheafify (smallTopology S) (tensorFormsULift F 0)).app (op A) (ULift.up z)) =
      ULift.up ((tensorDifferentialFormsZeroIso (F.val : PresheafOfModules
        (structurePresheaf S ⋙ forget₂ CommRingCat RingCat))).hom.app (op A) z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (zero_unit F) (op A)) (ULift.up z)

/-- On the sheafified degree-zero term, reduction is precisely restriction
of the structure sheaf with its tautological identification. -/
theorem sheafMap_zero :
    sheafMap σ 0 ≫ (tensorDifferentialFormsSheafZeroIso S O).hom =
    ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).map
      (tensorDifferentialFormsSheafZeroIso T O').hom := by
  refine sheafMap_ext σ 0 (fun A z => ?_)
  change (tensorDifferentialFormsSheafZeroIso S O).hom.hom.app (op A.obj)
    ((sheafMap σ 0).hom.app (op A.obj)
      ((toSheafify K (tensorFormsULift O' 0)).app (op ((j).obj A.obj)) (ULift.up z))) =
    (tensorDifferentialFormsSheafZeroIso T O').hom.hom.app (op ((j).obj A.obj))
      ((toSheafify K (tensorFormsULift O' 0)).app (op ((j).obj A.obj)) (ULift.up z))
  erw [sheafMap_app, zero_eval, zero_eval]
  exact congrArg ULift.up (tensorMap_zero σ A.obj z)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
