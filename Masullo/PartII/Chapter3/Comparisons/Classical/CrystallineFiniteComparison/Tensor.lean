module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Sheaf
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Unit

/-! From ordinary crystalline exterior forms to the actual linear
tensor sheaf of the resolution, including the action on sheafification. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open AffineConnection AffineOverAffineCrystallineThickening
open scoped TensorProduct

universe u

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

variable {S : GlobalCrystallineSituation.{u}}
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)

variable (B : AffineOverAffineCrystallineThickening S) {R : Type u} [CommRing R]
  (e : R ≃+* Γ(S.S.scheme, ⊤))
local notation "P" => structurePresheaf S ⋙ forget₂ CommRingCat RingCat

private theorem base_smul (n : ℕ) (a : Γ(S.S.scheme, ⊤))
    (x : ⋀[S.crysFormRing B.obj.obj]^n (S.crysDifferentials.obj (op B.obj.obj))) :
    (tensorFormsSectionsEquiv O n B.obj).symm
        (tensorUnit B.obj n (crysBase S B.obj.obj a • x)) =
      (show (P).obj (op B.obj) from (baseRingHom S a).val (op B.obj)) •
        (tensorFormsSectionsEquiv O n B.obj).symm (tensorUnit B.obj n x) := by
  let z := (tensorFormsSectionsEquiv O n B.obj).symm (tensorUnit B.obj n x)
  let c := (show (P).obj (op B.obj) from (baseRingHom S a).val (op B.obj))
  have ha : crysBase S B.obj.obj a = (show S.crysFormRing B.obj.obj from c) :=
    congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_eq_app B.obj.obj.toBase.hom)
  rw [LinearEquiv.map_smul, ha]
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  have h := (TensorProduct.congr (LinearEquiv.refl _ ((O).val.obj (op B.obj)))
    (SmallSite.crysFormSections S n B.obj)).map_smul c z
  exact ((congrArg (fun y => (show S.crysFormRing B.obj.obj from c) • y)
    ((tensorFormsSectionsEquiv O n B.obj).apply_symm_apply (tensorUnit B.obj n x)).symm).trans
      h.symm)

private def toModel (n : ℕ) :
    (ModuleCat.uliftFunctor.{u+1,u} R).obj (pdTerm B.obj.obj e n) →ₗ[R]
      (ModuleCat.restrictScalars.{u+1} e.toRingHom).obj ((Model.forms O n).obj.obj (op B.obj)) where
  toFun x := affineDeRhamSectionsToSheaf (F := O) B n (ULift.up (tensorUnit B.obj n x.down))
  map_add' x y := by
    exact (congrArg (fun t => affineDeRhamSectionsToSheaf (F := O) B n (ULift.up t))
      (map_add (tensorUnit B.obj n) x.down y.down)).trans
        (map_add (affineDeRhamSectionsToSheaf (F := O) B n)
          (ULift.up (tensorUnit B.obj n x.down)) (ULift.up (tensorUnit B.obj n y.down)))
  map_smul' a x := by
    refine (congrArg (fun y => (toSheafify (smallTopology S) (tensorFormsULift O n)).app
      (op B.obj) (ULift.up y)) (base_smul B n (e a) x.down)).trans ?_
    exact (Model.formsAction_apply O n (e a) B.obj
      ((tensorFormsSectionsEquiv O n B.obj).symm (tensorUnit B.obj n x.down))).symm

/-- The map on sections sends a form to the sheafification of its tensor
with 1. The map is a linear isomorphism on the affine-over-affine site. -/
public def tensorIso (n : ℕ) :
    (ModuleCat.uliftFunctor.{u+1,u} R).obj (pdTerm B.obj.obj e n) ≅ (ModuleCat.restrictScalars.{u+1} e.toRingHom).obj ((Model.forms O n).obj.obj (op B.obj)) :=
  (LinearEquiv.ofBijective (toModel B e n)
    ((bijective_affineDeRhamSectionsToSheaf hO B n).comp
      (Equiv.ulift.symm.bijective.comp
        ((tensorUnit B.obj n).bijective.comp Equiv.ulift.bijective)))).toModuleIso


/-- The linear tensor identification commutes with the actual differential
of the resolution on sections. -/
public theorem tensorIso_d (n : ℕ) :
    (tensorIso B e n).hom ≫
        (ModuleCat.restrictScalars.{u+1} e.toRingHom).map ((Model.d hO n).hom.app (op B.obj)) =
      (ModuleCat.uliftFunctor.{u+1,u} R).map (pdDifferential B.obj.obj e n) ≫ (tensorIso B e (n+1)).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let y := tensorUnit B.obj n x.down
  refine (crystalDeRhamDifferential_app_toSheafify hO n B
    ((tensorFormsSectionsEquiv O n B.obj).symm y)).trans ?_
  refine congrArg (fun z => (toSheafify (smallTopology S) (tensorFormsULift O (n+1))).app
    (op B.obj) (ULift.up z)) ?_
  refine (AddEquiv.eq_symm_apply _).mpr ?_
  refine (tensorFormsSectionsEquiv_affineDeRhamDifferential hO n B
    ((tensorFormsSectionsEquiv O n B.obj).symm y)).trans ?_
  exact (congrArg (extDiff B.top_le_preimage_baseOpen B.isAffineOpen_baseOpen
    (bijective_crysExtensionSectionsMap_affine hO B) n)
    ((tensorFormsSectionsEquiv O n B.obj).apply_symm_apply y)).trans (tensorUnit_d B n x.down)

/-- The identification also commutes with every restriction between
affine objects, before passing to derived sections. -/
public theorem tensorIso_restrict {B' : AffineOverAffineCrystallineThickening S}
    (k : B'.obj ⟶ B.obj) (n : ℕ) :
    (tensorIso B e n).hom ≫ (ModuleCat.restrictScalars.{u+1} e.toRingHom).map ((Model.forms O n).obj.map k.op) =
      (ModuleCat.uliftFunctor.{u+1,u} R).map ((pdFormsMap B.obj.obj e k.hom).f n) ≫ (tensorIso B' e n).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let y := tensorUnit B.obj n x.down
  refine (NatTrans.naturality_apply (toSheafify (smallTopology S) (tensorFormsULift O n))
    k.op (ULift.up ((tensorFormsSectionsEquiv O n B.obj).symm y))).symm.trans ?_
  refine congrArg (fun z => (toSheafify (smallTopology S) (tensorFormsULift O n)).app
    (op B'.obj) (ULift.up z)) ?_
  refine (AddEquiv.eq_symm_apply _).mpr ?_
  exact (tensorFormsSectionsEquiv_map O k n y).trans (tensorUnit_natural k n x.down)

section Change

open Linear.Transition

variable {T : GlobalCrystallineSituation.{u}} [IsAffine T.S.scheme]
  (σ : SiteChange S T) {L : Type u} [CommRing L] (e' : L ≃+* Γ(T.S.scheme, ⊤))
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "high" => affineImage σ B

/-- The sheafified change of crystalline base on the tensor model is
the change of exterior powers under both affine identifications. -/
public theorem tensorIso_changeBase (n : ℕ) (x : pdTerm (high).obj.obj e' n) :
    (sheafMap σ n).hom.app (op B.obj) ((tensorIso (high) e' n).hom (ULift.up x)) =
      (tensorIso B e n).hom (ULift.up (exterior σ B.obj n x)) := by
  let z := (tensorFormsSectionsEquiv O' n (high).obj).symm (tensorUnit (high).obj n x)
  refine (sheafMap_app σ n B.obj z).trans ?_
  refine congrArg (fun y => (toSheafify (smallTopology S) (tensorFormsULift O n)).app
    (op B.obj) (ULift.up y)) ?_
  exact tensorMap_tmul σ B.obj n
    (1 : (SmallSite.structureSheaf T).obj.obj (op (high).obj)) x

/-- The composite of pullback in the higher site and the change of PD
base acts on affine sections by pullback of forms and the exterior map. -/
public theorem tensorIso_pull (E : AffineOverAffineCrystallineThickening T)
    (k : (high).obj ⟶ E.obj) (n : ℕ) (x : pdTerm E.obj.obj e' n) :
    (sheafMap σ n).hom.app (op B.obj)
        (((Model.forms O' n).obj.map k.op) ((tensorIso E e' n).hom (ULift.up x))) =
      (tensorIso B e n).hom (ULift.up
        (exterior σ B.obj n (GlobalCrystallineSituation.crysFormMap T (i := n) k.hom x))) := by
  have eq := ConcreteCategory.congr_hom
    (tensorIso_restrict E e' (B' := high) k n) (ULift.up x)
  exact (congrArg ((sheafMap σ n).hom.app (op B.obj)) eq).trans
    (tensorIso_changeBase B e σ e' n _)

end Change

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
