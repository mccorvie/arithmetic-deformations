module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Sheaf
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Scalars
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
PD reduction as a map of complexes of modules.

The definition of Linear.complex is not exposed to importing modules.
The termwise presentation below uses the same action, differential and
extension by zero as Sec5b_CrystallineLinear_Complex. Keeping this
presentation explicit allows us to check equivariance on sheafification
units before deriving sections.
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

variable {S : GlobalCrystallineSituation.{u}}
open scoped TensorProduct

section

local notation "P" => structurePresheaf S ⋙ forget₂ CommRingCat RingCat

private def presheafAction (M : PresheafOfModules.{u} P) :
    Γ(S.S.scheme, ⊤) →+* End ((PresheafOfModules.toPresheaf _).obj M ⋙
      AddCommGrpCat.uliftFunctor.{u+1,u}) := by
  let a (X : (CrystallineThickening S)ᵒᵖ) : Γ(S.S.scheme, ⊤) →+* (P).obj X :=
    { toFun := fun r => (baseRingHom S r).val X
      map_one' := by rw [map_one]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intros; rw [map_add]; rfl
      map_mul' := by intros; rw [map_mul]; rfl }
  let b (X : (CrystallineThickening S)ᵒᵖ) :=
    mapAction AddCommGrpCat.uliftFunctor.{u+1,u} ((M.obj X).smul.comp (a X))
  refine
    { toFun := fun r => .of { app := fun X => (b X r).asHom, naturality := ?_ }
      map_one' := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_one (b X))))
      map_zero' := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_zero (b X))))
      map_mul' := fun r s => End.ext (NatTrans.ext (funext fun X =>
        congrArg End.asHom (map_mul (b X) r s)))
      map_add' := fun r s => End.ext (NatTrans.ext (funext fun X =>
        congrArg End.asHom (map_add (b X) r s))) }
  intro X Y f
  refine AddCommGrpCat.ext fun x => ULift.ext ?_
  exact ((congrArg (fun c : (P).obj Y =>
    c • (show M.obj Y from M.map f (show M.obj X from x.down)))
      ((baseRingHom S r).property f)).symm.trans (M.map_smul f _ (show M.obj X from x.down)).symm)

variable (F : SheafOfModules.{u} (structureSheaf S))

private def formsAction (i : ℕ) :
    Γ(S.S.scheme, ⊤) →+* End (tensorDifferentialFormsSheaf F i) :=
  mapAction (presheafToSheaf (smallTopology S) AddCommGrpCat.{u+1})
    (presheafAction (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) i))

private theorem formsAction_apply (i : ℕ) (r : Γ(S.S.scheme, ⊤)) (B : CrystallineThickening S)
    (x : (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) i).obj (op B)) :
    (formsAction F i r).asHom.hom.app (op B)
        ((toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B) (ULift.up x)) =
      (toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B)
        (ULift.up ((show (P).obj (op B) from (baseRingHom S r).val (op B)) • x)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality (smallTopology S)
    (presheafAction (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) i) r).asHom).symm
      (op B)) (ULift.up x)

private theorem section_eq (a : Γ(S.S.scheme, ⊤)) (B : CrystallineThickening S) :
    (show GlobalCrystallineSituation.crysFormRing S B.obj from (baseRingHom S a).val (op B)) =
      algebraMap Γ(S.S.scheme, ⊤) (GlobalCrystallineSituation.crysFormRing S B.obj) a :=
  (congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_eq_app B.obj.toBase.hom)).symm

variable {F}

private theorem affine_smul (hF : F.IsQuasicoherentOnSite) (i : ℕ)
    (B : AffineOverAffineCrystallineThickening S) (a : Γ(S.S.scheme, ⊤))
    (x : (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) i).obj (op B.obj)) :
    let b := (show (P).obj (op B.obj) from (baseRingHom S a).val (op B.obj))
    affineDeRhamDifferential hF i B (b • x) = b • affineDeRhamDifferential hF i B x := by
  let b := (show (P).obj (op B.obj) from (baseRingHom S a).val (op B.obj))
  have hs (j : ℕ) (y : (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) j).obj
      (op B.obj)) :
      tensorFormsSectionsEquiv F j B.obj (b • y) =
        algebraMap Γ(S.S.scheme, ⊤) (GlobalCrystallineSituation.crysFormRing S B.obj.obj) a •
          tensorFormsSectionsEquiv F j B.obj y := by
    rw [← section_eq]
    exact (TensorProduct.congr (LinearEquiv.refl _ (F.val.obj (op B.obj)))
      (crysFormSections S j B.obj)).map_smul _ y
  apply (tensorFormsSectionsEquiv F (i+1) B.obj).injective
  rw [tensorFormsSectionsEquiv_affineDeRhamDifferential, hs, hs,
    tensorFormsSectionsEquiv_affineDeRhamDifferential]
  change (RestrictScalars.addEquiv _ _ _) (((AffineConnection.ringExtension _ _ _).toLinearMap i)
    ((RestrictScalars.addEquiv _ _ _).symm (algebraMap _ _ a • _))) = _
  rw [RestrictScalars.addEquiv_symm_map_algebraMap_smul, LinearMap.map_smul,
    RestrictScalars.addEquiv_map_smul]
  rfl

private theorem differential_comm (hF : F.IsQuasicoherentOnSite) (i : ℕ)
    (a : Γ(S.S.scheme, ⊤)) :
    (formsAction F i a).asHom ≫ crystalDeRhamDifferential hF i =
      crystalDeRhamDifferential hF i ≫ (formsAction F (i+1) a).asHom := by
  refine Sheaf.hom_ext (sheafify_hom_ext (smallTopology S) _ _
    (tensorDifferentialFormsSheaf F (i+1)).property ?_)
  refine hom_ext_of_app S (fun B => ?_)
  refine AddCommGrpCat.ext fun x => ?_
  change (crystalDeRhamDifferential hF i).hom.app (op B.obj)
    ((formsAction F i a).asHom.hom.app (op B.obj)
      ((toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B.obj) (ULift.up x.down))) =
    (formsAction F (i+1) a).asHom.hom.app (op B.obj)
      ((crystalDeRhamDifferential hF i).hom.app (op B.obj)
        ((toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B.obj) (ULift.up x.down)))
  erw [formsAction_apply F i a B.obj x.down, crystalDeRhamDifferential_app_toSheafify hF i B,
    crystalDeRhamDifferential_app_toSheafify hF i B, formsAction_apply F _ a B.obj,
    affine_smul hF i B a x.down]

local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "V" => underlying A (smallTopology S)

private def forms (F : SheafOfModules.{u} (structureSheaf S)) (i : ℕ) :
    Sheaf (smallTopology S) (ModuleCat.{u+1} A) :=
  bundle (formsAction F i)

private def d (hF : F.IsQuasicoherentOnSite) (i : ℕ) : forms F i ⟶ forms F (i+1) :=
  bundleHom (crystalDeRhamDifferential hF i) (differential_comm hF i)

/-- Base-linear sheafified tensor forms with the crystal differential. -/
def modelNat (hF : F.IsQuasicoherentOnSite) :
    CochainComplex (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) ℕ :=
  CochainComplex.of (forms F) (d hF) fun i =>
    (forgetAction.{u+1} (smallTopology S) A).map_injective (by
      rw [Functor.map_comp, Functor.map_zero]
      exact crystalDeRhamDifferential_comp hF i)

/-- The underlying complex in nonnegative degrees. -/
def modelNatForget (hF : F.IsQuasicoherentOnSite) :
    ((V).mapHomologicalComplex _).obj (modelNat hF) ≅ (crystalDeRhamSheafData hF).natComplex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : i + 1 = j)
    simp only [Functor.mapHomologicalComplex_obj_d, Iso.refl_hom, modelNat,
      CrystalDeRhamSheafData.natComplex, CochainComplex.of_d]
    rfl)

/-- The crystalline de Rham complex with its base action, extended by zero. -/
@[expose] def model (hF : F.IsQuasicoherentOnSite) :
    CochainComplex.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) :=
  ⟨(modelNat hF).extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- Forgetting gives exactly the abelian 07LM complex up to extension by zero. -/
def modelForget (hF : F.IsQuasicoherentOnSite) :
    (V).mapCochainComplexPlus.obj (model hF) ≅ (crystalDeRhamSheafData hF).complexPlus :=
  ObjectProperty.isoMk _ ((HomologicalComplex.mapHomologicalComplexExtendIso V
      (modelNat hF) ComplexShape.embeddingUpNat).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (modelNatForget hF))

/-- Evaluation at zero commutes with forgetting the linear structure. -/
theorem modelForget_zero (hF : F.IsQuasicoherentOnSite) :
    (modelForget hF).hom.hom.f 0 ≫
      ((crystalDeRhamSheafData hF).natComplex.extendXIso ComplexShape.embeddingUpNat
        (i := 0) (i' := 0) rfl).hom =
      (V).map ((modelNat hF).extendXIso ComplexShape.embeddingUpNat
        (i := 0) (i' := 0) rfl).hom ≫ (modelNatForget hF).hom.f 0 :=
  extend_forget_zero V (modelNat hF) _ (modelNatForget hF).hom

private theorem conjugate {C : Type*} [Category* C] {X Y Z : C} (d : Y ≅ Z)
    {f : X ⟶ Z} {r : X ⟶ X} {s : Y ⟶ Y} {t : Z ⟶ Z}
    (h : r ≫ f = f ≫ t) (k : s ≫ d.hom = d.hom ≫ t) :
    r ≫ f ≫ d.inv = (f ≫ d.inv) ≫ s := by
  rw [← cancel_mono d.hom, Category.assoc, Category.assoc, d.inv_hom_id, Category.comp_id,
    Category.assoc, k, Category.assoc, d.inv_hom_id_assoc, h]

open HomologicalComplex in
/-- Both linear presentations induce the same action on the abelian complex.
The sheafification units determine each component before extension by zero. -/
theorem modelForget_action (hF : F.IsQuasicoherentOnSite) (r : A) (j : ℤ) :
    (action ((complex hF).obj.X j) r).asHom ≫ (complexForget hF).hom.hom.f j ≫
        (modelForget hF).inv.hom.f j =
      ((complexForget hF).hom.hom.f j ≫ (modelForget hF).inv.hom.f j) ≫
        (action ((model hF).obj.X j) r).asHom := by
  obtain ⟨a, ha, h⟩ := complexForget_action hF r
  let α : V ⟶ V :=
    { app M := (action M r).asHom
      naturality := fun _ _ f => Sheaf.hom_ext (NatTrans.ext (funext fun X =>
        ModuleCat.smul_naturality (f.hom.app X) r)) }
  let b := (α.mapHomologicalComplex _).app (modelNat hF)
  let e := modelNatForget hF
  have he : b ≫ e.hom = e.hom ≫ a := by
    refine HomologicalComplex.Hom.ext (funext fun i => ?_)
    change (formsAction F i r).asHom ≫ 𝟙 _ = 𝟙 _ ≫ a.f i
    rw [Category.comp_id, Category.id_comp]
    refine Sheaf.hom_ext (sheafify_hom_ext (smallTopology S) _ _
      (tensorDifferentialFormsSheaf F i).property ?_)
    refine NatTrans.ext (funext fun X => AddCommGrpCat.ext fun x => ?_)
    exact (formsAction_apply F i r X.unop x.down).trans (ha i X.unop x.down).symm
  let q := mapHomologicalComplexExtendIso V (modelNat hF) ComplexShape.embeddingUpNat
  have g : (α.mapHomologicalComplex _).app ((modelNat hF).extend ComplexShape.embeddingUpNat) ≫
      q.inv ≫ extendMap e.hom ComplexShape.embeddingUpNat =
      (q.inv ≫ extendMap e.hom ComplexShape.embeddingUpNat) ≫
        extendMap a ComplexShape.embeddingUpNat := by
    rw [← Category.assoc, mapHomologicalComplexExtendIso_inv_naturality_functor,
      Category.assoc, Category.assoc, ← extendMap_comp, ← extendMap_comp, he]
  let d := (HomologicalComplex.eval _ _ j).mapIso
    ((ObjectProperty.ι _).mapIso (modelForget hF))
  have hd : (action ((model hF).obj.X j) r).asHom ≫ d.hom =
      d.hom ≫ (extendMap a ComplexShape.embeddingUpNat).f j :=
    congrArg (fun m => m.f j) g
  exact conjugate d (h j) hd

end

section

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "P" => structurePresheaf S ⋙ forget₂ CommRingCat RingCat
local notation:max "forms" i:arg => tensorDifferentialForms
  (SheafOfModules.val O : PresheafOfModules P) i
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S T)))))) (op ⊤))
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r

/-- Restriction on base-linear sheaves along the actual map of small
crystalline sites. -/
@[expose] def sitePull :
    Sheaf K (ModuleCat.{u+1} R) ⥤ Sheaf J (ModuleCat.{u+1} R) :=
  (j).sheafPushforwardContinuous (ModuleCat.{u+1} R) J K

local notation "U" => sitePull σ

instance additiveSitePull : (U).Additive where
  map_add := by intros; rfl

private theorem base_section (a : R) (A : CrystallineThickening S) :
    (show (P).obj (op A) from (baseRingHom T a).val (op ((j).obj A))) =
      (baseRingHom S ((r) a)).val (op A) := by
  rw [baseRingHom_apply_val, baseRingHom_apply_val]
  change (Scheme.Γ.map (A.obj.toBase ≫ σ.base).hom.op).hom a =
    (Scheme.Γ.map A.obj.toBase.hom.op).hom ((Scheme.Γ.map σ.base.hom.op).hom a)
  rw [DividedPowerScheme.Hom.comp_hom, op_comp, Functor.map_comp]
  rfl

private theorem equivariant (i : ℕ) (a : R) :
    ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).map
        (formsAction O' i a).asHom ≫ sheafMap σ i =
      sheafMap σ i ≫ (formsAction O i ((r) a)).asHom := by
  refine sheafMap_ext σ i (fun A z => ?_)
  change (sheafMap σ i).hom.app (op A.obj)
    ((formsAction O' i a).asHom.hom.app (op ((j).obj A.obj))
      ((toSheafify K (tensorFormsULift O' i)).app (op ((j).obj A.obj)) (ULift.up z))) =
    (formsAction O i ((r) a)).asHom.hom.app (op A.obj)
      ((sheafMap σ i).hom.app (op A.obj)
        ((toSheafify K (tensorFormsULift O' i)).app (op ((j).obj A.obj)) (ULift.up z)))
  erw [formsAction_apply O' i a ((j).obj A.obj) z, sheafMap_app, sheafMap_app,
    formsAction_apply O i ((r) a) A.obj]
  refine congrArg ((toSheafify J (tensorFormsULift O i)).app (op A.obj))
    (congrArg ULift.up ?_)
  let k := ((tensorMap σ i).app (op A.obj)).hom
  exact (k.map_smul ((baseRingHom T a).val (op ((j).obj A.obj))) z).trans
    (congrArg (fun c : (P).obj (op A.obj) => c • k z) (base_section σ a A.obj))

/-- Reduction of each sheaf of linear forms. -/
def termMap (i : ℕ) : (U).obj ((modelNat hO').X i) ⟶ (W).obj ((modelNat hO).X i) :=
  ObjectProperty.homMk
    { app A := ModuleCat.homMk ((sheafMap σ i).hom.app A) fun a =>
        NatTrans.congr_app (congrArg (fun f => f.hom) (equivariant σ i a).symm) A
      naturality _ _ k := (ab R).map_injective ((sheafMap σ i).hom.naturality k) }

/-- The linear map is characterized by the independently constructed
map on PD differential forms. -/
theorem termMap_forget (i : ℕ) (A : (CrystallineThickening S)ᵒᵖ) :
    (ab R).map ((termMap σ i).hom.app A) ≫
      ((modelNatForget hO).hom.f i).hom.app A =
    ((modelNatForget hO').hom.f i).hom.app (op ((j).obj A.unop)) ≫
      (sheafMap σ i).hom.app A := by
  change (sheafMap σ i).hom.app A ≫ 𝟙 _ = 𝟙 _ ≫ (sheafMap σ i).hom.app A
  rw [Category.comp_id, Category.id_comp]

/-- The comparison of linear complexes in nonnegative indexing. -/
def natMap [IsAffine T.S.scheme] :
    ((U).mapHomologicalComplex _).obj (modelNat hO') ⟶
      ((W).mapHomologicalComplex _).obj (modelNat hO) where
  f := termMap σ
  comm' := by
    rintro i k (rfl : i + 1 = k)
    simp only [Functor.mapHomologicalComplex_obj_d, modelNat, CochainComplex.of_d]
    apply (forgetAction.{u+1} J R).map_injective
    erw [Functor.map_comp, Functor.map_comp]
    exact (sheafMap_d σ i).symm

/-- Evaluation of the reduction on a term in nonnegative degrees. -/
theorem natMap_f [IsAffine T.S.scheme] (i : ℕ) :
    (natMap σ).f i = termMap σ i := by rfl

/-- Change of base on linear de Rham sheaf complexes, extended by zero. -/
@[expose] def modelMap [IsAffine T.S.scheme] :
    (U).mapCochainComplexPlus.obj (model hO') ⟶
      (W).mapCochainComplexPlus.obj (model hO) :=
  ObjectProperty.homMk
    ((HomologicalComplex.mapHomologicalComplexExtendIso U (modelNat hO')
        ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap (natMap σ) ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso W (modelNat hO)
        ComplexShape.embeddingUpNat).hom)

end
section

local notation "P" => structurePresheaf S ⋙ forget₂ CommRingCat RingCat

/-- Under the identification of the tensor model with the sheafified
complex, the action on a local tensor is multiplication by the section
of the base scalar on that crystalline object. -/
theorem modelNatForget_smul {F : SheafOfModules.{u} (structureSheaf S)}
    (hF : F.IsQuasicoherentOnSite) (i : ℕ) (r : Γ(S.S.scheme, ⊤))
    (B : CrystallineThickening S)
    (x : (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) i).obj (op B)) :
    (action ((modelNat hF).X i) r).asHom.hom.app (op B)
      (((modelNatForget hF).inv.f i).hom.app (op B)
        ((toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B) (ULift.up x))) =
      ((modelNatForget hF).inv.f i).hom.app (op B)
        ((toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B)
          (ULift.up ((show (P).obj (op B) from (baseRingHom S r).val (op B)) • x))) :=
  formsAction_apply F i r B x

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
