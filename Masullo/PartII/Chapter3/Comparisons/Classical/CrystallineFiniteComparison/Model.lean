module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
An explicit presentation of the linear resolution, adapted from the
private construction in Sec5b_CrystallineLinear_Complex and the projection
calculation in Sec5b_CrystallineLinear_Resolution. Those modules export the
comparison after forgetting coefficients. Here we also need to compute the
action on an actual affine tensor before sheafification. We compare the two
resolutions through their degree-zero projections on crystalline sections.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.Model

open Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
  (composeModules sheafifyModules enoughModules mapAction underlying bundle bundleHom
    forgetAction coefficients crystallineΓ ab forgetCris reflectIso restrictAmbient
    ambientΓ restriction restriction_forget forgetAmbient)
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

/-- Action on the tensor sheaf by the image of the base section. -/
public def formsAction (i : ℕ) :
    Γ(S.S.scheme, ⊤) →+* End (tensorDifferentialFormsSheaf F i) :=
  mapAction (presheafToSheaf (smallTopology S) AddCommGrpCat.{u+1})
    (presheafAction (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) i))

/-- The scalar action agrees with that on sections before sheafification. -/
public theorem formsAction_apply (i : ℕ) (r : Γ(S.S.scheme, ⊤)) (B : CrystallineThickening S)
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

/-- The sheaf differential respects the action on tensor sections. -/
public theorem differential_comm (hF : F.IsQuasicoherentOnSite) (i : ℕ)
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

private theorem zero_comm (F : SheafOfModules.{u} (structureSheaf S)) (a : Γ(S.S.scheme, ⊤)) :
    (formsAction F 0 a).asHom ≫ (tensorDifferentialFormsSheafZeroIso S F).hom =
      (tensorDifferentialFormsSheafZeroIso S F).hom ≫
        (toAbelianSheaf S).map (baseSmul S a ((moduleULift S).obj F)) := by
  let z := (tensorDifferentialFormsZeroIso (F.val : PresheafOfModules.{u} P)).hom
  let z' : tensorFormsULift F 0 ⟶ (abelianSheaf F).obj :=
    Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map z)
      AddCommGrpCat.uliftFunctor.{u+1,u}
  let J := smallTopology S
  let e := isoSheafify J (abelianSheaf F).property
  have hz : (tensorDifferentialFormsSheafZeroIso S F).hom.hom =
      sheafifyMap J z' ≫ e.inv :=
    congrArg (sheafifyMap J z' ≫ ·) ((sheafToPresheaf J AddCommGrpCat.{u+1}).map_preimage _)
  have hunit : toSheafify J (tensorFormsULift F 0) ≫
      (tensorDifferentialFormsSheafZeroIso S F).hom.hom = z' := by
    rw [hz, ← Category.assoc, ← toSheafify_naturality J z', Category.assoc]
    exact (congrArg (z' ≫ ·) e.hom_inv_id).trans (Category.comp_id z')
  let g := (presheafAction (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) 0) a).asHom
  have hg : toSheafify J (tensorFormsULift F 0) ≫ (formsAction F 0 a).asHom.hom =
      g ≫ toSheafify J (tensorFormsULift F 0) := (toSheafify_naturality J g).symm
  refine Sheaf.hom_ext (sheafify_hom_ext J _ _ (abelianSheaf F).property ?_)
  change toSheafify J (tensorFormsULift F 0) ≫ (formsAction F 0 a).asHom.hom ≫
      (tensorDifferentialFormsSheafZeroIso S F).hom.hom =
    toSheafify J (tensorFormsULift F 0) ≫ (tensorDifferentialFormsSheafZeroIso S F).hom.hom ≫ _
  erw [← Category.assoc, hg, Category.assoc, hunit, ← Category.assoc, hunit]
  refine NatTrans.ext (funext fun X => AddCommGrpCat.ext fun x => ULift.ext ?_)
  exact (z.app X).hom.map_smul ((baseRingHom S a).val X) x.down

local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "V" => underlying A (smallTopology S)

/-- Tensor sheaf with the base action. -/
@[expose] public def forms (F : SheafOfModules.{u} (structureSheaf S)) (i : ℕ) :
    Sheaf (smallTopology S) (ModuleCat.{u+1} A) :=
  bundle (formsAction F i)

/-- The linear differential of the crystal. -/
@[expose] public def d (hF : F.IsQuasicoherentOnSite) (i : ℕ) : forms F i ⟶ forms F (i+1) :=
  bundleHom (crystalDeRhamDifferential hF i) (differential_comm hF i)

/-- The linear resolution before extension to integer degrees. -/
@[expose] public def natComplex (hF : F.IsQuasicoherentOnSite) :
    CochainComplex (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) ℕ :=
  CochainComplex.of (forms F) (d hF) fun i =>
    (forgetAction.{u+1} (smallTopology S) A).map_injective (by
      rw [Functor.map_comp, Functor.map_zero]
      exact crystalDeRhamDifferential_comp hF i)

private def term (F : SheafOfModules.{u} (structureSheaf S)) :
    Sheaf (smallTopology S) (ModuleCat.{u+1} A) :=
  (coefficients S).obj ((moduleULift S).obj F)

private def projection (hF : F.IsQuasicoherentOnSite) :
    natComplex hF ⟶
      (CochainComplex.single₀ (Sheaf (smallTopology S) (ModuleCat.{u+1} A))).obj (term F) :=
  (CochainComplex.toSingle₀Equiv _ _).symm
    (bundleHom (tensorDifferentialFormsSheafZeroIso S F).hom (zero_comm F))

private def natForget (hF : F.IsQuasicoherentOnSite) :
    ((V).mapHomologicalComplex _).obj (natComplex hF) ≅ (crystalDeRhamSheafData hF).natComplex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : i + 1 = j)
    simp only [Functor.mapHomologicalComplex_obj_d, Iso.refl_hom, natComplex,
      CrystalDeRhamSheafData.natComplex, CochainComplex.of_d]
    rfl)

private theorem projection_forget (hF : F.IsQuasicoherentOnSite) :
    ((V).mapHomologicalComplex _).map (projection hF) ≫
        ((HomologicalComplex.singleMapHomologicalComplex V (ComplexShape.up ℕ) 0).app
          (term F)).hom =
      (natForget hF).hom ≫ (crystalDeRhamSheafData hF).natTruncation := by
  refine (CochainComplex.toSingle₀Equiv _ _).injective ?_
  change (tensorDifferentialFormsSheafZeroIso S F).hom ≫
    ((HomologicalComplex.singleMapHomologicalComplex V (ComplexShape.up ℕ) 0).hom.app
      (term F)).f 0 = 𝟙 _ ≫ (tensorDifferentialFormsSheafZeroIso S F).hom
  refine (congrArg ((tensorDifferentialFormsSheafZeroIso S F).hom ≫ ·)
    (HomologicalComplex.singleMapHomologicalComplex_hom_app_self V
      (ComplexShape.up ℕ) 0 (term F))).trans ?_
  simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    Category.id_comp]
  rfl

/-- The crystalline de Rham complex with its base action, extended by zero. -/
@[expose] public def complex (hF : F.IsQuasicoherentOnSite) :
    CochainComplex.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) :=
  ⟨(natComplex hF).extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- The linear coefficient sheaf in degree zero, in the same indexing convention. -/
private def single (F : SheafOfModules.{u} (structureSheaf S)) :
    CochainComplex.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) :=
  ⟨((CochainComplex.single₀ (Sheaf (smallTopology S) (ModuleCat.{u+1} A))).obj (term F)).extend
      ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- The degree-zero projection from the de Rham complex to the crystal. -/
private def truncation (hF : F.IsQuasicoherentOnSite) : complex hF ⟶ single F :=
  ObjectProperty.homMk (HomologicalComplex.extendMap (projection hF) ComplexShape.embeddingUpNat)

/-- Forgetting gives exactly the abelian 07LM complex up to extension by zero. -/
public def complexForget (hF : F.IsQuasicoherentOnSite) :
    (V).mapCochainComplexPlus.obj (complex hF) ≅ (crystalDeRhamSheafData hF).complexPlus :=
  ObjectProperty.isoMk _ ((HomologicalComplex.mapHomologicalComplexExtendIso V
      (natComplex hF) ComplexShape.embeddingUpNat).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (natForget hF))

/-- Forgetting the two readings of the sheaf in degree zero. -/
private def singleForget (F : SheafOfModules.{u} (structureSheaf S)) :
    (V).mapCochainComplexPlus.obj (single F) ≅
      sheafPlusComplex S (CrystalDeRhamSheafData.singleComplex (F := F)) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.mapHomologicalComplexExtendIso V
      ((CochainComplex.single₀ (Sheaf (smallTopology S) (ModuleCat.{u+1} A))).obj (term F))
      ComplexShape.embeddingUpNat).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex V (ComplexShape.up ℕ) 0).app (term F)))

/-- The linear truncation recovers the actual 07LM truncation. -/
private theorem truncation_forget (hF : F.IsQuasicoherentOnSite) :
    (V).mapCochainComplexPlus.map (truncation hF) ≫ (singleForget F).hom =
      (complexForget hF).hom ≫ sheafPlusTruncation S (crystalDeRhamSheafData hF).complex
        (CrystalDeRhamSheafData.singleComplex (F := F)) (crystalDeRhamSheafData hF).truncation := by
  refine ObjectProperty.hom_ext _ ?_
  change ((V).mapHomologicalComplex _).map (HomologicalComplex.extendMap
      (projection hF) ComplexShape.embeddingUpNat) ≫
    (HomologicalComplex.mapHomologicalComplexExtendIso V
      ((CochainComplex.single₀ (Sheaf (smallTopology S) (ModuleCat.{u+1} A))).obj (term F))
      ComplexShape.embeddingUpNat).inv ≫
    HomologicalComplex.extendMap ((HomologicalComplex.singleMapHomologicalComplex
      V (ComplexShape.up ℕ) 0).app (term F)).hom ComplexShape.embeddingUpNat =
    ((HomologicalComplex.mapHomologicalComplexExtendIso V
      (natComplex hF) ComplexShape.embeddingUpNat).inv ≫
      HomologicalComplex.extendMap (natForget hF).hom ComplexShape.embeddingUpNat) ≫
    HomologicalComplex.extendMap (crystalDeRhamSheafData hF).natTruncation
      ComplexShape.embeddingUpNat
  rw [← Category.assoc, HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc, Category.assoc, ← HomologicalComplex.extendMap_comp,
    ← HomologicalComplex.extendMap_comp, projection_forget]
  congr 1

/-- The derived object associated to the linear single complex. -/
private def singleIso (F : SheafOfModules.{u} (structureSheaf S)) :
    (Plus.singleFunctor (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) 0).obj
        ((coefficients S).obj ((moduleULift S).obj F)) ≅
      Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (single F)) :=
  (Functor.singleFunctorPlusIsoCompQh 0).app _ ≪≫
    Plus.Qh.mapIso (ObjectProperty.isoMk _ ((HomotopyCategory.quotient _ _).mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (term F) 0 0 rfl).symm))

end

section

variable (S)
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
private def resolutionForget : Plus.Qh.obj ((V).mapHomotopyCategoryPlus.obj K) ≅ Plus.Qh.obj K' :=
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
private def sectionsForget : (W).obj ((RF).obj (Plus.Qh.obj K)) ≅ (RG).obj (Plus.Qh.obj K') :=
  (forgetCris S).app K ≪≫ (RG).mapIso (resolutionForget S)

private def singleSectionsForget :
    (W).obj ((RF).obj (Plus.Qh.obj K₀)) ≅ (RG).obj (Plus.Qh.obj K₀') :=
  (forgetCris S).app K₀ ≪≫ (RG).mapIso (degreeZeroForget S)

/-- The map to the degree-zero term after applying linear crystalline sections. -/
private def augmentation : (RF).obj (Plus.Qh.obj K) ⟶ (RF).obj (Plus.Qh.obj K₀) :=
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
private instance augmentation_isIso : IsIso (augmentation S) := by
  have : IsIso ((RG).map (Plus.Qh.map τ')) :=
    (C).isIso_derivedGlobalSections_map_truncation
      (satisfiesVanishingHypotheses_of_isQuasicoherentOnSite O hO).1
      (satisfiesVanishingHypotheses_of_isQuasicoherentOnSite O hO).2
  apply reflectIso
  have : IsIso ((W).map (augmentation S) ≫ (singleSectionsForget S).hom) := by
    rw [augmentation_square]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (singleSectionsForget S).hom

/-- On derived crystalline sections the presentations agree via the two
actual degree-zero projections. -/
public def sectionsIso :
    (RF).obj (Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (Linear.complex hO))) ≅
      (RF).obj (Plus.Qh.obj K) :=
  asIso (Linear.augmentation S) ≪≫
    (RF).mapIso ((Linear.singleIso O).symm ≪≫ singleIso O) ≪≫ (asIso (augmentation S)).symm

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.Model
