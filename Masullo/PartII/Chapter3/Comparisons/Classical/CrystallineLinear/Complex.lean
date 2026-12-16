module

public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Derived
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.Equation07LP
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
The base-linear complex of a crystal and its augmentation to degree zero.
The calculations with the affine connection and extension by zero adapt
StacksFrontier.SmallSite.CrystalDeRhamLinear07MW and CrystalConnectionCrisDeRham
to the available 07LP interface. We need only the differential of the crystal
on the affine-over-affine subsite.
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

private def forms (F : SheafOfModules.{u} (structureSheaf S)) (i : ℕ) :
    Sheaf (smallTopology S) (ModuleCat.{u+1} A) :=
  bundle (formsAction F i)

private def d (hF : F.IsQuasicoherentOnSite) (i : ℕ) : forms F i ⟶ forms F (i+1) :=
  bundleHom (crystalDeRhamDifferential hF i) (differential_comm hF i)

private def natComplex (hF : F.IsQuasicoherentOnSite) :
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
def complex (hF : F.IsQuasicoherentOnSite) :
    CochainComplex.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) :=
  ⟨(natComplex hF).extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- The linear coefficient sheaf in degree zero, in the same indexing convention. -/
def single (F : SheafOfModules.{u} (structureSheaf S)) :
    CochainComplex.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) :=
  ⟨((CochainComplex.single₀ (Sheaf (smallTopology S) (ModuleCat.{u+1} A))).obj (term F)).extend
      ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- The degree-zero projection from the de Rham complex to the crystal. -/
def truncation (hF : F.IsQuasicoherentOnSite) : complex hF ⟶ single F :=
  ObjectProperty.homMk (HomologicalComplex.extendMap (projection hF) ComplexShape.embeddingUpNat)

/-- Forgetting gives exactly the abelian 07LM complex up to extension by zero. -/
def complexForget (hF : F.IsQuasicoherentOnSite) :
    (V).mapCochainComplexPlus.obj (complex hF) ≅ (crystalDeRhamSheafData hF).complexPlus :=
  ObjectProperty.isoMk _ ((HomologicalComplex.mapHomologicalComplexExtendIso V
      (natComplex hF) ComplexShape.embeddingUpNat).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (natForget hF))

/-- Forgetting the two readings of the sheaf in degree zero. -/
def singleForget (F : SheafOfModules.{u} (structureSheaf S)) :
    (V).mapCochainComplexPlus.obj (single F) ≅
      sheafPlusComplex S (CrystalDeRhamSheafData.singleComplex (F := F)) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.mapHomologicalComplexExtendIso V
      ((CochainComplex.single₀ (Sheaf (smallTopology S) (ModuleCat.{u+1} A))).obj (term F))
      ComplexShape.embeddingUpNat).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex V (ComplexShape.up ℕ) 0).app (term F)))

/-- The linear truncation recovers the actual 07LM truncation. -/
theorem truncation_forget (hF : F.IsQuasicoherentOnSite) :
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
def singleIso (F : SheafOfModules.{u} (structureSheaf S)) :
    (Plus.singleFunctor (Sheaf (smallTopology S) (ModuleCat.{u+1} A)) 0).obj
        ((coefficients S).obj ((moduleULift S).obj F)) ≅
      Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (single F)) :=
  (Functor.singleFunctorPlusIsoCompQh 0).app _ ≪≫
    Plus.Qh.mapIso (ObjectProperty.isoMk _ ((HomotopyCategory.quotient _ _).mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (term F) 0 0 rfl).symm))

section

open HomologicalComplex
local notation "emb" => ComplexShape.embeddingUpNat

/-- Transporting a base scalar across the forgetful isomorphism gives the
extension by zero of an endomorphism of the abelian de Rham complex.
On every sheafification unit it multiplies the tensor by the section
of the base scalar on that thickening. -/
theorem complexForget_action (hF : F.IsQuasicoherentOnSite) (r : A) :
    ∃ a : (crystalDeRhamSheafData hF).natComplex ⟶ (crystalDeRhamSheafData hF).natComplex,
      (∀ (i : ℕ) (B : CrystallineThickening S)
        (x : (tensorDifferentialForms (F.val : PresheafOfModules.{u} P) i).obj (op B)),
        (a.f i).hom.app (op B)
            ((toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B) (ULift.up x)) =
          (toSheafify (smallTopology S) (tensorFormsULift F i)).app (op B)
            (ULift.up ((show (P).obj (op B) from (baseRingHom S r).val (op B)) • x))) ∧
      ∀ j : ℤ, (action ((complex hF).obj.X j) r).asHom ≫ (complexForget hF).hom.hom.f j =
        (complexForget hF).hom.hom.f j ≫ (extendMap a emb).f j := by
  let α : V ⟶ V :=
    { app M := (action M r).asHom
      naturality := fun _ _ f => Sheaf.hom_ext (NatTrans.ext (funext fun X =>
        ModuleCat.smul_naturality (f.hom.app X) r)) }
  let b := (α.mapHomologicalComplex _).app (natComplex hF)
  let e := natForget hF
  let a := e.inv ≫ b ≫ e.hom
  refine ⟨a, ?_, ?_⟩
  · intro i B x
    have ha : a.f i = (formsAction F i r).asHom := by
      change 𝟙 _ ≫ (formsAction F i r).asHom ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.comp_id]
    rw [ha]
    exact formsAction_apply F i r B x
  · have he : b ≫ e.hom = e.hom ≫ a := (e.hom_inv_id_assoc _).symm
    let q := mapHomologicalComplexExtendIso V (natComplex hF) emb
    have h : (α.mapHomologicalComplex _).app ((natComplex hF).extend emb) ≫
        q.inv ≫ extendMap e.hom emb = (q.inv ≫ extendMap e.hom emb) ≫ extendMap a emb := by
      rw [← Category.assoc, mapHomologicalComplexExtendIso_inv_naturality_functor,
        Category.assoc, Category.assoc, ← extendMap_comp, ← extendMap_comp, he]
    intro j
    exact congrArg (fun g => g.f j) h

/-- Extension by zero of the single term is the usual single complex. -/
def singleExtension (E : SheafOfModules.{u} (structureSheaf S)) :
    (single E).obj ≅ (CochainComplex.singleFunctor _ 0).obj
      ((coefficients S).obj ((moduleULift S).obj E)) :=
  extendSingleIso emb (term E) 0 0 rfl

/-- Localization of the single-term identification. -/
theorem singleIso_inv (E : SheafOfModules.{u} (structureSheaf S)) :
    (singleIso E).inv =
      Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk (single E).property
        (CochainComplex.plus_singleFunctor_obj _) (singleExtension E).hom) ≫
      (Functor.singleFunctorPlusIsoCompQh 0).inv.app ((coefficients S).obj ((moduleULift S).obj E)) := by rfl

/-- Evaluation of an extension by zero after forgetting coefficients. -/
theorem extend_forget_zero {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D] (G : C ⥤ D)
    [G.PreservesZeroMorphisms] (K : CochainComplex C ℕ) (L : CochainComplex D ℕ)
    (e : (G.mapHomologicalComplex _).obj K ⟶ L) :
    ((mapHomologicalComplexExtendIso G K emb).inv ≫ extendMap e emb).f 0 ≫
      (L.extendXIso emb (i := 0) (i' := 0) rfl).hom =
      G.map (K.extendXIso emb (i := 0) (i' := 0) rfl).hom ≫ e.f 0 := by
  let f := mapHomologicalComplexExtendIso G K emb
  have h : f.hom.f 0 ≫ f.inv.f 0 = 𝟙 _ := congrArg (fun φ => φ.f 0) f.hom_inv_id
  apply (cancel_epi (f.hom.f 0)).mp
  rw [comp_f, ← Category.assoc, ← Category.assoc, h, Category.id_comp,
    extendMap_f e emb (i := 0) (i' := 0) rfl, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, show f.hom.f 0 = _ from mapHomologicalComplexExtendIso_hom_f G K emb
      (i := 0) (i' := 0) rfl, Category.assoc, ← Category.assoc (G.map _), ← G.map_comp,
    Iso.inv_hom_id, G.map_id, Category.id_comp]

/-- The projection identifies the degree zero term with the lifted crystal. -/
theorem truncation_singleExtension (hF : F.IsQuasicoherentOnSite) :
    (V).map ((truncation hF).hom.f 0) ≫ (V).map ((singleExtension F).hom.f 0) =
      (complexForget hF).hom.hom.f 0 ≫
        ((crystalDeRhamSheafData hF).natComplex.extendXIso emb (i := 0) (i' := 0) rfl).hom ≫
        (tensorDifferentialFormsSheafZeroIso S F).hom := by
  have h := extend_forget_zero V (natComplex hF) _ (natForget hF).hom
  erw [← Category.assoc, show (complexForget hF).hom.hom.f 0 ≫ _ = _ from h]
  change (V).map ((extendMap (projection hF) emb).f 0) ≫
    (V).map ((extendSingleIso emb (term F) 0 0 rfl).hom.f 0) = _
  erw [← Functor.map_comp, extendMap_f _ emb (i := 0) (i' := 0) rfl, extendSingleIso_hom_f]
  simp only [singleObjXSelf, singleObjXIsoOfEq,
    Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  erw [show (natForget hF).hom.f 0 = 𝟙 _ from rfl]
  erw [Category.id_comp]
  rfl

end

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
