module

public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusNatIsoGlue
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons

/-!
Computation of derived functor comparisons on a bounded below complex.
We use the comparison between the two localizations throughout.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition.Coefficient

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E]

local notation:max "on" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "mh" F:arg => Functor.mapHomotopyCategoryPlus F
local notation:max "un" F:arg => Functor.rightDerivedFunctorPlusUnith F
local notation:max "rf" F:arg => Functor.rightDerivedFunctorPlus F
local notation:max "df" F:arg => Functor.mapDerivedCategoryPlus F
local notation:max "fac" F:arg => Functor.mapDerivedCategoryPlusFactorsh F
local notation:max "cf" F:arg => Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus F
local notation:max "loc" L:arg => Iso.app (quotientCompQhIso _) L
local notation:max "q" X:arg => Functor.obj (HomotopyCategory.Plus.quotient _) X

private theorem single_hom (X : A) :
    Plus.ι.map ((Plus.singleFunctorIsoCompQh A 0).hom.app X) =
      (loc ((CochainComplex.singleFunctor A 0).obj X)).inv := by
  change Plus.ι.map (Plus.ι.preimage _) = _
  rw [Functor.map_preimage]
  change 𝟙 _ ≫ (singleFunctorIsoCompQh A 0).hom.app X ≫
    Qh.map (𝟙 _) ≫ 𝟙 _ = _
  erw [Qh.map_id, Category.id_comp, Category.comp_id, Category.comp_id]
  exact Category.comp_id _

private theorem single_hom' (X : A) :
    (Functor.singleFunctorPlusIsoCompQh 0).hom.app X =
      (Plus.singleFunctorIsoCompQh A 0).hom.app X := by
  apply Plus.ι.map_injective
  rw [single_hom]
  change Plus.ι.map (Plus.ι.preimage _) = _
  rw [Functor.map_preimage]
  exact Category.comp_id _

/-- The two localizations of the single object have inverse comparison maps. -/
public theorem single_inv_hom (X : A) :
    (Functor.singleFunctorPlusIsoCompQh 0).inv.app X ≫
      (Plus.singleFunctorIsoCompQh A 0).hom.app X = 𝟙 _ := by
  rw [← single_hom', Iso.inv_hom_id_app]

private theorem qhHom_eq (X : A) (K : CochainComplex.Plus A)
    (i : (CochainComplex.singleFunctor A 0).obj X ⟶ K.obj) :
    Plus.ι.map (Plus.qhHomMk X K.property i) =
      Q.map i ≫ (loc K.obj).inv := by
  rw [Plus.qhHomMk, Functor.map_comp, single_hom]
  exact ((quotientCompQhIso A).inv.naturality i).symm

/-- The two comparisons of a termwise image with the localization agree. -/
public theorem localization (F : A ⥤ B) [F.Additive] (K : CochainComplex.Plus A) :
    (F.mapHomologicalComplexQhIso K.property).hom =
      (loc ((on F).obj K.obj)).hom := by
  erw [Functor.mapHomologicalComplexQhIso, Iso.trans_hom,
    Functor.mapIso_hom, show ((F.mapHomotopyCategoryFactors _).app K.obj).hom = 𝟙 _ from rfl,
    Qh.map_id, Category.id_comp]

section Exact

variable (C : A ⥤ B) [C.Additive] [PreservesFiniteLimits C] [PreservesFiniteColimits C]

/-- Scalar change through the homotopy category, expressed using the direct localization. -/
public theorem factors (K : CochainComplex.Plus A) :
    (loc ((on C).obj K.obj)).inv ≫ Plus.ι.map ((fac C).inv.app (q K)) =
      C.mapDerivedCategoryFactors.inv.app K.obj ≫
        C.mapDerivedCategory.map (loc K.obj).inv := by
  have h := Stacks.DerivedCategoryComparisons.mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom C K.obj
  have eq : (C.mapDerivedCategoryFactorsh.app
        ((HomotopyCategory.quotient _ _).obj K.obj) ≪≫ loc ((on C).obj K.obj)) =
      C.mapDerivedCategory.mapIso (loc K.obj) ≪≫ C.mapDerivedCategoryFactors.app K.obj :=
    Iso.ext h
  exact congrArg Iso.inv eq

variable [EnoughInjectives A]

open CategoryTheory.Functor in
/-- The derived unit agrees with the localization isomorphism for exact functors. -/
public theorem unit_exact (K : HomotopyCategory.Plus A) :
    (un C).app K ≫ (cf C).hom.app (Plus.Qh.obj K) = (fac C).inv.app K := by
  have : IsIso C.rightDerivedFunctorPlusUnith :=
    isIso_rightDerivedFunctorPlusUnit_of_preservesHomology C
  have : Localization.Lifting (DerivedCategory.Plus.Qh (C := A))
      (HomotopyCategory.Plus.quasiIso A)
      (C.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) C.rightDerivedFunctorPlus :=
    ⟨(asIso C.rightDerivedFunctorPlusUnith).symm⟩
  have : IsIso (C.rightDerivedFunctorPlusUnith.app K) :=
    NatIso.isIso_app_of_isIso C.rightDerivedFunctorPlusUnith K
  have h : (cf C).hom.app (Plus.Qh.obj K) =
        CategoryTheory.inv ((un C).app K) ≫ (fac C).inv.app K := by
    simp only [rightDerivedFunctorPlusIsoMapDerivedCategoryPlus, Localization.liftNatIso_hom,
      Localization.liftNatTrans_app]
    rw [Iso.symm_hom, asIso_inv, NatIso.isIso_inv_app, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp]
    rfl
  rw [h, IsIso.hom_inv_id_assoc]

/-- Comparison of scalar change of a single object and its degree-zero complex. -/
@[expose] public def singleChange : Plus.singleFunctor _ 0 ⋙ df C ≅ C ⋙ Plus.singleFunctor _ 0 :=
  (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
  (C.mapDerivedCategorySingleFunctor 0)

/-- Scalar change carries maps out of a single complex to the localized maps. -/
public theorem exact_single (X : A) (K : CochainComplex.Plus A)
    (i : (CochainComplex.singleFunctor A 0).obj X ⟶ K.obj) :
    (singleChange C).hom.app X ≫ Plus.qhHomMk (C.obj X) (C.mapCochainComplexPlus.obj K).property
        ((C.mapCochainComplexSingleFunctor 0).inv.app X ≫ (on C).map i) =
      (df C).map (Plus.qhHomMk X K.property i) ≫ (fac C).hom.app (q K) := by
  apply (cancel_epi ((singleChange C).inv.app X)).mp
  apply (cancel_mono ((fac C).inv.app (q K))).mp
  erw [Iso.inv_hom_id_app_assoc, Category.assoc ((singleChange C).inv.app X), Category.assoc ((df C).map _),
    Iso.hom_inv_id_app, Category.comp_id]
  apply Plus.ι.map_injective
  erw [Functor.map_comp, Functor.map_comp _ ((singleChange C).inv.app X),
    qhHom_eq (C.obj X) (C.mapCochainComplexPlus.obj K)
      ((C.mapCochainComplexSingleFunctor 0).inv.app X ≫ (on C).map i), Category.assoc]
  erw [factors C K]
  have he : Plus.ι.map ((singleChange C).inv.app X) =
      (C.mapDerivedCategorySingleFunctor 0).inv.app X := by
    exact NatTrans.congr_app ((TStructure.t.plus.fullyFaithfulι.whiskeringRight A).map_preimage
      (X := C ⋙ Plus.singleFunctor B 0) (Y := Plus.singleFunctor A 0 ⋙ df C)
      (C.mapDerivedCategorySingleFunctor 0).inv) X
  rw [he]
  change _ = _ ≫ C.mapDerivedCategory.map (Plus.ι.map (Plus.qhHomMk X K.property i))
  have hn := C.mapDerivedCategoryFactors.inv.naturality i
  dsimp only [Functor.comp_map] at hn
  erw [qhHom_eq X K i, Q.map_comp, C.mapDerivedCategory.map_comp, Category.assoc, ← Category.assoc (Q.map ((on C).map i)),
    hn, ← Category.assoc, ← C.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app,
    Category.assoc ((C.mapDerivedCategorySingleFunctor 0).inv.app X),
    Iso.hom_inv_id_app_assoc, Category.assoc]
  rfl

end Exact
end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition.Coefficient
