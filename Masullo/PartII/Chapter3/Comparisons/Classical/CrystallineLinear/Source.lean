module

import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Resolution
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Complex
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Derived
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomologyComparison
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-!
Comparing the original module-valued crystalline sections with the sections
of the linear complex concentrated in degree zero. The action on compatible
families is checked by evaluation over every thickening.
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

section

variable (S : GlobalCrystallineSituation.{u})

local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))

/-- Global sections on the site with the action through Γ of the base. -/
@[expose] def crystallineΓ :
    Sheaf (smallTopology S) (ModuleCat.{u+1} A) ⥤ ModuleCat.{u+1} A :=
  sectionsOver.{u+1} (J := smallTopology S) A (globalSections S)

instance additiveCris : (crystallineΓ S).Additive :=
  inferInstanceAs (sectionsOver.{u+1} (J := smallTopology S) A (globalSections S)).Additive

local notation "G" => globalSections S
local notation "V" => underlying A (smallTopology S)
local notation "F" => crystallineΓ S
local notation "W" => Functor.mapDerivedCategoryPlus (ab A)

instance limitsUnderlying : PreservesFiniteLimits V :=
  limitsForget.{u,u+1,u,u+1} (smallTopology S) A

instance colimitsUnderlying : PreservesFiniteColimits V :=
  colimitsForget.{u,u+1,u,u+1} (smallTopology S) A

/-- The acyclicity input for the crystalline site in the required universe. -/
theorem acyclicCris (I : Sheaf (smallTopology S) (ModuleCat.{u+1} A)) (h : Injective I) :
    (G).rightAcyclic ((V).obj I) :=
  acyclicForget.{u,u+1,u,u+1} (smallTopology S) A I

/-- The functorial forgetful identification on crystalline complexes. -/
def forgetCris :
    (Plus.Qh ⋙ (F).rightDerivedFunctorPlus) ⋙ W ≅
      (V).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ (G).rightDerivedFunctorPlus :=
  forgetIso A G (acyclicCris S)

/-- Its unit is the canonical derived sections unit on abelian sheaves. -/
theorem forgetCris_unit (K : HomotopyCategory.Plus
    (Sheaf (smallTopology S) (ModuleCat.{u+1} A))) :
    (W).map ((F).rightDerivedFunctorPlusUnith.app K) ≫ (forgetCris S).hom.app K =
      (ab A).mapDerivedCategoryPlusFactorsh.hom.app ((F).mapHomotopyCategoryPlus.obj K) ≫
        (G).rightDerivedFunctorPlusUnith.app ((V).mapHomotopyCategoryPlus.obj K) :=
  forgetIso_unit A G (acyclicCris S) K

private theorem acyclic_coefficients (M : ModuleSheaf S) (h : Injective M) :
    (F).rightAcyclic ((coefficients S).obj M) := by
  have hac : (G).rightAcyclic ((toAbelianSheaf S).obj M) := by
    rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
    rintro (_ | n) hn
    · exact False.elim ((lt_irrefl 0) hn)
    exact ((toAbelianSheaf S ⋙ G).isZero_rightDerived_obj_injective_succ n M).of_iso
      ((abelianComparisonIso S (n+1)).app M).symm
  refine (F).le_rightAcyclic (fun X => (G).rightAcyclic ((V).obj X))
    (fun X => ⟨Injective.under X, acyclicCris S _ inferInstance, Injective.ι X, inferInstance⟩)
    ?_ _ hac
  intro K hK h₁ h₂
  obtain ⟨h₃, hm⟩ := ((G).rightAcyclic_and_shortExact_map_of_shortExact (K.map V)
    (hK.map_of_exact V)).2.1 h₁ h₂
  exact ⟨h₃, ShortExact.reflects_shortExact_of_faithful
    (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat) hm⟩

-- Compatible families and the limit in abelian groups.
private def evaluation (M : ModuleSheaf S) : Cone ((toAbelianSheaf S).obj M).obj where
  pt := (baseModuleGlobalSections S ⋙ ab A).obj M
  π :=
    { app X := AddCommGrpCat.ofHom
        { toFun := fun s : M.sections => s.eval X
          map_add' := fun _ _ => rfl
          map_zero' := rfl }
      naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
        (M.val.sections_property s f).symm) }

private def evaluationLimit (M : ModuleSheaf S) : IsLimit (evaluation S M) where
  lift c := AddCommGrpCat.ofHom
    { toFun := fun x => M.val.sectionsMk (fun X => c.π.app X x)
        (fun _ _ f => ConcreteCategory.congr_hom (c.w f) x)
      map_add' := fun _ _ => PresheafOfModules.sections_ext _ _ fun X => (c.π.app X).hom.map_add _ _
      map_zero' := PresheafOfModules.sections_ext _ _ fun X => (c.π.app X).hom.map_zero }
  fac _ _ := rfl
  uniq _ _ he := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    PresheafOfModules.sections_ext _ _ fun X => ConcreteCategory.congr_hom (he X) x)

private def evaluationIso (M : ModuleSheaf S) :
    (baseModuleGlobalSections S ⋙ ab A).obj M ≅ (toAbelianSheaf S ⋙ G).obj M :=
  (evaluationLimit S M).conePointUniqueUpToIso (Sheaf.isLimitConeΓ _)

private theorem evaluation_naturality {M N : ModuleSheaf S} (f : M ⟶ N) :
    (baseModuleGlobalSections S ⋙ ab A).map f ≫ (evaluationIso S N).hom =
      (evaluationIso S M).hom ≫ (toAbelianSheaf S ⋙ G).map f := by
  apply (Sheaf.isLimitConeΓ ((toAbelianSheaf S).obj N)).hom_ext
  intro X
  have he (L : ModuleSheaf S) :
      (evaluationIso S L).hom ≫ Sheaf.ΓRes ((toAbelianSheaf S).obj L) X =
        (evaluation S L).π.app X :=
    IsLimit.conePointUniqueUpToIso_hom_comp (evaluationLimit S L) (Sheaf.isLimitConeΓ _) X
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (he N)).trans ?_)
  symm
  refine (Category.assoc _ _ _).trans ((congrArg ((evaluationIso S M).hom ≫ ·)
    (Sheaf.ΓRes_naturality ((toAbelianSheaf S).map f) X)).trans ?_)
  rw [← Category.assoc, he]
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)

private def sectionsIso : baseModuleGlobalSections S ≅ coefficients S ⋙ F :=
  NatIso.ofComponents (fun M => ModuleCat.isoMk (evaluationIso S M) fun a =>
    (evaluation_naturality S (baseSmul S a M)).symm) fun f =>
      (ab A).map_injective (evaluation_naturality S f)

end

section Single

-- The forgetful functor out of structure modules preserves finite colimits by
-- descent from presheaves along the sheafification adjunction.
private theorem descend {A B D : Type*} [Category A] [Category B] [Category D]
    {L : A ⥤ B} {U : B ⥤ A} (adj : L ⊣ U) [IsIso adj.counit] (H : B ⥤ D)
    [HasFiniteColimits A] [PreservesFiniteColimits (L ⋙ H)] : PreservesFiniteColimits H := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  refine ⟨fun _ => ⟨fun {K} => ?_⟩⟩
  let e : (K ⋙ U) ⋙ L ≅ K := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor
  have : PreservesColimit ((K ⋙ U) ⋙ L) H :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit (K ⋙ U)))
      (isColimitOfPreserves (L ⋙ H) (colimit.isColimit (K ⋙ U)))
  exact preservesColimit_of_iso_diagram _ e

variable (S : GlobalCrystallineSituation.{u})
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "G" => globalSections S
local notation "V" => underlying A (smallTopology S)
local notation "F" => crystallineΓ S
local notation "W" => Functor.mapDerivedCategoryPlus (ab A)

private theorem limitsCoefficients : PreservesFiniteLimits (coefficients S) := by
  have hV : (V).ReflectsIsomorphisms := reflectsForgetAction.{u+1} (smallTopology S) A
  have hR : ReflectsFiniteLimits V := reflectsFiniteLimits_of_reflectsIsomorphisms V
  have : PreservesFiniteLimits (coefficients S ⋙ V) :=
    inferInstanceAs (PreservesFiniteLimits (toAbelianSheaf S))
  exact preservesFiniteLimits_of_reflects_of_preserves _ V

private theorem colimitsCoefficients : PreservesFiniteColimits (coefficients S) := by
  let R := SmallSite.structureSheaf S
  have := preservesFiniteColimits_of_natIso
    (PresheafOfModules.sheafificationCompToSheaf.{u+1} (R := R) (𝟙 R.obj)).symm
  have h : PreservesFiniteColimits (toAbelianSheaf S) :=
    descend (PresheafOfModules.sheafificationAdjunction.{u+1} (R := R) (𝟙 R.obj)) _
  have hV : (V).ReflectsIsomorphisms := reflectsForgetAction.{u+1} (smallTopology S) A
  have hR : ReflectsFiniteColimits V :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have : PreservesFiniteColimits (coefficients S ⋙ V) := h
  exact preservesFiniteColimits_of_reflects_of_preserves _ V

private def coefficientsSingle (M : ModuleSheaf S) :
    (coefficients S).rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj M) ≅
      (Plus.singleFunctor _ 0).obj ((coefficients S).obj M) := by
  have := limitsCoefficients S
  have := colimitsCoefficients S
  let e : Plus.singleFunctor _ 0 ⋙ (coefficients S).mapDerivedCategoryPlus ≅
      coefficients S ⋙ Plus.singleFunctor _ 0 :=
    (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
      ((coefficients S).mapDerivedCategorySingleFunctor 0)
  exact ((coefficients S).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus).app _ ≪≫ e.app M

/-- The original module sections of the lifted crystal are computed by its
base-linear single complex. -/
def sourceIso (E : SheafOfModules.{u} (SmallSite.structureSheaf S)) :
    moduleULiftDerivedGlobalSections S E ≅
      (F).rightDerivedFunctorPlus.obj
        (Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (single E))) :=
  (Functor.rightDerivedFunctorPlusNatIso (sectionsIso S)).app _ ≪≫
    (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (coefficients S) F
      (acyclic_coefficients S)).app _ ≪≫
    (F).rightDerivedFunctorPlus.mapIso
      (coefficientsSingle S ((moduleULift S).obj E) ≪≫ singleIso E)

/-- The comparison of compatible families with sections of the coefficient sheaf. -/
def coefficientSectionsIso : baseModuleGlobalSections S ≅ coefficients S ⋙ F :=
  sectionsIso S

section Resolution

open Transition.Coefficient
open CochainComplex.InjectiveResolution

variable (E : SheafOfModules.{u} (SmallSite.structureSheaf S))
local notation "C" => coefficients S
local notation "M" => Functor.obj (moduleULift S) E
local notation "U" => baseModuleGlobalSections S
variable (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (ModuleSheaf S) 0).obj ((moduleULift S).obj E)))
local notation "K" => (ObjectProperty.FullSubcategory.mk (CochainComplex.InjectiveResolution.cocomplex I) (CochainComplex.InjectiveResolution.boundedBelow I) :
  CochainComplex.Plus (ModuleSheaf S))
local notation:max "q" X:arg => Functor.obj (HomotopyCategory.Plus.quotient _) X
local notation "L" => Functor.obj (Functor.mapCochainComplexPlus C) K
local notation:max "rf" H:arg => Functor.rightDerivedFunctorPlus H
local notation:max "un" H:arg => Functor.rightDerivedFunctorPlusUnith H

/-- Evaluation of the sections comparison on compatible families. -/
theorem sectionsIso_eval (N : ModuleSheaf S) (X : (CrystallineThickening S)ᵒᵖ) (s : N.sections) :
    Sheaf.ΓRes ((toAbelianSheaf S).obj N) X ((coefficientSectionsIso S).hom.app N s) = s.eval X :=
  ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (evaluationLimit S N) (Sheaf.isLimitConeΓ _) X) s

/-- The linear single complex identified with the resolution of its coefficients. -/
def singleResolved :
    Plus.Qh.obj (q (single E)) ≅ Plus.Qh.obj (q L) := by
  have := limitsCoefficients S
  have := colimitsCoefficients S
  exact (singleIso E).symm ≪≫ localizedResolution C M I

/-- The actual map of complexes into the base-linear resolution. -/
@[expose] def singleResolvedChain : single E ⟶ L :=
  ObjectProperty.homMk ((singleExtension E).hom ≫
    ((C).mapCochainComplexSingleFunctor 0).inv.app M ≫
      ((C).mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι)

/-- The derived comparison with the resolution localizes the chain map. -/
theorem singleResolved_hom : (singleResolved S E I).hom =
    Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map (singleResolvedChain S E I)) := by
  change (singleIso E).inv ≫ Plus.qhHomMk ((C).obj M) (L).property
    (((C).mapCochainComplexSingleFunctor 0).inv.app M ≫
      ((C).mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι) = _
  erw [singleIso_inv, Plus.qhHomMk, Category.assoc, ← Category.assoc
    ((Functor.singleFunctorPlusIsoCompQh 0).inv.app _), single_inv_hom, Category.id_comp,
    ← Plus.Qh.map_comp, HomotopyCategory.Plus.quotientHomMk_comp]
  rfl

/-- The comparison in degree zero is the inclusion of the lifted crystal. -/
theorem singleResolvedChain_zero :
    (singleResolvedChain S E I).hom.f 0 =
      (singleExtension E).hom.f 0 ≫ (C).map (I.ι.f 0) := by
  change _ ≫ (((C).mapCochainComplexSingleFunctor 0).inv.app M).f 0 ≫
    (C).map (I.ι.f 0) = _
  erw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  change (singleExtension E).hom.f 0 ≫ (𝟙 _ ≫ (C).map (𝟙 M)) ≫ (C).map (I.ι.f 0) = _
  erw [(C).map_id, Category.id_comp]

/-- The localized comparison on an injective resolution of the lifted crystal
computes the very same map as the one defined by derived sections. -/
theorem sourceIso_resolution :
    (un U).app (q K) ≫ (rf U).map (qhIso M I).inv ≫ (sourceIso S E).hom ≫
        (rf F).map (singleResolved S E I).hom =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso (coefficientSectionsIso S)).hom.app (q K)) ≫
        (un F).app (q L) := by
  have := limitsCoefficients S
  have := colimitsCoefficients S
  exact compare_presentation C U F (coefficientSectionsIso S) (acyclic_coefficients S) M I (singleIso E)

end Resolution

end Single

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
