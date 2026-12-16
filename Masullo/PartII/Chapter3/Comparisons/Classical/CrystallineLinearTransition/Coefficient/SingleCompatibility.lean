module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Lifted
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Change
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficients

/-! The transition on injections of the structure crystal. -/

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

private theorem glue {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (U : A ⥤ C) (W : B ⥤ C) {X Y Z : A} {X' Y' Z' : B}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {k' : X' ⟶ Z'}
    {a : U.obj X ⟶ W.obj X'} {b : U.obj Y ⟶ W.obj Y'} {c : U.obj Z ⟶ W.obj Z'}
    (hk : k = f ≫ g) (hk' : k' = f' ≫ g')
    (hf : U.map f ≫ b = a ≫ W.map f') (hg : U.map g ≫ c = b ≫ W.map g') :
    U.map k ≫ c = a ≫ W.map k' := by
  rw [hk, hk', U.map_comp, W.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S T)))))) (op ⊤))
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r
local notation "V" => underlying R J
local notation "U" => sitePull σ
local notation:max "mc" L:arg => Functor.mapCochainComplexPlus L
local notation:max "M" A:arg => Functor.obj (moduleULift A) (SheafOfModules.unit (structureSheaf A))
local notation:max "C" A:arg => coefficients A
variable (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (ModuleSheaf T) 0).obj (M T)))
  (I₀ : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (ModuleSheaf S) 0).obj (M S)))
local notation "X₁" => (ObjectProperty.FullSubcategory.mk I.cocomplex I.boundedBelow :
  CochainComplex.Plus (ModuleSheaf T))
local notation "X₀" => (ObjectProperty.FullSubcategory.mk I₀.cocomplex I₀.boundedBelow :
  CochainComplex.Plus (ModuleSheaf S))

/-- Naturality on the lifted single terms determines the square with the injective resolutions. -/
theorem unit_resolution_square (ht : ActionCompatible T) (hs : ActionCompatible S)
    (φ : (mc U).obj (single O') ⟶ (mc W).obj (single O))
    (hφ : RestrictsCoefficients σ ht hs φ)
    (a : (U).obj ((C T).obj (M T)) ⟶ (W).obj ((C S).obj (M S)))
    (ha : (V).map a = 𝟙 _)
    (α : (mc U).obj ((mc (C T)).obj X₁) ⟶ (mc W).obj ((mc (C S)).obj X₀))
    (hα : (U).map ((C T).map (I.ι.f 0)) ≫ α.hom.f 0 =
      a ≫ (W).map ((C S).map (I₀.ι.f 0))) :
    (mc U).map (singleResolvedChain T O' I) ≫ α =
      φ ≫ (mc W).map (singleResolvedChain S O I₀) := by
  have h : (U).map ((singleExtension O').hom.f 0) ≫ a =
      φ.hom.f 0 ≫ (W).map ((singleExtension O).hom.f 0) := by
    apply (forgetAction.{u+1} J R).map_injective
    unfold RestrictsCoefficients at hφ
    erw [coefficientUnit_eq, coefficientUnit_eq] at hφ
    erw [Functor.map_comp, Functor.map_comp, ha, Category.comp_id]
    exact hφ.symm
  refine ObjectProperty.hom_ext _ (HomologicalComplex.Hom.ext (funext fun q => ?_))
  by_cases hq : q = 0
  · subst q
    change (U).map ((singleResolvedChain T O' I).hom.f 0) ≫ α.hom.f 0 =
        φ.hom.f 0 ≫ (W).map ((singleResolvedChain S O I₀).hom.f 0)
    exact glue U W (singleResolvedChain_zero T O' I) (singleResolvedChain_zero S O I₀) h hα
  · exact ((U).map_isZero (single_zero T q hq)).eq_of_src _ _

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
