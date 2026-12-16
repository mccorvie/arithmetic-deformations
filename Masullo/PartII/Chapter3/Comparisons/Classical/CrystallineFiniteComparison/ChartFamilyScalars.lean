module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartMap
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartExchangeMap
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Scalar changes for the chart projection. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear Linear.Transition
universe u
attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] composeModules sheafifyModules enoughModules
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (TopologicalSpace.Opens Y)ᵒᵖ)
  {R S : Type u} [CommRing R] [CommRing S] (q : R →+* S)
local notation "J" => Opens.grothendieckTopology Y
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)
local notation "V" => onCharts r S
local notation "V'" => onCharts r R
local notation "U" => scalars J q
attribute [local instance] chartEnough chartConst chartAdd additiveMapΓ

/-- Evaluation and restriction of the scalar action agree on all chart sections. -/
@[expose] def chartCoefficientChange : V ⋙ W ⟶ U ⋙ V' where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

local instance chartCoeffRight : (ModuleCat.restrictScalars.{u+1} q).IsRightAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).isRightAdjoint

local notation "M" => ModuleCat.restrictScalars q
local notation "L" => lim («J» := C)
local notation "G" => Sheaf.Γ J AddCommGrpCat

theorem familyRestriction_scalar (X : Sheaf J (ModuleCat.{u+1} S)) :
    (ModuleCat.restrictScalars q).map ((familyRestriction r S).app X) ≫
        (preservesLimitNatIso («J» := C) M).hom.app ((V).obj X) ≫
          (L).map ((chartCoefficientChange r q).app X) =
      (scalarIso J q (Sheaf.Γ J AddCommGrpCat.{u+1})).inv.app X ≫
        (familyRestriction r R).app ((U).obj X) := by
  apply limit.hom_ext
  intro c
  erw [Category.assoc, Category.assoc, Category.assoc, limMap_π, chartCoefficientChange,
    NatTrans.id_app, Category.comp_id, preservesLimitNatIso_hom_app,
    preservesLimitIso_hom_π, ← Functor.map_comp]
  apply (ab R).map_injective
  change (ab S).map ((familyRestriction r S).app X ≫ limit.π ((V).obj X) c) =
    𝟙 _ ≫ (ab R).map ((familyRestriction r R).app ((U).obj X) ≫ limit.π ((V').obj ((U).obj X)) c)
  rw [Category.id_comp, familyRestriction_π, familyRestriction_π]
  rfl


local notation:max "mh" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "df" P:arg => Functor.mapDerivedCategoryPlus P
local notation:max "rf" P:arg => Functor.rightDerivedFunctorPlus P

private theorem change_is_id (X : HomotopyCategory.Plus (Sheaf J (ModuleCat.{u+1} S))) :
    (chartExchangeMap V V' U W (chartCoefficientChange r q)).app X =
      𝟙 ((mh W).obj ((mh V).obj X)) := by
  erw [chartExchangeMap, NatTrans.comp_app, NatTrans.comp_app,
    (rfl : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (V ⋙ W))).hom.app X = 𝟙 _),
    Category.id_comp, Category.id_comp]
  rfl


/-- Descent of chart sections commutes with ordinary restriction of scalars,
including the specified coefficient action on global sections. -/
theorem chartMap_scalars
    (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (X : HomotopyCategory.Plus (Sheaf J (ModuleCat.{u+1} S))) :
    letI : EnoughInjectives (Sheaf J AddCommGrpCat.{u+1}) :=
      Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _
    have : PreservesFiniteLimits (underlying R J) := limitsForget.{u,u,u,u+1} J R
    have : PreservesFiniteColimits (underlying R J) := colimitsForget.{u,u,u,u+1} J R
    have : PreservesFiniteLimits (underlying S J) := limitsForget.{u,u,u,u+1} J S
    have : PreservesFiniteColimits (underlying S J) := colimitsForget.{u,u,u,u+1} J S
    (chartScalarsIso C q).inv.app ((mh V).obj X) ≫ (chartMap r R hf).app ((mh U).obj X) =
      (df M).map ((chartMap r S hf).app X) ≫
        (sectionsScalars J q (Sheaf.Γ J AddCommGrpCat.{u+1})
          (acyclic_opens R) (acyclic_opens S) X).inv := by
  let : EnoughInjectives (Sheaf J AddCommGrpCat.{u+1}) :=
    Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _
  have : PreservesFiniteLimits (underlying R J) := limitsForget.{u,u,u,u+1} J R
  have : PreservesFiniteColimits (underlying R J) := colimitsForget.{u,u,u,u+1} J R
  have : PreservesFiniteLimits (underlying S J) := limitsForget.{u,u,u,u+1} J S
  have : PreservesFiniteColimits (underlying S J) := colimitsForget.{u,u,u,u+1} J S
  let H := ModuleCat.restrictScalars.{u+1} q
  let W₀ := (Functor.whiskeringRight C _ _).obj H
  have : H.IsLeftAdjoint := (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} q).isLeftAdjoint
  have : PreservesFiniteLimits W₀ := (chartWhiskerFinite C H).1
  have : PreservesFiniteColimits W₀ := (chartWhiskerFinite C H).2
  have := (exactScalars J q).1
  have := (exactScalars J q).2
  let B := Sheaf.Γ J AddCommGrpCat.{u+1}
  let F := sectionsOver.{u+1} («J» := J) S B
  let F' := sectionsOver.{u+1} («J» := J) R B
  let T := lim («J» := C) (C := ModuleCat.{u+1} S)
  let T' := lim («J» := C) (C := ModuleCat.{u+1} R)
  let a : U ⋙ F' ≅ F ⋙ H := scalarIso J q B
  let b : W₀ ⋙ T' ≅ T ⋙ H := (preservesLimitNatIso H).symm
  have he := chartDescent_exchange F V T (familyRestriction r S) F' V' T'
    (familyRestriction r R) U W₀ H a b (chartExchangeMap V V' U W₀ (chartCoefficientChange r q))
    (familyRestriction_isIso r S hf) (chartInjective r S hf) (familyRestriction_isIso r R hf)
    (chartInjective r R hf) (acyclic_scalars J q B (acyclic_opens R) (acyclic_opens S))
    (fun I _ => chartRestriction_acyclic q I)
    (chartExchange_square F V T (familyRestriction r S) F' V' T' (familyRestriction r R)
      U W₀ H a b (chartCoefficientChange r q) (familyRestriction_scalar r q)) X
  erw [change_is_id, Plus.Qh.map_id, T'.rightDerivedFunctorPlus.map_id, Category.id_comp] at he
  exact he

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
