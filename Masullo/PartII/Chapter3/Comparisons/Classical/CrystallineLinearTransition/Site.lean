module

import StacksFrontier.CategoryTheory.Sites.GlobalSections.RestrictionOfGlobalSections

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Change

/-!
The restriction of compatible families along the base-change functor
and the square with evaluation on the opens of the lifting.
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

open CrystallineThickening

section
variable {S : GlobalCrystallineSituation.{u}} (R : Type u) [CommRing R]
    (A : CrystallineThickening S)
local notation "JS" => smallTopology S
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation "V" => underlying R JS
local notation "VA" => underlying R Z
local notation "PA" => ambientAt R A
local notation "G" => abelianAmbientRestriction A

instance limitsAmbientAt : PreservesFiniteLimits PA := by
  have : PreservesFiniteLimits V := limitsForget.{u,u+1,u,u+1} JS R
  have : PreservesFiniteLimits VA := limitsForget.{u,u,u,u+1} Z R
  have : (VA).ReflectsIsomorphisms := reflectsForgetAction.{u+1} Z R
  have : ReflectsFiniteLimits VA := reflectsFiniteLimits_of_reflectsIsomorphisms VA
  have : PreservesFiniteLimits (PA ⋙ VA) := inferInstanceAs (PreservesFiniteLimits (V ⋙ G))
  exact preservesFiniteLimits_of_reflects_of_preserves _ VA

instance colimitsAmbientAt : PreservesFiniteColimits PA := by
  have : PreservesFiniteColimits V := colimitsForget.{u,u+1,u,u+1} JS R
  have : PreservesFiniteColimits VA := colimitsForget.{u,u,u,u+1} Z R
  have : (VA).ReflectsIsomorphisms := reflectsForgetAction.{u+1} Z R
  have : ReflectsFiniteColimits VA :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have : PreservesFiniteColimits (PA ⋙ VA) := inferInstanceAs (PreservesFiniteColimits (V ⋙ G))
  exact preservesFiniteColimits_of_reflects_of_preserves _ VA

/-- Sections on the crystalline site with an arbitrary ring of coefficients. -/
@[expose] def siteΓ (R : Type u) [CommRing R] (S : GlobalCrystallineSituation.{u}) :
    Sheaf (smallTopology S) (ModuleCat.{u+1} R) ⥤ ModuleCat.{u+1} R :=
  sectionsOver.{u+1} (J := smallTopology S) R (globalSections S)

instance additiveSiteΓ : (siteΓ R S).Additive :=
  inferInstanceAs (sectionsOver.{u+1} (J := JS) R (globalSections S)).Additive

/-- Restrict a family of sections to the opens of the thickening,
keeping the action of a specified coefficient ring. -/
@[expose] def restrictAt :
    siteΓ R S ⟶ PA ⋙ sectionsOver.{u+1} (J := Z) R (ambientGlobalSections A) where
  app M := ModuleCat.homMk ((globalSectionsToAmbient A).app ((V).obj M))
    (fun r => ((globalSectionsToAmbient A).naturality (action M r).asHom).symm)
  naturality _ _ f := (ab R).map_injective
    ((globalSectionsToAmbient A).naturality ((V).map f))

end

section
universe v w s t l c

private theorem limit_square {C : Type t} {D : Type s} {E : Type l}
    [Category.{v} C] [Category.{w} D] [Category.{c} E] {M : Type*} [Category* M]
    [HasLimitsOfShape C M] [HasLimitsOfShape D M] [HasLimitsOfShape E M]
    (i : C ⥤ D) (j : D ⥤ E) (k : C ⥤ E) (a : k ⟶ i ⋙ j) (T : E ⥤ M) :
    limit.pre T j ≫ limit.pre (j ⋙ T) i =
      limit.pre T k ≫ limMap (Functor.whiskerRight a T) := by
  apply limit.hom_ext
  intro X
  erw [Category.assoc, Category.assoc, limit.pre_π, limit.pre_π, limMap_π,
    Functor.whiskerRight_app, limit.pre_π_assoc, limit.w]
  rfl

private theorem square_iso {C M : Type*} [Category* C] [Category* M] {D G : C ⥤ M}
    (e : D ≅ G) {X Y : C} (m : X ⟶ Y) {L N P : M} (c : L ⟶ N)
    {P' : M} (d : P' ≅ P) (f : N ⟶ P) (i : P ⟶ G.obj Y) (k : N ⟶ G.obj X)
    (h : f ≫ i = k ≫ G.map m) :
    (c ≫ f ≫ d.inv) ≫ (d.hom ≫ i ≫ e.inv.app Y) =
      (c ≫ k ≫ e.inv.app X) ≫ D.map m := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← e.inv.naturality, ← Category.assoc f, h, Category.assoc]

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S T)))))) (op ⊤))
local notation "V" => underlying R J
local notation "U" => sitePull σ
variable (A : CrystallineThickening S)
local notation "B" => Functor.obj j A
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation "LB" => ambientΓ B
local notation "PB" => restrictAmbient B
local notation "PA" => ambientAt R A

local notation "GA" => ambientGlobalSections A
local notation "FA" => siteΓ R S
local notation "VK" => underlying R K
local notation "VA" => underlying R Z
local notation "F" => crystallineΓ T

instance limitsSitePull : PreservesFiniteLimits U :=
  Functor.preservesFiniteLimits_sheafPushforwardContinuous J K (j) (ModuleCat.{u+1} R)

instance colimitsSitePull : PreservesFiniteColimits U := by
  have : PreservesColimits ((j).sheafPushforwardContinuous (ModuleCat.{u+1} R) J K) :=
    Functor.preservesColimits_sheafPushforwardContinuous (j) (ModuleCat.{u+1} R) J K
  exact inferInstanceAs
    (PreservesFiniteColimits ((j).sheafPushforwardContinuous (ModuleCat.{u+1} R) J K))

private def pre :
    sheafToPresheaf K AddCommGrpCat.{u+1} ⋙ lim ⟶
      ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K) ⋙ sheafToPresheaf J AddCommGrpCat.{u+1} ⋙ lim where
  app M := limit.pre M.obj (j).op
  naturality _ _ φ := limit.map_pre φ.hom (j).op

private def preAb : globalSections T ⟶ ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K) ⋙ globalSections S :=
  (Sheaf.ΓNatIsoLim K AddCommGrpCat.{u+1}).hom ≫ pre σ ≫
    Functor.whiskerLeft (((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K)) (Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}).inv

/-- Restrict a family of sections along the crystalline base-change functor. -/
def siteSections : F ⟶ U ⋙ FA where
  app M := ModuleCat.homMk ((preAb σ).app ((VK).obj M))
    (fun r' => ((preAb σ).naturality (action M r').asHom).symm)
  naturality _ _ f := (ab R).map_injective ((preAb σ).naturality ((VK).map f))

/-- Restricting the linear family first and then evaluating it on a thickening
agrees with evaluation on the original family at the included thickening. -/
theorem siteSections_eval (M : Sheaf K (ModuleCat.{u+1} R)) :
    (ab R).map ((siteSections σ).app M) ≫
        Sheaf.ΓRes ((V).obj ((U).obj M)) (op A) =
      Sheaf.ΓRes ((VK).obj M) (op B) := by
  let X := (VK).obj M
  let Y := ((j).sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).obj X
  change ((Sheaf.ΓNatIsoLim K AddCommGrpCat.{u+1}).hom.app X ≫
      limit.pre X.obj (j).op ≫ (Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}).inv.app Y) ≫
      Sheaf.ΓRes Y (op A) = Sheaf.ΓRes X (op B)
  erw [← Sheaf.ΓNatIsoLim_hom_app_comp_π Y, Category.assoc, Category.assoc (limit.pre X.obj (j).op),
    Iso.inv_hom_id_app_assoc, limit.pre_π, Sheaf.ΓNatIsoLim_hom_app_comp_π]
  rfl

private theorem site_ab (M : Sheaf K (ModuleCat.{u+1} R)) :
    (preAb σ).app ((VK).obj M) ≫
        (globalSectionsToAmbient A).app ((V).obj ((U).obj M)) =
      (globalSectionsToAmbient B).app ((VK).obj M) ≫
        (GA).map ((VA).map ((baseRestriction σ A).app M)) := by
  let E := (VK).obj M
  let m := (VA).map ((baseRestriction σ A).app M)
  exact square_iso (Sheaf.ΓNatIsoLim Z AddCommGrpCat.{u+1}) m
    ((Sheaf.ΓNatIsoLim K AddCommGrpCat.{u+1}).hom.app E)
    ((Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}).app ((V).obj ((U).obj M)))
    (limit.pre E.obj (j).op)
    (limit.pre ((j).op ⋙ E.obj) (restrictOpenFunctor A).op)
    (limit.pre E.obj (restrictOpenFunctor B).op)
    (limit_square (restrictOpenFunctor A).op (j).op (restrictOpenFunctor B).op
      (NatTrans.op (openBaseChange σ A)) E.obj)

/-- The square of linear global section functors before deriving. -/
theorem site_square :
    siteSections σ ≫ Functor.whiskerLeft (U) (restrictAt R A : FA ⟶ PA ⋙ LB) =
      (restrictSections B : F ⟶ PB ⋙ LB) ≫
        Functor.whiskerRight (baseRestriction σ A) (LB) := by
  refine NatTrans.ext (funext fun M => (ab R).map_injective ?_)
  exact site_ab σ A M

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
