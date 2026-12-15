module

public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleUniverseComparison
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.AmbientRestrictionDerived
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
Base coefficients for the two sites in 07LP. We lift the abelian sections functor
by its action on endomorphisms. This keeps the restriction map on global sections
definitionally the one used in 07LP. Compare StacksFrontier's `EndActionLift`,
`ModuleSheafSideConditions` and `BaseLinearSheaves`.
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

section Sites

universe w v r t

variable {C : Type t} [Category.{v} C] (J : GrothendieckTopology C)
  (R : Type r) [Ring R]

/-- Sheaf composition at the coefficient universe of the complexes. -/
theorem composeModules [UnivLE.{max t v, w}] :
    J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) :=
  hasSheafCompose_of_preservesLimitsOfSize (J := J)
    (F := forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})

/-- Sheafification for base modules, also when the site has smaller homs. -/
theorem sheafifyModules [UnivLE.{max t v, w}] :
    HasSheafify J (ModuleCat.{w} R) := by
  have : PreservesFilteredColimitsOfSize.{max t v, max t v} (forget AddCommGrpCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w, max t v, max t v} _
  have h (Y : C) : PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget (ModuleCat.{w} R)) :=
    comp_preservesColimitsOfShape
      (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) (forget AddCommGrpCat.{w})
  exact HasSheafify.mk' J _ (plusPlusAdjunction J _)

attribute [local instance high] composeModules sheafifyModules

/-- Sheaves of modules on either site admit injective resolutions. -/
theorem enoughModules [UnivLE.{max t v, w}] [UnivLE.{r, w}] [Small.{w} C]
    [HasCoproducts.{v} (ModuleCat.{w} R)] [HasCoproducts.{t} (ModuleCat.{w} R)] :
    EnoughInjectives (Sheaf J (ModuleCat.{w} R)) := by
  have : IsGrothendieckAbelian.{w} (ModuleCat.{w} R) :=
    { ab5OfSize := ⟨fun D _ _ => HasExactColimitsOfShape.domain_of_functor D
        (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})⟩ }
  exact Sheaf.enoughInjectives_of_small.{w, w, v, t, max r (w+1)} J (ModuleCat.{w} R)

variable [J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]

/-- Forget the action on the sections of each object of the site. -/
@[expose] def forgetAction : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf J AddCommGrpCat.{w} :=
  sheafCompose J (forget₂ (ModuleCat R) AddCommGrpCat)

instance additiveForgetAction : (forgetAction.{w} J R).Additive where
  map_add := by intros; rfl

instance faithfulForgetAction : (forgetAction.{w} J R).Faithful :=
  inferInstanceAs (sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).Faithful

instance reflectsForgetAction : (forgetAction.{w} J R).ReflectsIsomorphisms :=
  inferInstanceAs (sheafCompose J
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).ReflectsIsomorphisms

variable {R J}

/-- Applying an additive functor to an action. -/
@[expose] def mapAction {B D : Type*} [Category* B] [Category* D] [Preadditive B] [Preadditive D]
    (G : B ⥤ D) [G.Additive] {X : B} (a : R →+* End X) : R →+* End (G.obj X) where
  toFun r := .of (G.map (a r).asHom)
  map_one' := by rw [map_one]; exact End.ext (G.map_id X)
  map_mul' r s := by rw [map_mul]; exact End.ext (G.map_comp _ _)
  map_zero' := by rw [map_zero]; exact End.ext (G.map_zero X X)
  map_add' r s := by rw [map_add]; exact End.ext G.map_add

/-- The action of the base ring on the underlying abelian sheaf. -/
@[expose] def action (F : Sheaf J (ModuleCat.{w} R)) :
    R →+* End ((forgetAction J R).obj F) where
  toFun a := .of (ObjectProperty.homMk
    (Functor.whiskerLeft F.obj (ModuleCat.smulNatTrans R a).asHom))
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

/-- The action on abelian global sections makes them an actual module. -/
@[expose] def sectionsOver (R : Type r) [Ring R]
    [J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]
    (G : Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) [G.Additive] :
    Sheaf J (ModuleCat.{w} R) ⥤ ModuleCat.{w} R where
  obj F := ModuleCat.mkOfSMul (mapAction G (action F))
  map {F H} f := ModuleCat.homMk (G.map ((forgetAction J R).map f)) fun a => by
    change G.map _ ≫ G.map (action H a).asHom = G.map (action F a).asHom ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    apply congrArg G.map
    refine Sheaf.hom_ext (NatTrans.ext (funext fun X => ?_))
    exact ModuleCat.smul_naturality (f.hom.app X) a
  map_id F := (forget₂ (ModuleCat.{w} R) AddCommGrpCat).map_injective
    ((forgetAction J R ⋙ G).map_id F)
  map_comp f g := (forget₂ (ModuleCat.{w} R) AddCommGrpCat).map_injective
    ((forgetAction J R ⋙ G).map_comp f g)

instance additiveSectionsOver (G : Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) [G.Additive] :
    (sectionsOver R G).Additive where
  map_add := by
    intros
    apply (forget₂ (ModuleCat.{w} R) AddCommGrpCat).map_injective
    rw [(forget₂ (ModuleCat.{w} R) AddCommGrpCat).map_add]
    exact (forgetAction J R ⋙ G).map_add

end Sites

section Bundle

universe v r w t
variable {C : Type t} [Category.{v} C] {J : GrothendieckTopology C} {R : Type r} [Ring R]

/-- Bundle a sheaf with a given action without changing the underlying abelian groups. -/
@[expose] def bundle {F : Sheaf J AddCommGrpCat.{w}} (a : R →+* End F) :
    Sheaf J (ModuleCat.{w} R) where
  obj :=
    { obj X := ModuleCat.mkOfSMul
        (mapAction ((sheafToPresheaf J AddCommGrpCat) ⋙
          (evaluation _ _).obj X) a)
      map f := ModuleCat.homMk (F.obj.map f) fun r => (a r).asHom.hom.naturality f
      map_id X := (forget₂ (ModuleCat.{w} R) AddCommGrpCat).map_injective (F.obj.map_id X)
      map_comp f g := (forget₂ (ModuleCat.{w} R) AddCommGrpCat).map_injective (F.obj.map_comp f g) }
  property := Presheaf.isSheaf_of_isSheaf_comp J _
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat) F.property

/-- Equivariant abelian sheaf homomorphisms as module sheaf homomorphisms. -/
@[expose] def bundleHom {F G : Sheaf J AddCommGrpCat.{w}} {a : R →+* End F}
    {b : R →+* End G} (f : F ⟶ G)
    (h : ∀ r, (a r).asHom ≫ f = f ≫ (b r).asHom) :
    bundle a ⟶ bundle b :=
  ObjectProperty.homMk
    { app X := ModuleCat.homMk (f.hom.app X) fun r =>
        NatTrans.congr_app (congrArg (fun g => g.hom) (h r).symm) X
      naturality _ _ g := (forget₂ (ModuleCat.{w} R) AddCommGrpCat).map_injective
        (f.hom.naturality g) }

/-- Detect the sheaf condition on underlying groups. -/
theorem reflectSheaf (P : Cᵒᵖ ⥤ ModuleCat.{w} R)
    (h : Presheaf.IsSheaf J (P ⋙ forget₂ (ModuleCat R) AddCommGrpCat)) :
    Presheaf.IsSheaf J P :=
  Presheaf.isSheaf_of_isSheaf_comp J _ (forget₂ (ModuleCat.{w} R) AddCommGrpCat) h

end Bundle

attribute [local instance high] composeModules sheafifyModules enoughModules

section Site

variable (S : GlobalCrystallineSituation.{u})
/-- Restrict the structure sheaf action to the base, object by object. -/
@[expose] def coefficients :
    ModuleSheaf S ⥤ Sheaf (smallTopology S) (ModuleCat.{u+1} Γ(S.S.scheme, ⊤)) where
  obj F := bundle (mapAction (toAbelianSheaf S) (baseSmulRingHom S F))
  map {F G} f := bundleHom ((toAbelianSheaf S).map f) fun a => by
    change (toAbelianSheaf S).map (baseSmul S a F) ≫ _ =
      _ ≫ (toAbelianSheaf S).map (baseSmul S a G)
    rw [← Functor.map_comp, ← Functor.map_comp, baseSmul, baseSmul,
      Stacks.Cohomology.SiteModules.comp_globalSmul]
  map_id _ := rfl
  map_comp _ _ := rfl

instance additiveCoefficients : (coefficients S).Additive where
  map_add := by intros; rfl

variable {S} (B : CrystallineThickening S)
local notation "topB" => Opens.grothendieckTopology B.obj.thickening.target.scheme

/-- Restrict the module sheaf to the opens of the ambient thickening. -/
@[expose] def restrictAmbient :
    Sheaf (smallTopology S) (ModuleCat.{u+1} Γ(S.S.scheme, ⊤)) ⥤
      Sheaf topB (ModuleCat.{u+1} Γ(S.S.scheme, ⊤)) where
  obj F := ⟨(CrystallineThickening.restrictOpenFunctor B).op ⋙ F.obj,
    reflectSheaf ((CrystallineThickening.restrictOpenFunctor B).op ⋙ F.obj)
      ((CrystallineThickening.abelianAmbientRestriction B).obj
        ((forgetAction.{u+1} (smallTopology S) Γ(S.S.scheme, ⊤)).obj F)).property⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft _ f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance additiveRestrictAmbient : (restrictAmbient B).Additive where
  map_add := by intros; rfl

/-- The module map induced by restricting a compatible family to ambient opens. -/
@[expose] def restrictSections :
    sectionsOver.{u+1} (J := smallTopology S) Γ(S.S.scheme, ⊤) (globalSections S) ⟶
      restrictAmbient B ⋙ sectionsOver.{u+1} (J := topB) Γ(S.S.scheme, ⊤)
        (CrystallineThickening.ambientGlobalSections B) where
  app F := ModuleCat.homMk
    ((CrystallineThickening.globalSectionsToAmbient B).app
      ((forgetAction.{u+1} (smallTopology S) Γ(S.S.scheme, ⊤)).obj F))
    (fun a => ((CrystallineThickening.globalSectionsToAmbient B).naturality
      (action F a).asHom).symm)
  naturality _ _ f := (forget₂ (ModuleCat.{u+1} Γ(S.S.scheme, ⊤)) AddCommGrpCat).map_injective
    ((CrystallineThickening.globalSectionsToAmbient B).naturality
      ((forgetAction.{u+1} (smallTopology S) Γ(S.S.scheme, ⊤)).map f))

end Site

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
