module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Ambient

/-!
Restriction of scalars in linear derived sections. The scalar map need not
be flat. Acyclicity is proved via the underlying abelian sheaf as in
Sec5b_CrystallineLinear_Source.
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

section
universe t v
variable {C : Type t} [Category.{v} C] (J : GrothendieckTopology C)
  {R D : Type u} [CommRing R] [CommRing D] (r : R →+* D)
  [UnivLE.{max t v, u+1}]

/-- Restrict the action on each module of sections. -/
@[expose] def scalars : Sheaf J (ModuleCat.{u+1} D) ⥤ Sheaf J (ModuleCat.{u+1} R) where
  obj E := ⟨E.obj ⋙ ModuleCat.restrictScalars r,
    reflectSheaf _ ((underlying D J).obj E).property⟩
  map f := ObjectProperty.homMk (Functor.whiskerRight f.hom _)
  map_id _ := rfl
  map_comp _ _ := rfl

instance additiveScalars : (scalars J r).Additive where
  map_add := by intros; rfl

variable [HasSheafify J AddCommGrpCat.{u+1}]
  [PreservesFiniteLimits (underlying D J)] [PreservesFiniteColimits (underlying D J)]
  [PreservesFiniteLimits (underlying R J)] [PreservesFiniteColimits (underlying R J)]

theorem exactScalars :
    PreservesFiniteLimits (scalars J r) ∧ PreservesFiniteColimits (scalars J r) := by
  let V := underlying R J
  have : V.ReflectsIsomorphisms := reflectsForgetAction.{u+1} J R
  have : ReflectsFiniteLimits V := reflectsFiniteLimits_of_reflectsIsomorphisms V
  have : ReflectsFiniteColimits V :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have : PreservesFiniteLimits (scalars J r ⋙ V) :=
    inferInstanceAs (PreservesFiniteLimits (underlying D J))
  have : PreservesFiniteColimits (scalars J r ⋙ V) :=
    inferInstanceAs (PreservesFiniteColimits (underlying D J))
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ V,
    preservesFiniteColimits_of_reflects_of_preserves _ V⟩

variable (G : Sheaf J AddCommGrpCat.{u+1} ⥤ AddCommGrpCat.{u+1}) [G.Additive]

/-- Scalar restriction commutes with sections before deriving. -/
@[expose] def scalarIso : scalars J r ⋙ sectionsOver R G ≅
    sectionsOver D G ⋙ ModuleCat.restrictScalars r :=
  NatIso.ofComponents (fun _E => ModuleCat.isoMk (Iso.refl _) fun _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm)
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable [PreservesFiniteLimits G] [EnoughInjectives (Sheaf J (ModuleCat.{u+1} R))]
  [EnoughInjectives (Sheaf J (ModuleCat.{u+1} D))]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u+1})]

theorem acyclic_scalars
    (hR : ∀ I, Injective I → G.rightAcyclic ((underlying R J).obj I))
    (hD : ∀ I, Injective I → G.rightAcyclic ((underlying D J).obj I))
    (I : Sheaf J (ModuleCat.{u+1} D)) (h : Injective I) :
    (sectionsOver R G).rightAcyclic ((scalars J r).obj I) := by
  let V := underlying R J
  refine (sectionsOver R G).le_rightAcyclic (fun X => G.rightAcyclic (V.obj X))
    (fun X => ⟨Injective.under X, hR _ inferInstance, Injective.ι X, inferInstance⟩)
    ?_ _ (hD I h)
  intro L hL h₁ h₂
  obtain ⟨h₃, hm⟩ := ((G.rightAcyclic_and_shortExact_map_of_shortExact (L.map V)
    (hL.map_of_exact V)).2.1 h₁ h₂)
  exact ⟨h₃, ShortExact.reflects_shortExact_of_faithful
    (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat) hm⟩

/-- Linear derived sections commute with restriction of scalars, on every
bounded below complex, given the acyclicity of underlying injectives. -/
@[expose] def sectionsScalarsIso
    (hR : ∀ I, Injective I → G.rightAcyclic ((underlying R J).obj I))
    (hD : ∀ I, Injective I → G.rightAcyclic ((underlying D J).obj I)) :
    (scalars J r).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ (sectionsOver R G).rightDerivedFunctorPlus ≅
      (Plus.Qh ⋙ (sectionsOver D G).rightDerivedFunctorPlus) ⋙
        (ModuleCat.restrictScalars r).mapDerivedCategoryPlus :=
  have := (exactScalars J r).1
  have := (exactScalars J r).2
  Functor.isoWhiskerRight (scalars J r).mapDerivedCategoryPlusFactorsh.symm
      (sectionsOver R G).rightDerivedFunctorPlus ≪≫
    Functor.isoWhiskerLeft Plus.Qh
      (Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
        (scalars J r) (ModuleCat.restrictScalars r) (sectionsOver D G) (sectionsOver R G)
        (scalarIso J r G) (acyclic_scalars J r G hR hD))

/-- Evaluation of the scalar change isomorphism. -/
@[expose] def sectionsScalars
    (hR : ∀ I, Injective I → G.rightAcyclic ((underlying R J).obj I))
    (hD : ∀ I, Injective I → G.rightAcyclic ((underlying D J).obj I))
    (X : HomotopyCategory.Plus (Sheaf J (ModuleCat.{u+1} D))) :
    (sectionsOver R G).rightDerivedFunctorPlus.obj
        (Plus.Qh.obj ((scalars J r).mapHomotopyCategoryPlus.obj X)) ≅
      (ModuleCat.restrictScalars r).mapDerivedCategoryPlus.obj
        ((sectionsOver D G).rightDerivedFunctorPlus.obj (Plus.Qh.obj X)) :=
  (sectionsScalarsIso J r G hR hD).app X

end

section

variable {X : TopCat.{u}} (R : Type u) [CommRing R]
local notation "J" => Opens.grothendieckTopology X

local instance enoughAb : EnoughInjectives (Sheaf J AddCommGrpCat.{u+1}) :=
  Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _

local instance additiveAbOpens : (Sheaf.Γ J AddCommGrpCat.{u+1}).Additive :=
  Stacks.Cohomology.GlobalSections.additive_Γ.{u+1,u,u} J

theorem acyclic_opens (I : Sheaf J (ModuleCat.{u+1} R)) (h : Injective I) :
    (Sheaf.Γ J AddCommGrpCat.{u+1}).rightAcyclic ((underlying R J).obj I) := by
  have : CategoryTheory.HasExt.{u+1} (Sheaf J AddCommGrpCat.{u+1}) :=
    CategoryTheory.hasExt_of_enoughInjectives.{u+1} _
  exact acyclicForget.{u,u,u,u+1} J R I

end

section
variable {R D : Type u} [CommRing R] [CommRing D] (r : R →+* D)
variable {S : GlobalCrystallineSituation.{u}} (A : CrystallineThickening S)
local notation "J" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation "G" => CrystallineThickening.ambientGlobalSections A

/-- Base change of the action in ambient derived sections. -/
@[expose] def ambientScalars (Y : HomotopyCategory.Plus (Sheaf J (ModuleCat.{u+1} D))) :
    (sectionsOver R G).rightDerivedFunctorPlus.obj
        (Plus.Qh.obj ((scalars J r).mapHomotopyCategoryPlus.obj Y)) ≅
      (ModuleCat.restrictScalars r).mapDerivedCategoryPlus.obj
        ((sectionsOver D G).rightDerivedFunctorPlus.obj (Plus.Qh.obj Y)) := by
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u+1}) :=
    Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _
  have : PreservesFiniteLimits (underlying R J) := limitsForget.{u,u,u,u+1} J R
  have : PreservesFiniteColimits (underlying R J) := colimitsForget.{u,u,u,u+1} J R
  have : PreservesFiniteLimits (underlying D J) := limitsForget.{u,u,u,u+1} J D
  have : PreservesFiniteColimits (underlying D J) := colimitsForget.{u,u,u,u+1} J D
  exact sectionsScalars J r G (acyclic_opens R) (acyclic_opens D) Y

end
end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
