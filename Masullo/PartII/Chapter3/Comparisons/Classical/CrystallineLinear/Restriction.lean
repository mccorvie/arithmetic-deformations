module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Source
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Push

/-!
The derived map from crystalline to ambient sections over the base.
The square after forgetting is checked on injectives by the unit calculation,
then on all complexes by naturality along a quasi-isomorphism.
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

variable {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "G" => globalSections S
local notation "V" => underlying A (smallTopology S)
local notation "F" => crystallineΓ S
local notation "W" => Functor.mapDerivedCategoryPlus (ab A)
local notation "topB" => Opens.grothendieckTopology B.obj.thickening.target.scheme
local notation "H" => CrystallineThickening.ambientGlobalSections B
local notation "R" => CrystallineThickening.abelianAmbientRestriction B
local notation "P" => restrictAmbient B
local notation "V₁" => underlying A topB

/-- Base-linear sections on the Zariski opens of an ambient thickening. -/
@[expose] def ambientΓ : Sheaf topB (ModuleCat.{u+1} A) ⥤ ModuleCat.{u+1} A :=
  sectionsOver.{u+1} (J := topB) A H

local notation "L" => ambientΓ B

instance additiveAmbient : (L).Additive :=
  inferInstanceAs (sectionsOver.{u+1} (J := topB) A H).Additive

instance limitsAmbient : PreservesFiniteLimits V₁ :=
  limitsForget.{u,u,u,u+1} topB A

instance colimitsAmbient : PreservesFiniteColimits V₁ :=
  colimitsForget.{u,u,u,u+1} topB A

instance limitsRestrict : PreservesFiniteLimits P := by
  have hV : (V₁).ReflectsIsomorphisms := reflectsForgetAction.{u+1} topB A
  have hR : ReflectsFiniteLimits V₁ := reflectsFiniteLimits_of_reflectsIsomorphisms V₁
  have : PreservesFiniteLimits (P ⋙ V₁) := inferInstanceAs (PreservesFiniteLimits (V ⋙ R))
  exact preservesFiniteLimits_of_reflects_of_preserves _ V₁

instance colimitsRestrict : PreservesFiniteColimits P := by
  have hV : (V₁).ReflectsIsomorphisms := reflectsForgetAction.{u+1} topB A
  have hR : ReflectsFiniteColimits V₁ :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have : PreservesFiniteColimits (P ⋙ V₁) := inferInstanceAs (PreservesFiniteColimits (V ⋙ R))
  exact preservesFiniteColimits_of_reflects_of_preserves _ V₁

-- The site of opens has objects in Type u. The sections are in Type (u+1).
local instance enoughAbAmbient : EnoughInjectives (Sheaf topB AddCommGrpCat.{u+1}) :=
  Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _

private theorem acyclicAmbient (I : Sheaf topB (ModuleCat.{u+1} A)) (h : Injective I) :
    (H).rightAcyclic ((V₁).obj I) := by
  have : CategoryTheory.HasExt.{u+1} (Sheaf topB AddCommGrpCat.{u+1}) :=
    CategoryTheory.hasExt_of_enoughInjectives.{u+1} _
  exact acyclicForget.{u,u,u,u+1} topB A I

/-- The identification of underlying complexes of derived sections on the ambient site. -/
def forgetAmbient :
    (Plus.Qh ⋙ (L).rightDerivedFunctorPlus) ⋙ W ≅
      (V₁).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ (H).rightDerivedFunctorPlus :=
  forgetIso A H (acyclicAmbient B)

private theorem forgetAmbient_unit (K : HomotopyCategory.Plus (Sheaf topB (ModuleCat.{u+1} A))) :
    (W).map ((L).rightDerivedFunctorPlusUnith.app K) ≫ (forgetAmbient B).hom.app K =
      (ab A).mapDerivedCategoryPlusFactorsh.hom.app ((L).mapHomotopyCategoryPlus.obj K) ≫
        (H).rightDerivedFunctorPlusUnith.app ((V₁).mapHomotopyCategoryPlus.obj K) :=
  forgetIso_unit A H (acyclicAmbient B) K

/-- The derived restriction, defined over the base before passing to D⁺(Ab). -/
def restriction :
    Plus.Qh ⋙ (F).rightDerivedFunctorPlus ⟶
      (P).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ (L).rightDerivedFunctorPlus :=
  push P (restrictSections B : F ⟶ P ⋙ L)

private def abelianRestriction :
    Plus.Qh ⋙ (G).rightDerivedFunctorPlus ⟶
      (R).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ (H).rightDerivedFunctorPlus :=
  push R (CrystallineThickening.globalSectionsToAmbient B)

private def commute :
    (V).mapHomotopyCategoryPlus ⋙ (R).mapHomotopyCategoryPlus ≅
      (P).mapHomotopyCategoryPlus ⋙ (V₁).mapHomotopyCategoryPlus :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    obtain ⟨X, rfl⟩ := X.quotient_obj_surjective
    obtain ⟨Y, rfl⟩ := Y.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (HomotopyCategory.Plus.quotient _).map_surjective f
    rfl)

local notation "uC" => Functor.rightDerivedFunctorPlusUnith F
local notation "uL" => Functor.rightDerivedFunctorPlusUnith L
local notation "uH" => Functor.rightDerivedFunctorPlusUnith H
local notation "s" => Functor.mapHomotopyCategoryPlusNatTrans (restrictSections B : F ⟶ P ⋙ L)
local notation "s'" => Functor.mapHomotopyCategoryPlusNatTrans
  (CrystallineThickening.globalSectionsToAmbient B)

section

private theorem compose_left {C D : Type*} [Category C] [Category D] (U : C ⥤ D)
    {X Y Z T : C} {M N : D} (a : X ⟶ Y) (b : Y ⟶ Z) (f : X ⟶ T) (d : T ⟶ Z)
    (c : U.obj Z ⟶ N) (e : U.obj T ⟶ M) (g : M ⟶ N)
    (h : a ≫ b = f ≫ d) (i : U.map d ≫ c = e ≫ g) :
    U.map a ≫ U.map b ≫ c = U.map f ≫ e ≫ g := by
  rw [← Category.assoc, ← U.map_comp, h, U.map_comp, Category.assoc, i]

private theorem compose_right {C : Type*} [Category C] {X Y Z M N T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ T} {d : X ⟶ M} {e : M ⟶ Z} {f : M ⟶ N}
    {g : N ⟶ T} (h : a ≫ b = d ≫ e) (i : e ≫ c = f ≫ g) :
    a ≫ b ≫ c = d ≫ f ≫ g := by rw [← Category.assoc, h, Category.assoc, i]

private theorem unit_left
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A))) :
    (W).map ((uC).app K) ≫ (W).map ((restriction B).app K) ≫
        (forgetAmbient B).hom.app ((P).mapHomotopyCategoryPlus.obj K) =
      (W).map (Plus.Qh.map ((s).app K)) ≫
        (ab A).mapDerivedCategoryPlusFactorsh.hom.app
          ((L).mapHomotopyCategoryPlus.obj ((P).mapHomotopyCategoryPlus.obj K)) ≫
        (uH).app ((V₁).mapHomotopyCategoryPlus.obj ((P).mapHomotopyCategoryPlus.obj K)) := by
  have hp : (uC).app K ≫ (restriction B).app K =
      Plus.Qh.map ((s).app K) ≫ (uL).app ((P).mapHomotopyCategoryPlus.obj K) :=
    push_unit P (restrictSections B : F ⟶ P ⋙ L) K
  exact compose_left W _ _ _ _ _ _ _ hp (forgetAmbient_unit B ((P).mapHomotopyCategoryPlus.obj K))

private theorem unit_right
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A))) :
    (W).map ((uC).app K) ≫ (forgetCris S).hom.app K ≫
        (abelianRestriction B).app ((V).mapHomotopyCategoryPlus.obj K) =
      (ab A).mapDerivedCategoryPlusFactorsh.hom.app ((F).mapHomotopyCategoryPlus.obj K) ≫
        Plus.Qh.map ((s').app ((V).mapHomotopyCategoryPlus.obj K)) ≫
          (uH).app ((R).mapHomotopyCategoryPlus.obj ((V).mapHomotopyCategoryPlus.obj K)) := by
  have hq := push_unit R (CrystallineThickening.globalSectionsToAmbient B)
    ((V).mapHomotopyCategoryPlus.obj K)
  exact compose_right (forgetCris_unit S K) hq

private theorem unit_naturality
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A))) :
    (W).map (Plus.Qh.map ((s).app K)) ≫
        (ab A).mapDerivedCategoryPlusFactorsh.hom.app
          ((L).mapHomotopyCategoryPlus.obj ((P).mapHomotopyCategoryPlus.obj K)) =
      (ab A).mapDerivedCategoryPlusFactorsh.hom.app ((F).mapHomotopyCategoryPlus.obj K) ≫
        Plus.Qh.map ((s').app ((V).mapHomotopyCategoryPlus.obj K)) := by
  have hm := (ab A).mapDerivedCategoryPlusFactorsh.hom.naturality ((s).app K)
  dsimp only [Functor.comp_map] at hm
  refine hm.trans ?_
  refine congrArg (_ ≫ ·) (congrArg Plus.Qh.map ?_)
  obtain ⟨X, rfl⟩ := K.quotient_obj_surjective
  rfl

private theorem square_injective
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A)))
    (hK : ∀ n, Injective (K.obj.as.X n)) :
    (W).map ((restriction B).app K) ≫ (forgetAmbient B).hom.app ((P).mapHomotopyCategoryPlus.obj K) =
      (forgetCris S).hom.app K ≫ (abelianRestriction B).app ((V).mapHomotopyCategoryPlus.obj K) := by
  have hsub : IsIso ((uC).app K) := by infer_instance
  apply (cancel_epi ((W).map ((uC).app K))).1
  erw [unit_left, unit_right, ← Category.assoc, unit_naturality, Category.assoc]
  rfl

end

private theorem square :
    Functor.whiskerRight (restriction B) W ≫
        Functor.whiskerLeft (P).mapHomotopyCategoryPlus (forgetAmbient B).hom =
      (forgetCris S).hom ≫
        Functor.whiskerLeft (V).mapHomotopyCategoryPlus (abelianRestriction B) ≫
        Functor.whiskerRight (commute B).hom (Plus.Qh ⋙ (H).rightDerivedFunctorPlus) := by
  refine compareOnInjectives _ _ ?_ ?_
  · intro K M i hi
    have hiP : IsIso (Plus.Qh.map ((P).mapHomotopyCategoryPlus.map i)) :=
      (NatIso.isIso_map_iff (P).mapDerivedCategoryPlusFactorsh i).mp
        ((P).mapDerivedCategoryPlus.map_isIso (Plus.Qh.map i))
    have hiV : IsIso (Plus.Qh.map ((V₁).mapHomotopyCategoryPlus.map
        ((P).mapHomotopyCategoryPlus.map i))) :=
      (NatIso.isIso_map_iff (V₁).mapDerivedCategoryPlusFactorsh
        ((P).mapHomotopyCategoryPlus.map i)).mp
        ((V₁).mapDerivedCategoryPlus.map_isIso
          (Plus.Qh.map ((P).mapHomotopyCategoryPlus.map i)))
    exact (H).rightDerivedFunctorPlus.map_isIso (Plus.Qh.map
      ((V₁).mapHomotopyCategoryPlus.map ((P).mapHomotopyCategoryPlus.map i)))
  · intro K hK
    have hc : (Plus.Qh ⋙ (H).rightDerivedFunctorPlus).map ((commute B).hom.app K) = 𝟙 _ :=
      (Plus.Qh ⋙ (H).rightDerivedFunctorPlus).map_id _
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    erw [hc, Category.comp_id]
    exact square_injective B K hK

/-- Derived base-linear restriction forgets to the Stacks map on cohomology
classes, with its specified factorization through homotopy complexes. -/
theorem restriction_forget
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A))) :
    (W).map ((restriction B).app K) ≫
        (forgetAmbient B).hom.app ((P).mapHomotopyCategoryPlus.obj K) =
      (forgetCris S).hom.app K ≫
        (CrystallineThickening.derivedGlobalSectionsToAmbient B).app
          (Plus.Qh.obj ((V).mapHomotopyCategoryPlus.obj K)) ≫
        (CrystallineThickening.derivedAmbientGlobalSectionsFunctor B).map
          ((CrystallineThickening.derivedAmbientRestrictionFactorsh B).hom.app
            ((V).mapHomotopyCategoryPlus.obj K)) := by
  have hc : (Plus.Qh ⋙ (H).rightDerivedFunctorPlus).map ((commute B).hom.app K) = 𝟙 _ :=
    (Plus.Qh ⋙ (H).rightDerivedFunctorPlus).map_id _
  have h := NatTrans.congr_app (square B) K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  erw [hc, Category.comp_id, abelianRestriction, push_abelian] at h
  exact h

/-- The derived restriction agrees with restriction of compatible families
on the units, for every bounded below complex. -/
theorem restriction_unit
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) (ModuleCat.{u+1} A))) :
    (uC).app K ≫ (restriction B).app K =
      Plus.Qh.map ((s).app K) ≫ (uL).app ((P).mapHomotopyCategoryPlus.obj K) :=
  push_unit P (restrictSections B : F ⟶ P ⋙ L) K

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
