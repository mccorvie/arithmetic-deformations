module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Smooth
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Step

/-!
Smooth restriction for the explicit complex. The underlying isomorphism
of abelian complexes suffices for invertibility, even when no linear
identification of the two presentations is given.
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

private theorem transfer_iff {C : Type*} [Category* C] {X Y Z W : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ W} {d : W ⟶ Z}
    (e : a ≫ b = c ≫ d) (hb : IsIso b) (hc : IsIso c) : IsIso a ↔ IsIso d := by
  constructor
  · intro h
    have : IsIso (c ≫ d) := e ▸ inferInstanceAs (IsIso (a ≫ b))
    exact IsIso.of_isIso_comp_left c d
  · intro h
    have : IsIso (a ≫ b) := e.symm ▸ inferInstanceAs (IsIso (c ≫ d))
    exact IsIso.of_isIso_comp_right a b

open CrystallineThickening

variable {S : GlobalCrystallineSituation.{u}} (A : CrystallineThickening S)
local notation "D" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "JS" => smallTopology S
local notation "U" => underlying D JS
local notation "P" => restrictAmbient A
local notation "L" => abelianAmbientRestriction A
local notation "β" => globalSectionsToAmbient A
local notation "F" => crystallineΓ S
local notation:max "mh" X:arg => Functor.mapHomotopyCategoryPlus X
local notation "W" => Functor.mapDerivedCategoryPlus (ab D)

local instance enoughModelOpen : EnoughInjectives
    (Sheaf (Opens.grothendieckTopology A.obj.thickening.target.scheme) AddCommGrpCat.{u+1}) :=
  Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _

private theorem restriction_iff (K : HomotopyCategory.Plus (Sheaf JS (ModuleCat.{u+1} D))) :
    IsIso ((restriction A).app K) ↔ IsIso ((push L β).app ((mh U).obj K)) := by
  have e := restriction_forget A K
  erw [← push_abelian] at e
  have eq := transfer_iff e ((forgetAmbient A).app ((mh P).obj K)).isIso_hom
    ((forgetCris S).app K).isIso_hom
  exact ⟨fun h => eq.mp ((W).map_isIso _), fun h => reflectIso _ (eq.mpr h)⟩

local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "q" => HomotopyCategory.Plus.quotient _
local notation "K₀" => Functor.obj q (complex hO)
local notation "K₁" => Functor.obj q (model hO)
variable (B : Situation07MW S)
local notation "C" => Situation07MW.crystallineThickening B

/-- Smooth restriction on the explicit linear presentation is invertible. -/
theorem model_push_isIso :
    IsIso ((push (restrictAmbient C)
      (restrictSections C : F ⟶ restrictAmbient C ⋙ ambientΓ C)).app K₁) := by
  have : IsIso ((resolutionIso S).hom ≫ (restriction C).app K₀) := comparison_isIso B
  have h := (restriction_iff C K₀).mp (IsIso.of_isIso_comp_left (resolutionIso S).hom _)
  let i : (mh U).obj K₀ ≅ (mh U).obj K₁ :=
    (HomotopyCategory.Plus.quotient _).mapIso ((complexForget hO) ≪≫ (modelForget hO).symm)
  exact push_isIso C K₁ ((restriction_iff C K₁).mpr
    ((NatTrans.isIso_app_iff_of_iso _ i).mp h))

/-- Derived sections of the linear resolution on the crystalline site. -/
@[expose] def modelSiteSections (S : GlobalCrystallineSituation.{u}) :
    Plus (ModuleCat.{u+1} Γ(S.S.scheme, ⊤)) :=
  (crystallineΓ S).rightDerivedFunctorPlus.obj (Plus.Qh.obj
    ((HomotopyCategory.Plus.quotient _).obj
      (model (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)))))

/-- Compare the explicit resolution on the crystalline site with its
restriction to the smooth lifting. -/
@[expose] def modelRestrictionIso : modelSiteSections S ≅ modelSections C :=
  @asIso _ _ _ _ ((push (restrictAmbient C)
    (restrictSections C : F ⟶ restrictAmbient C ⋙ ambientΓ C)).app K₁) (model_push_isIso B)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
