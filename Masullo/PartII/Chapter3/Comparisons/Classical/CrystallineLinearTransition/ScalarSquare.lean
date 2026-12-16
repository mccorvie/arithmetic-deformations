module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Exchange
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Site

/-!
Linear derived restriction to an ambient thickening commutes with a
change of coefficients, without a flatness hypothesis.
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

variable {S : GlobalCrystallineSituation.{u}} {R : Type u} [CommRing R]
  (r : R →+* Γ(S.S.scheme, ⊤)) (A : CrystallineThickening S)
local notation "D" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "JS" => smallTopology S
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation "H" => globalSections S
local notation "I" => ambientGlobalSections A
local notation "U" => scalars JS r
local notation "V" => scalars Z r
local notation "M" => ModuleCat.restrictScalars r
local notation "P" => restrictAmbient A
local notation "L" => ambientAt R A
local notation "F" => crystallineΓ S
local notation "G" => ambientΓ A
local notation "F'" => siteΓ R S
local notation:max "mh" X:arg => Functor.mapHomotopyCategoryPlus X
local notation:max "rf" X:arg => Functor.rightDerivedFunctorPlus X
local notation:max "df" X:arg => Functor.mapDerivedCategoryPlus X

local instance enoughOpen : EnoughInjectives (Sheaf Z AddCommGrpCat.{u+1}) :=
  Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _

local instance limitsOpen : PreservesFiniteLimits (underlying R Z) :=
  limitsForget.{u,u,u,u+1} Z R
local instance colimitsOpen : PreservesFiniteColimits (underlying R Z) :=
  colimitsForget.{u,u,u,u+1} Z R
local instance limitsSite : PreservesFiniteLimits (underlying R JS) :=
  limitsForget.{u,u+1,u,u+1} JS R
local instance colimitsSite : PreservesFiniteColimits (underlying R JS) :=
  colimitsForget.{u,u+1,u,u+1} JS R

private theorem acyclic_site (N : Sheaf JS (ModuleCat.{u+1} R)) (hN : Injective N) :
    (H).rightAcyclic ((underlying R JS).obj N) :=
  acyclicForget.{u,u+1,u,u+1} JS R N

/-- Changing the coefficient ring in crystalline derived sections. -/
def siteScalars :
    mh U ⋙ Plus.Qh ⋙ rf F' ≅ (Plus.Qh ⋙ rf F) ⋙ df M :=
  sectionsScalarsIso JS r H acyclic_site (acyclicCris S)

/-- The comparison of scalar actions agrees with the termwise comparison on
the unit of derived crystalline sections. -/
theorem siteScalars_unit (K : HomotopyCategory.Plus (Sheaf JS (ModuleCat.{u+1} D))) :
    (F').rightDerivedFunctorPlusUnith.app ((mh U).obj K) ≫ (siteScalars r).hom.app K =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso (scalarIso JS r H)).hom.app K) ≫
        (M).mapDerivedCategoryPlusFactorsh.inv.app ((mh F).obj K) ≫
          (df M).map ((F).rightDerivedFunctorPlusUnith.app K) := by
  have := (exactScalars JS r).1
  have := (exactScalars JS r).2
  exact scalar_unit U M F F' (scalarIso JS r H)
    (acyclic_scalars JS r H acyclic_site (acyclicCris S)) K

private def commute : mh U ⋙ mh L ⟶ mh P ⋙ mh V where
  app _ := 𝟙 _
  naturality X Y f := by
    erw [Category.comp_id, Category.id_comp]
    obtain ⟨X, rfl⟩ := X.quotient_obj_surjective
    obtain ⟨Y, rfl⟩ := Y.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (HomotopyCategory.Plus.quotient _).map_surjective f
    rfl

local notation "α" => (restrictSections A : F ⟶ P ⋙ G)
local notation "β" => restrictAt R A
local notation "a" => scalarIso JS r H
local notation "b" => scalarIso Z r I

private theorem commute_square :
    Aligned α (β : F' ⟶ L ⋙ sectionsOver.{u+1} (J := Z) R I) a b (commute r A) := by
  intro K
  obtain ⟨X, rfl⟩ := K.quotient_obj_surjective
  erw [show (commute r A).app ((HomotopyCategory.Plus.quotient _).obj X) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- Restriction to the opens commutes with changing the base action on
derived sections. The equality is in the derived category of R-modules. -/
theorem scalar_square (K : HomotopyCategory.Plus (Sheaf JS (ModuleCat.{u+1} D))) :
    (push L (β : F' ⟶ L ⋙ sectionsOver.{u+1} (J := Z) R I)).app ((mh U).obj K) ≫ (ambientScalars r A ((mh P).obj K)).hom =
      (siteScalars r).hom.app K ≫ (df M).map ((push P α).app K) := by
  have := (exactScalars JS r).1
  have := (exactScalars JS r).2
  have := (exactScalars Z r).1
  have := (exactScalars Z r).2
  have eq := exchange_square α (β : F' ⟶ L ⋙ sectionsOver.{u+1} (J := Z) R I) a b (commute r A)
    (acyclic_scalars JS r H acyclic_site (acyclicCris S))
    (acyclic_scalars Z r I (acyclic_opens R) (acyclic_opens D)) (commute_square r A) K
  dsimp only [commute] at eq
  erw [Plus.Qh.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at eq
  exact eq

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
