module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Resolution

/-!
Invertibility on the actual module complexes, using the specified
derived-functor constructions. Conservativity is used for isomorphisms.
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

variable {S : GlobalCrystallineSituation.{u}} (A : CrystallineThickening S)
local notation "D" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "JS" => smallTopology S
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation "H" => globalSections S
local notation "I" => ambientGlobalSections A
local notation "U" => underlying D JS
local notation "V" => underlying D Z
local notation "M" => ab D
local notation "P" => restrictAmbient A
local notation "L" => abelianAmbientRestriction A
local notation "F" => crystallineΓ S
local notation "G" => ambientΓ A
local notation:max "mh" X:arg => Functor.mapHomotopyCategoryPlus X
local notation:max "df" X:arg => Functor.mapDerivedCategoryPlus X

local instance enoughAbOpen : EnoughInjectives (Sheaf Z AddCommGrpCat.{u+1}) :=
  Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _

private def commute : mh U ⋙ mh L ⟶ mh P ⋙ mh V where
  app _ := 𝟙 _
  naturality X Y f := by
    erw [Category.comp_id, Category.id_comp]
    obtain ⟨X, rfl⟩ := X.quotient_obj_surjective
    obtain ⟨Y, rfl⟩ := Y.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (HomotopyCategory.Plus.quotient _).map_surjective f
    rfl

local notation "α" => (restrictSections A : F ⟶ P ⋙ G)
local notation "β" => globalSectionsToAmbient A

private def siteForget : U ⋙ H ≅ F ⋙ M :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id])

private def openForget : V ⋙ I ≅ G ⋙ M :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id])

private theorem commute_square :
    Aligned α β (siteForget (S := S)) (openForget A) (commute A) := by
  intro K
  obtain ⟨X, rfl⟩ := K.quotient_obj_surjective
  erw [show (commute A).app ((HomotopyCategory.Plus.quotient _).obj X) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem transfer_isIso {C : Type*} [Category* C] {X Y Z₁ W : C}
    {a : X ⟶ Y} {b : Y ⟶ Z₁} {c : X ⟶ W} {d : W ⟶ Z₁}
    (e : a ≫ b = c ≫ d) (ha : IsIso a) (hb : IsIso b) (hc : IsIso c) : IsIso d := by
  have : IsIso (c ≫ d) := e ▸ inferInstanceAs (IsIso (a ≫ b))
  exact IsIso.of_isIso_comp_left c d

/-- The explicit derived restriction to the opens is an isomorphism
whenever the imported derived restriction is one. Only invertibility
of the underlying maps is transported across the forgetful functor. -/
theorem push_isIso (K : HomotopyCategory.Plus (Sheaf JS (ModuleCat.{u+1} D)))
    (h : IsIso ((restriction A).app K)) : IsIso ((push P α).app K) := by
  have e := restriction_forget A K
  erw [← push_abelian] at e
  have h' : IsIso ((push L β).app ((mh U).obj K)) :=
    transfer_isIso e ((df M).map_isIso _) ((forgetAmbient A).app ((mh P).obj K)).isIso_hom
      ((forgetCris S).app K).isIso_hom
  have eq := exchange_square α β (siteForget (S := S)) (openForget A) (commute A)
    (acyclicCris S) (acyclic_opens D) (commute_square A) K
  dsimp only [commute] at eq
  erw [Plus.Qh.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at eq
  apply reflectIso
  exact transfer_isIso eq h'
    ((exchange (openForget A) (acyclic_opens D)).app ((mh P).obj K)).isIso_hom
    ((exchange (siteForget (S := S)) (acyclicCris S)).app K).isIso_hom

variable (B : Situation07MW S)
local notation "C" => Situation07MW.crystallineThickening B
local notation "K" => Functor.obj (HomotopyCategory.Plus.quotient _)
  (complex (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)))

/-- The actual restriction of the linear de Rham complex to a smooth
lifting induces an isomorphism on global sections. -/
theorem smooth_push_isIso :
    IsIso ((push (restrictAmbient C)
      (restrictSections C : F ⟶ restrictAmbient C ⋙ ambientΓ C)).app K) := by
  have : IsIso ((resolutionIso S).hom ≫ (restriction C).app K) := comparison_isIso B
  exact push_isIso C K (IsIso.of_isIso_comp_left (resolutionIso S).hom _)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
