module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ScalarSquare
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.ProjectionSquare

/-!
The linear derived transition of the resolution on the crystalline
site, its degree-zero projection and its restriction to the lifting.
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

private theorem combine {C : Type*} [Category* C] {X Y Z M N T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ M} {d : M ⟶ Z}
    {i : Z ⟶ T} {j : M ⟶ N} {k : N ⟶ T}
    (h₁ : a ≫ b = c ≫ d) (h₂ : d ≫ i = j ≫ k) :
    a ≫ b ≫ i = (c ≫ j) ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

private theorem map_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y Z W : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ W} {d : W ⟶ Z}
    (h : a ≫ b = c ≫ d) : F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  {F : C ⥤ E} [F.Additive] {G : D ⥤ E} [G.Additive]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (t : F ⟶ P ⋙ G)

/-- On a derived unit, restriction followed by a coefficient map acts
termwise. For siteMap take P to be sitePull, t to be siteSections and the
last morphism to be the scalar comparison computed by siteScalars_unit. -/
theorem push_map_unit (X : HomotopyCategory.Plus C) {Y : HomotopyCategory.Plus D}
    (φ : P.mapHomotopyCategoryPlus.obj X ⟶ Y) {Z : DerivedCategory.Plus E}
    (v : G.rightDerivedFunctorPlus.obj (Plus.Qh.obj Y) ⟶ Z) :
    F.rightDerivedFunctorPlusUnith.app X ≫ (push P t).app X ≫
      G.rightDerivedFunctorPlus.map (Plus.Qh.map φ) ≫ v =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans t).app X) ≫
        Plus.Qh.map (G.mapHomotopyCategoryPlus.map φ) ≫
          G.rightDerivedFunctorPlusUnith.app Y ≫ v := by
  have hu := G.rightDerivedFunctorPlusUnith.naturality φ
  dsimp only [Functor.comp_map] at hu
  erw [← Category.assoc, push_unit, Category.assoc,
    ← Category.assoc (G.rightDerivedFunctorPlusUnith.app _), ← hu, Category.assoc]

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S T)))))) (op ⊤))
local notation "D" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r
local notation "U" => sitePull σ
variable (A : CrystallineThickening S)
local notation "q" => HomotopyCategory.Plus.quotient _
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
local notation:max "RG" F:arg => Functor.rightDerivedFunctorPlus F

local notation "FA" => siteΓ R S
local notation "F" => crystallineΓ T
local notation "pU" => push (U) (siteSections σ)
local notation "sr" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars r)
local notation "G" => crystallineΓ S
local notation "LA" => ambientΓ A
local notation "P₀" => restrictAmbient A

local notation "p₀" => push P₀ (restrictSections A : G ⟶ P₀ ⋙ LA)

/-- Semilinear change of crystalline derived sections induced by pullback
on the site and a map of the resulting linear complexes. -/
@[expose] def siteMap {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (RG F).obj (Plus.Qh.obj ((q).obj X)) ⟶
      (sr).obj ((RG G).obj (Plus.Qh.obj ((q).obj Y))) :=
  (pU).app ((q).obj X) ≫ (RG FA).map (Plus.Qh.map ((q).map φ)) ≫
    (siteScalars r).hom.app ((q).obj Y)

/-- Naturality in a commuting square of linear complexes on the two sites. -/
theorem siteMap_natural
    {X X' : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y Y' : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) (ψ : (mc U).obj X' ⟶ (mc W).obj Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (sq : (mc U).map u ≫ ψ = φ ≫ (mc W).map v) :
    (RG F).map (Plus.Qh.map ((q).map u)) ≫ siteMap σ ψ =
      siteMap σ φ ≫ (sr).map ((RG G).map (Plus.Qh.map ((q).map v))) := by
  have h₁ := (pU).naturality ((q).map u)
  have h₂ := (siteScalars r).hom.naturality ((q).map v)
  have h₃ := map_square (RG FA) (map_square Plus.Qh (map_square (HomotopyCategory.Plus.quotient _)
    sq))
  dsimp only [Functor.comp_map] at h₁ h₂
  exact combine h₁ (combine h₃ h₂)

local notation "π₁" => truncation hO'
local notation "π₀" => truncation hO

/-- Projection on the actual linear complexes after crystalline derived sections. -/
theorem siteMap_projection (φ : (mc U).obj (complex hO') ⟶ (mc W).obj (complex hO)) :
    (RG F).map (Plus.Qh.map ((q).map π₁)) ≫ siteMap σ (coefficientMap σ φ) =
      siteMap σ φ ≫ (sr).map ((RG G).map (Plus.Qh.map ((q).map π₀))) :=
  siteMap_natural σ φ _ π₁ π₀ (coefficientMap_comm σ φ)

variable {C : CrystallineThickening T}
  (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj A) C)
local notation "PC" => restrictAmbient C
local notation "LC" => ambientΓ C
local notation "pC" => push (PC) (restrictSections C : F ⟶ PC ⋙ LC)

/-- The restriction square across a change of sites and of liftings. -/
theorem siteMap_restriction {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (pC).app ((q).obj X) ≫ descend σ A g φ =
      siteMap σ φ ≫ (sr).map ((p₀).app ((q).obj Y)) := by
  refine (descend_restriction σ A g φ).trans ?_
  erw [scalar_square r A ((q).obj Y), siteMap, Category.assoc, Category.assoc]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
