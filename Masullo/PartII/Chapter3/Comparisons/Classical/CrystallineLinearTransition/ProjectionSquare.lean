module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Projection
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Change

/-!
Projection of the complete geometric change of lifting on the
linear sheaf complexes.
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

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S T)))))) (op ⊤))
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "W" => scalars J r
local notation "U" => sitePull σ
variable (A : CrystallineThickening S)
local notation "B" => Functor.obj j A
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
local notation "PB" => restrictAmbient B
local notation "PA" => ambientAt R A
local notation "WA" => scalars Z r

variable {C : CrystallineThickening T}
  (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj A) C)
local notation "π₁" => truncation hO'
local notation "π₀" => truncation hO
local notation "PC" => restrictAmbient C
local notation "P₀" => restrictAmbient A
local notation "U₁" => pull g

private theorem change_natural {X Y : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    (m : X ⟶ Y) :
    (mc PB).map m ≫ changeOnComplex σ A Y =
      changeOnComplex σ A X ≫ (mc PA).map ((mc U).map m) := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.Hom.ext (funext fun i => ?_))
  exact (baseRestriction σ A).naturality (m.hom.f i)

/-- Projection of the linear sheaf map on the lower ambient scheme. -/
theorem transfer_projection (φ : (mc U).obj (complex hO') ⟶ (mc W).obj (complex hO)) :
    (mc PB).map π₁ ≫ transfer σ A (coefficientMap σ φ) =
      transfer σ A φ ≫ (mc WA).map ((mc P₀).map π₀) :=
  combine (change_natural σ A π₁) (map_square (mc PA) (coefficientMap_comm σ φ))

/-- The entire geometric transition of ambient linear sheaf complexes
commutes with the 07LM projection. -/
theorem forms_projection (φ : (mc U).obj (complex hO') ⟶ (mc W).obj (complex hO)) :
    (mc U₁).map ((mc PC).map π₁) ≫ reduce g (single O') ≫
        transfer σ A (coefficientMap σ φ) =
      (reduceForms g ≫ transfer σ A φ) ≫ (mc WA).map ((mc P₀).map π₀) :=
  combine (reduceForms_truncation g) (transfer_projection σ A φ)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
