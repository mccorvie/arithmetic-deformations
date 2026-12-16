module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Model
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Ambient

/-!
Passage from the small crystalline site to the Zariski opens of a
lifting, compatibly with change of divided power base.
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
variable {S : GlobalCrystallineSituation.{u}} (R : Type u) [CommRing R]
    (A : CrystallineThickening S)
open CrystallineThickening
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme

/-- Restriction to the ambient opens with an arbitrary ring of coefficients. -/
@[expose] def ambientAt :
    Sheaf (smallTopology S) (ModuleCat.{u+1} R) ⥤ Sheaf Z (ModuleCat.{u+1} R) where
  obj F := ⟨(restrictOpenFunctor A).op ⋙ F.obj,
    reflectSheaf ((restrictOpenFunctor A).op ⋙ F.obj)
      ((abelianAmbientRestriction A).obj ((underlying R (smallTopology S)).obj F)).property⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft _ f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance additiveAmbientAt : (ambientAt R A).Additive where
  map_add := by intros; rfl

end

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "J" => smallTopology S
local notation "K" => smallTopology T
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
local notation "B" => Functor.obj j A
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation "q" => HomotopyCategory.Plus.quotient _
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
local notation:max "RG" F:arg => Functor.rightDerivedFunctorPlus F
local notation "LB" => ambientΓ B
local notation "PB" => restrictAmbient B
local notation "PA" => ambientAt R A
local notation "WA" => scalars Z r

open CrystallineThickening

/-- Objectwise comparison between restricting to an open before and after
change of base. Both maps of schemes are identities. -/
def changeOpen (Y : A.obj.thickening.target.scheme.Opens) :
    (j).obj (A.restrictOpen Y) ⟶ (B).restrictOpen Y :=
  ObjectProperty.homMk (changeBaseRestrictOpenHom (f := σ.base) (g := σ.fibre) (h := σ.comm) A.obj Y)

private theorem changeOpen_comp (Y : A.obj.thickening.target.scheme.Opens) :
    changeOpen σ A Y ≫ (B).restrictOpenHom Y = (j).map (A.restrictOpenHom Y) :=
  ObjectProperty.hom_ext _
    (changeBaseRestrictOpenHom_restrictOpenHom (f := σ.base) (g := σ.fibre) (h := σ.comm) A.obj Y)

private theorem changeOpen_le {Y Y' : A.obj.thickening.target.scheme.Opens} (i : Y ≤ Y') :
    (j).map (restrictOpenLE A i) ≫ changeOpen σ A Y' =
      changeOpen σ A Y ≫ restrictOpenLE (B) i := by
  have : Mono ((B).restrictOpenHom Y') := mono_restrictOpenHom (B) Y'
  apply (cancel_mono ((B).restrictOpenHom Y')).mp
  erw [Category.assoc, changeOpen_comp, ← Functor.map_comp, restrictOpenLE_restrictOpenHom]

/-- Compatibility of the functors on opens with change of base. -/
def openBaseChange : restrictOpenFunctor A ⋙ j ⟶ restrictOpenFunctor B where
  app := changeOpen σ A
  naturality _ _ i := changeOpen_le σ A i.le

/-- Evaluation of sheaves on the change-of-base comparison. -/
@[expose] def baseRestriction : PB ⟶ U ⋙ PA where
  app M := ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (openBaseChange σ A)) M.obj)
  naturality _ _ f := Sheaf.hom_ext (NatTrans.ext (funext fun Y =>
    (f.hom.naturality ((openBaseChange σ A).app Y.unop).op).symm))

/-- Comparison on complexes, with components given by base restriction. -/
@[expose] def changeOnComplex (X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))) :
    (mc PB).obj X ⟶ (mc PA).obj ((mc U).obj X) := by
  refine ObjectProperty.homMk ?_
  refine { f := fun i => (baseRestriction σ A).app (X.obj.X i), comm' := ?_ }
  intro i k _
  exact ((baseRestriction σ A).naturality (X.obj.d i k)).symm

/-- Restrict a semilinear change of crystalline complexes to ambient opens. -/
@[expose] def transfer {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (mc PB).obj X ⟶ (mc WA).obj ((mc (restrictAmbient A)).obj Y) :=
  changeOnComplex σ A X ≫ (mc PA).map φ

/-- Openwise description, before deriving. -/
theorem transfer_app {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y)
    (i : ℤ) (V' : A.obj.thickening.target.scheme.Opens) :
    ((transfer σ A φ).hom.f i).hom.app (op V') =
      (X.obj.X i).obj.map (changeOpen σ A V').op ≫
        (φ.hom.f i).hom.app (op (A.restrictOpen V')) := by rfl

/-- The induced map of linear derived sections. The change of coefficients
is performed using the acyclicity comparison for derived sections. -/
@[expose] def transferSections {X : CochainComplex.Plus (Sheaf K (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} D))}
    (φ : (mc U).obj X ⟶ (mc W).obj Y) :
    (RG LB).obj (Plus.Qh.obj ((q).obj ((mc PB).obj X))) ⟶
      (ModuleCat.restrictScalars r).mapDerivedCategoryPlus.obj
        ((RG (ambientΓ A)).obj (Plus.Qh.obj ((q).obj ((mc (restrictAmbient A)).obj Y)))) :=
  (RG LB).map (Plus.Qh.map ((q).map (transfer σ A φ))) ≫
    (ambientScalars r A ((q).obj ((mc (restrictAmbient A)).obj Y))).hom

/-- The two restrictions agree after composing with the open inclusion. -/
theorem changeOpen_restrictOpenHom (Y : A.obj.thickening.target.scheme.Opens) :
    changeOpen σ A Y ≫ (B).restrictOpenHom Y = (j).map (A.restrictOpenHom Y) :=
  changeOpen_comp σ A Y

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
