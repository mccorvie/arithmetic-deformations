module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Opens
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Composition

/-!
The ambient part of change of precision. These are morphisms of the
linear complexes themselves and of their derived sections. The lower
ambient thickening is still regarded over the higher base here.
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

variable {S : GlobalCrystallineSituation.{u}} {A B : CrystallineThickening S}
  (g : Reduction A B)
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "Z" => smallTopology S
local notation "LA" => ambientΓ A
local notation "LB" => ambientΓ B
local notation "PA" => restrictAmbient A
local notation "PB" => restrictAmbient B
local notation "U" => pull g

local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "C" => complex hO
local notation "D" => single O
local notation "q" => HomotopyCategory.Plus.quotient _
local notation:max "mc" P:arg => Functor.mapCochainComplexPlus P
local notation:max "RG" P:arg => Functor.rightDerivedFunctorPlus P

/-- Reduction on a complex of crystalline sheaves, given by evaluation on
the morphism of thickenings over each open. -/
def reduce (X : CochainComplex.Plus (Sheaf Z (ModuleCat.{u+1} R))) :
    (mc U).obj ((mc PB).obj X) ⟶ (mc PA).obj X :=
  ObjectProperty.homMk ((NatTrans.mapHomologicalComplex (evaluate g) (.up ℤ)).app X.obj)

/-- Evaluation commutes with every morphism of linear complexes. -/
theorem reduce_naturality {X Y : CochainComplex.Plus (Sheaf Z (ModuleCat.{u+1} R))}
    (i : X ⟶ Y) :
    (mc U).map ((mc PB).map i) ≫ reduce g Y =
      reduce g X ≫ (mc PA).map i :=
  ObjectProperty.hom_ext _ ((NatTrans.mapHomologicalComplex (evaluate g) (.up ℤ)).naturality
    i.hom)

/-- The geometric map on the linear de Rham sheaf complexes. -/
@[expose] def reduceForms : (mc U).obj (ambientComplex B) ⟶ ambientComplex A :=
  reduce g C

/-- Formula on every open in every degree, in particular for all positive
degrees of the structure-crystal de Rham complex. -/
theorem reduceForms_app (i : ℤ) (W : A.obj.thickening.target.scheme.Opens) :
    ((reduceForms g).hom.f i).hom.app (op W) =
      ((C).obj.X i).obj.map (openMap g W).op :=
  evaluate_app g _ W

/-- Compatibility of reduction on the de Rham sheaves with the actual 07LM
projection to the unit crystal. -/
theorem reduceForms_truncation :
    (mc U).map ((mc PB).map (truncation hO)) ≫ reduce g D =
      reduceForms g ≫ (mc PA).map (truncation hO) :=
  reduce_naturality g (truncation hO)

/-- Derive the map on sections by first changing the space of opens and
then applying derived sections to the openwise map of complexes. -/
def reduceSections (X : CochainComplex.Plus (Sheaf Z (ModuleCat.{u+1} R))) :
    (RG LB).obj (Plus.Qh.obj ((q).obj ((mc PB).obj X))) ⟶
      (RG LA).obj (Plus.Qh.obj ((q).obj ((mc PA).obj X))) :=
  (push U (onSections g)).app ((q).obj ((mc PB).obj X)) ≫
    (RG LA).map (Plus.Qh.map ((q).map (reduce g X)))

/-- Base-linear derived reduction on the actual ambient complexes. -/
@[expose] def reduceDeRham : ambientSections B ⟶ ambientSections A :=
  reduceSections g C

/-- The triangle for derived sections of any bounded below complex.
Here the restriction arrows are derived by the universal property of
the right derived functor from the given maps of compatible families. -/
theorem reduceSections_restriction
    (X : CochainComplex.Plus (Sheaf Z (ModuleCat.{u+1} R))) :
    (push (PB) (restrictSections B : crystallineΓ S ⟶ PB ⋙ LB)).app ((q).obj X) ≫
        reduceSections g X =
      (push (PA) (restrictSections A : crystallineΓ S ⟶ PA ⋙ LA)).app ((q).obj X) :=
  push_comp (restrictSections B : crystallineΓ S ⟶ PB ⋙ LB)
    (onSections g) (evaluate g) (restrictSections A : crystallineΓ S ⟶ PA ⋙ LA)
    (sections_comm g) ((q).obj X)

/-- The square with the degree-zero projection after linear derived sections. -/
theorem reduceDeRham_truncation :
    (RG LB).map (Plus.Qh.map ((q).map ((mc PB).map (truncation hO)))) ≫
        reduceSections g D =
      reduceDeRham g ≫ (RG LA).map (Plus.Qh.map ((q).map ((mc PA).map (truncation hO)))) := by
  have hn := (push U (onSections g)).naturality ((q).map ((mc PB).map (truncation hO)))
  dsimp only [Functor.comp_map] at hn
  have he := congrArg (fun j => (RG LA).map (Plus.Qh.map ((q).map j)))
    (reduce_naturality g (truncation hO))
  simp only [Functor.map_comp] at he
  unfold reduceDeRham reduceSections
  erw [← Category.assoc, hn, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) he

/-- Reduction on a linear complex evaluates each sheaf on the restricted
map of ambient thickenings. -/
theorem reduce_app (X : CochainComplex.Plus (Sheaf Z (ModuleCat.{u+1} R)))
    (i : ℤ) (W : A.obj.thickening.target.scheme.Opens) :
    ((reduce g X).hom.f i).hom.app (op W) =
      (X.obj.X i).obj.map (openMap g W).op :=
  evaluate_app g _ W

/-- The restriction map on ambient derived sections factors through
change of opens and the map of the actual restricted complexes. -/
theorem reduceSections_eq (X : CochainComplex.Plus (Sheaf Z (ModuleCat.{u+1} R))) :
    reduceSections g X =
      (push U (onSections g)).app ((q).obj ((mc PB).obj X)) ≫
        (RG LA).map (Plus.Qh.map ((q).map (reduce g X))) := by
  unfold reduceSections
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
