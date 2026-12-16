module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.RestrictedDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartMap

/-! Compatibility of restriction to the charts with the ambient homeomorphism. -/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
universe u

attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {T : GlobalCrystallineSituation.{u}} {A B : CrystallineThickening T}

variable (g : Reduction A B)
local notation "H" => Homeomorph.opensCongr (IsHomeomorph.homeomorph
  g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
open CrystallineThickening
local notation:max "base" Z:arg => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S Z)))))) (op ⊤))
variable {C : Type u} [Preorder C]
    (s : C ⥤ A.obj.thickening.target.scheme.Opensᵒᵖ)
    (t : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)


local notation "F" => Equivalence.functor (OrderIso.equivalence H)
local notation "J" => onCharts t (base T)
local notation "K" => onCharts s (base T)
local notation "R" => base T
local notation "D" => Opens.grothendieckTopology B.obj.thickening.target.scheme
local notation "V" => underlying R D


/-- The diagram map induced on chart sections by a change of chart opens. -/
@[expose] def pullCharts (i : t ⟶ s ⋙ (F).op) : J ⟶ pull g ⋙ K where
  app E := Functor.whiskerRight i E.obj
  naturality _ _ f := NatTrans.ext (funext fun c => (f.hom.naturality (i.app c)).symm)

/-- The change of the ambient space commutes with restriction to the whole
diagram of chart opens, on sections before deriving. -/
theorem familyRestriction_pull (i : t ⟶ s ⋙ (F).op) (E : Sheaf D (ModuleCat.{u+1} R)) :
    (familyRestriction t R).app E ≫ lim.map ((pullCharts g s t i).app E) =
      (onSections g).app E ≫ (familyRestriction s R).app ((pull g).obj E) := by
  apply limit.hom_ext
  intro c
  erw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc]
  apply (ab R).map_injective
  erw [Functor.map_comp, familyRestriction_π, Functor.map_comp (ab R) ((onSections g).app E),
    familyRestriction_π, onSections_projection]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (limit.w ((V).obj E).obj ((i).app c)))


attribute [local instance] chartEnough chartAdd chartConst additiveMapΓ
local notation:max "mh" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "rf" P:arg => Functor.rightDerivedFunctorPlus P

/-- The change-of-opens map on chart sections descends to the prescribed
derived restriction for the ambient homeomorphism. -/
theorem chartMap_pull (i : t ⟶ s ⋙ (F).op)
    (hs : ∀ x : A.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (s.obj c).unop})
    (ht : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (t.obj c).unop})
    (X : HomotopyCategory.Plus (Sheaf D (ModuleCat.{u+1} R))) :
    (lim («J» := C) (C := ModuleCat.{u+1} R)).rightDerivedFunctorPlus.map
        (Plus.Qh.map ((chartComparisonMap J K (pull g) (pullCharts g s t i)).app X)) ≫
      (chartMap s R hs).app ((mh (pull g)).obj X) =
      (chartMap t R ht).app X ≫ (push (pull g) (onSections g)).app X :=
  chartDescent_pull_of_map (ambientΓ B) J _ (familyRestriction t R)
    (ambientΓ A) K (familyRestriction s R) (pull g) (onSections g)
    (familyRestriction_isIso t R ht) (chartInjective t R ht)
    (familyRestriction_isIso s R hs) (chartInjective s R hs)
    (pullCharts g s t i) (familyRestriction_pull g s t i) X

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
