module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartPull
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartScalars
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Scalars

/-! Evaluation of global linear sections on chart opens as a family of compatible sections. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear Linear.Transition
universe u
attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] composeModules sheafifyModules enoughModules
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (TopologicalSpace.Opens Y)ᵒᵖ)
  (R : Type u) [CommRing R]
local notation "J" => Opens.grothendieckTopology Y
local notation "U" => underlying R J
local notation "V" => onCharts r R

local instance additiveΓ : (Sheaf.Γ J AddCommGrpCat.{u+1}).Additive :=
  Stacks.Cohomology.GlobalSections.additive_Γ.{u+1,u,u} J

private def abTop : Sheaf.Γ J AddCommGrpCat.{u+1} ≅
    (sheafSections J AddCommGrpCat.{u+1}).obj (op ⊤) := by
  let i := Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}
  refine i ≪≫ NatIso.ofComponents (fun M => ?_) ?_
  · have : IsIso (limit.π M.obj (op ⊤)) :=
      (limit.isLimit _).isIso_π_app_of_isInitial _ isTerminalTop.op
    exact asIso (limit.π M.obj (op ⊤))
  · intro M N g
    exact limMap_π g.hom (op ⊤)

/-- A linear compatible family is determined by its section over the whole space. -/
def familyTop :
    sectionsOver.{u+1} («J» := J) R (Sheaf.Γ J AddCommGrpCat.{u+1}) ≅
      (sheafSections J (ModuleCat.{u+1} R)).obj (op ⊤) :=
  NatIso.ofComponents (fun M => ModuleCat.isoMk (abTop.app ((U).obj M))
    (fun a => (abTop.hom.naturality (action M a).asHom).symm))
      (fun g => (ab R).map_injective (abTop.hom.naturality ((U).map g)))

/-- The restriction map to the diagram of chart sections. -/
def familyRestriction :
    sectionsOver.{u+1} («J» := J) R (Sheaf.Γ J AddCommGrpCat.{u+1}) ⟶ onCharts r R ⋙ lim :=
  (familyTop R).hom ≫ toChartLimit r R

theorem familyRestriction_isIso
    (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (I : Sheaf J (ModuleCat.{u+1} R)) (h : Injective I) :
    IsIso ((familyRestriction r R).app I) := by
  have := toChartLimit_isIso r I hf
  unfold familyRestriction
  rw [NatTrans.comp_app]
  infer_instance

/-- The chart projection is the component of the original compatible family. -/
theorem familyRestriction_π (I : Sheaf J (ModuleCat.{u+1} R)) (c : C) :
    (ab R).map ((familyRestriction r R).app I ≫ limit.π ((V).obj I) c) =
      (Sheaf.ΓNatIsoLim J AddCommGrpCat.{u+1}).hom.app ((U).obj I) ≫
        limit.π ((U).obj I).obj (r.obj c) := by
  let f := (homOfLE (le_top : (r.obj c).unop ≤ ⊤)).op
  erw [familyRestriction, NatTrans.comp_app, Category.assoc, toChartLimit, limit.lift_π]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (limit.w ((U).obj I).obj f))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
