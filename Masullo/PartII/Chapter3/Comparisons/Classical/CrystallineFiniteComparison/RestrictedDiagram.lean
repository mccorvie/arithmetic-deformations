module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.RestrictedValue
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Points

/-! Computing the chart diagram map on extended ambient complexes. -/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)
    (A : CrystallineThickening S) {B : CrystallineThickening T}

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "A'" => Functor.obj j A
variable (g : Reduction ((smallChangeBase S T σ.base σ.fibre σ.comm).obj A) B)
local notation "H" => Homeomorph.opensCongr (IsHomeomorph.homeomorph
  g.hom.hom.targetHom.hom.base (Reduction.homeomorph g))
open CrystallineThickening
local notation:max "base" Z:arg => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S Z)))))) (op ⊤))
local notation:max "ho" Z:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf Z)
local notation:max "M" Z:arg => model (ho Z)
local notation:max "abF" Z:arg => underlying (base Z) (smallTopology Z)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom (SiteChange.base σ)))
local notation "Z" => Opens.grothendieckTopology A.obj.thickening.target.scheme
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
variable {C : Type u} [Preorder C]
    (s : C ⥤ A.obj.thickening.target.scheme.Opensᵒᵖ)
    (t : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
    (i : ∀ c, (s.obj c).unop ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ (t.obj c).unop)

local notation "F" => Equivalence.functor (OrderIso.equivalence H)
local notation "J" => onCharts t (base T)
local notation "K" => onCharts s (base T)
local notation "L" => onCharts s (base S)
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars r)

/-- Correspondence between chart opens covering a reduction. -/
@[expose] def chartImage : t ⟶ s ⋙ (F).op where
  app c := (homOfLE (image_le σ A g _ _ (i c))).op
  naturality _ _ _ := Subsingleton.elim _ _

/-- Restriction of an ambient sheaf from a chart to the image of its
corresponding lower chart under a reduction. -/
@[expose] def restrictCharts : J ⟶ pull g ⋙ K where
  app E := Functor.whiskerRight (chartImage σ A g s t i) E.obj
  naturality _ _ f := NatTrans.ext (funext fun c =>
    (f.hom.naturality ((chartImage σ A g s t i).app c)).symm)

open TopologicalSpace in
/-- Evaluation of modules on charts is additive. -/
instance additiveOnCharts {Y : TopCat.{u}} (q : C ⥤ (Opens Y)ᵒᵖ) (D : Type u)
    [CommRing D] : (onCharts q D).Additive where
  map_add := by intros; rfl

local notation:max "ambient" P:arg Q:arg => Functor.obj
  (Functor.mapCochainComplexPlus (restrictAmbient Q)) (M P)

variable [IsAffine T.S.scheme]

/-- The semilinear transition on the complexes of diagrams, over
the global sections of the larger base. -/
@[expose] def restrictedDiagram :
    (mc J).obj (ambient T B) ⟶ (mc W).obj ((mc L).obj (ambient S A)) :=
  letI : (pull g ⋙ K).Additive := ⟨by intros; rfl⟩
  ObjectProperty.homMk
    (((restrictCharts σ A g s t i).mapHomologicalComplex (.up ℤ)).app (ambient T B).obj ≫
      ((K).mapHomologicalComplex _).map (restrictedForms σ A g).hom)

/-- Each component is the actual restriction of the extended reduction. -/
theorem restrictedDiagram_app (d : ℤ) (c : C) :
    ((restrictedDiagram σ A g s t i).hom.f d).app c =
      restrictedComponent σ A g _ _ (i c) d := by rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
