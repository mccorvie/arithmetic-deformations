module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.RestrictedDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ModelChartValue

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

variable [IsAffine T.S.scheme]
    {R D : Type u} [CommRing R] [CommRing D] (q : R →+* D)
    (a : R ≃+* Γ(T.S.scheme, ⊤)) (b : D ≃+* Γ(S.S.scheme, ⊤))

local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)
local notation "eqn" => Eq (RingHom.comp (RingEquiv.toRingHom b) q)
  (RingHom.comp r (RingEquiv.toRingHom a))
local notation "Y" => Functor.comp t (openPDForms B a)
local notation "X" => Functor.comp s (openPDForms A b)

/-- The actual reduction of chart diagram complexes over the rings
identified with global sections of each base scheme. -/
@[expose] def modelDiagramStep
    (i : ∀ c, (s.obj c).unop ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ (t.obj c).unop) (h : eqn) :
    modelAmbientDiagram B t a ⟶ (mc W).obj (modelAmbientDiagram A s b) :=
  diagramScalarsMap q a.toRingHom b.toRingHom r h (restrictedDiagram σ A g s t i)

variable [IsAffine S.S.scheme]

/-- Evaluation of reduction under the chart isomorphisms is geometric
pullback on the restricted PD forms, on every original chart section. -/
theorem modelDiagramStep_chart
    (i : ∀ c, (s.obj c).unop ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ (t.obj c).unop) (h : eqn)
    (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (ht : ∀ c, IsAffineOpen (t.obj c).unop)
    (d : ℕ) (c : C) (x : ((assemble Y).X d).obj c) :
    ((modelDiagramStep σ A g s t q a b i h).hom.f (d : ℤ)).app c
      (((modelChartIso B t a ht).hom.hom.f (d : ℤ)).app c (largeValue (assemble Y) d c x)) =
    ((modelChartIso A s b hs).hom.hom.f (d : ℤ)).app c (largeValue (assemble X) d c
      (openAction σ A g.hom _ _ b a (i c) d x)) := by
  erw [modelChartIso_value B t a ht d c x, modelChartIso_value A s b hs d c]
  let u := (s.obj c).unop
  let v := (t.obj c).unop
  let y := (chartTensor B a v (ht c) d).hom (ULift.up x)
  refine (restrictedComponent_apply σ A g u v (i c) d y).trans ?_
  exact congrArg (asModel S (A.restrictOpen u) d)
    (chartTensor_pull A b u σ g.hom v a (hs c) (ht c) (i c) d x)


/-- A geometric map of PD forms intertwines the affine comparison
and the actual ambient transition, as maps of diagram complexes. -/
theorem modelDiagramStep_square
    (i : ∀ c, (s.obj c).unop ≤ g.hom.hom.targetHom.hom ⁻¹ᵁ (t.obj c).unop) (h : eqn)
    (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (ht : ∀ c, IsAffineOpen (t.obj c).unop)
    (φ : Y ⟶ X ⋙ (ModuleCat.restrictScalars q).mapHomologicalComplex (.up ℕ))
    (hφ : ∀ (d : ℕ) (c : C) (x : ((assemble Y).X d).obj c),
      ((φ.app c).f d x) = openAction σ A g.hom _ _ b a (i c) d x) :
    (modelChartIso B t a ht).hom ≫ modelDiagramStep σ A g s t q a b i h =
      largeStep q (assembleStep q φ) ≫ (mc W).map (modelChartIso A s b hs).hom := by
  refine largeValue_ext fun d c x => ?_
  refine (modelDiagramStep_chart σ A g s t q a b i h hs ht d c x).trans ?_
  refine congrArg (((modelChartIso A s b hs).hom.hom.f (d : ℤ)).app c) ?_
  exact (congrArg (largeValue (assemble X) d c) (hφ d c x).symm).trans
    (largeStep_value q (assembleStep q φ) d c x).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
