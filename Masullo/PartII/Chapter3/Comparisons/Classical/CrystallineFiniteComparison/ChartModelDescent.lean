module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartMap
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ModelCharts
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Step

/-! The descent isomorphism for the linear ambient model on
diagrams in the larger module universe. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory HomologicalComplex
open Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

universe u

attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "J" => Opens.grothendieckTopology B.obj.thickening.target.scheme
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "K" => explicitComplex B
local notation "U" => underlying A J
local notation "upZ" => ComplexShape.up ℤ

variable {C : Type u} [Preorder C]
  (r : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
  {T : Type u} [CommRing T] (q : T ≃+* Γ(S.S.scheme, ⊤))
local notation "V" => onCharts r A
local notation "W" => restrictAmbient B
open Linear.Transition
attribute [local instance] chartEnough chartAdd chartConst additiveMapΓ
local notation "M" => Functor.obj (Functor.mapCochainComplexPlus W) (model hO)
local notation "Z" => Functor.obj (HomotopyCategory.Plus.quotient _) M
local notation "JH" => Functor.obj (Functor.mapCochainComplexPlus V) M

private theorem model_chart_quasi
    (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme) (r.obj c).unop)
    (I : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} A)))
    (a : (M).obj ⟶ I.obj) (ha : QuasiIso a) (hi : ∀ n, Injective (I.obj.X n)) :
    QuasiIso (((V).mapHomologicalComplex upZ).map a) := by
  let e := (W).mapCochainComplexPlus.mapIso (tensorExtendedIso hO)
  have he : IsIso e.hom.hom := (ObjectProperty.ι _).map_isIso e.hom
  have h : QuasiIso (e.hom.hom ≫ a) := inferInstance
  apply (quasiIso_iff_comp_left (((V).mapHomologicalComplex upZ).map e.hom.hom) _).mp
  rw [← Functor.map_comp]
  apply (quasiIso_iff_evaluation _).mpr
  intro c
  exact ambient_affine B (r.obj c).unop (hw c) I _ h hi

/-- Chart descent applies to the actual ambient model used in geometric reduction. -/
public theorem chartMap_model_isIso
    (hf : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme) (r.obj c).unop) :
    IsIso ((chartMap r A hf).app Z) :=
  chartDescent_isIso _ _ _ (familyRestriction r A) (familyRestriction_isIso r A hf)
    (chartInjective r A hf) M (model_chart_quasi B r hw)

/-- Derived chart sections of the ambient model identify with the linear derived
sections over the specified base, including its actual action on sections. -/
public def chartModelSectionsIso
    (hf : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme) (r.obj c).unop) :
    chartLimit (modelAmbientDiagram B r q) ≅
      (ModuleCat.restrictScalars.{u+1} q.toRingHom).mapDerivedCategory.obj
        (Plus.ι.obj (modelSections B)) :=
  chartLimitScalars q.toRingHom JH ≪≫
    (ModuleCat.restrictScalars q.toRingHom).mapDerivedCategory.mapIso
      (Plus.ι.mapIso (@asIso _ _ _ _ ((chartMap r A hf).app Z) (chartMap_model_isIso B r hf hw)))

/-- The descent isomorphism on model sections is scalar comparison
followed by descent with the original coefficient ring. -/
public theorem chartModelSectionsIso_hom
    (hf : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme) (r.obj c).unop) :
    (chartModelSectionsIso B r q hf hw).hom =
      (chartLimitScalars q.toRingHom JH).hom ≫
        (ModuleCat.restrictScalars q.toRingHom).mapDerivedCategory.map
          (Plus.ι.map ((chartMap r A hf).app Z)) := by
  unfold chartModelSectionsIso
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
