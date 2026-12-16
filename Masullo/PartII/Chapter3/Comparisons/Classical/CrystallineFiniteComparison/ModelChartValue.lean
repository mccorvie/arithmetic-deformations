module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ModelCharts
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LargeValue
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenTensor

/-! The comparison on affine opens as an isomorphism of complexes of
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
local notation "U" => underlying A J
local notation "upZ" => ComplexShape.up ℤ

variable {C : Type u} [Preorder C]
  (r : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
  {T : Type u} [CommRing T] (q : T ≃+* Γ(S.S.scheme, ⊤))
local notation "V" => ambientEvaluation B r q
local notation "W" => restrictAmbient B
local notation "E" => ComplexShape.embeddingUpNat
local notation "P" => Functor.comp r (openPDForms B q)

open Linear.Transition
variable [IsAffine S.S.scheme]

/-- Under the actual affine chart isomorphism the element attached to
an open PD form is the tensor with the unit in the extended complex. -/
public theorem modelChartIso_value
    (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme) (r.obj c).unop)
    (d : ℕ) (c : C) (x : ((assemble P).X d).obj c) :
    ((modelChartIso B r q hw).hom.hom.f (d : ℤ)).app c (largeValue (assemble P) d c x) =
      asModel S (B.restrictOpen (r.obj c).unop) d
        ((chartTensor B q (r.obj c).unop (hw c) d).hom (ULift.up x)) := by
  rw [modelChartIso_app]
  let f := (asModelIso S d).hom.hom.app (op (B.restrictOpen (r.obj c).unop))
  let a := (chartTensor B q (r.obj c).unop (hw c) d).hom
  refine Eq.trans ?_ (asModelIso_apply _ d (a (ULift.up x)))
  exact congrArg (fun y => f (a (ULift.up y))) (value_cancel (K := assemble P) d c x)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
