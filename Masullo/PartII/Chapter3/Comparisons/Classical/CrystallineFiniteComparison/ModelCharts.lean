module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Charts
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LinearModel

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
local notation "K" => explicitComplex B
local notation "U" => underlying A J
local notation "upZ" => ComplexShape.up ℤ

variable {C : Type u} [Preorder C]
  (r : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
  {T : Type u} [CommRing T] (q : T ≃+* Γ(S.S.scheme, ⊤))
local notation "V" => ambientEvaluation B r q
local notation "W" => restrictAmbient B
local notation "E" => ComplexShape.embeddingUpNat
local notation "P" => Functor.comp r (openPDForms B q)

private instance modelEvaluationAdditive : (V).Additive where
  map_add := by intros; rfl

open Linear.Transition

/-- The diagram of complexes of sheaves used for ambient reduction, in
the coordinates of the given base ring. -/
@[expose] public def modelAmbientDiagram :
    CochainComplex.Plus (C ⥤ ModuleCat.{u+1} T) :=
  letI : (V).Additive := ⟨by intros; rfl⟩
  (V).mapCochainComplexPlus.obj ((W).mapCochainComplexPlus.obj (model hO))

/-- Passage from the explicit affine model to the one used in the
semilinear comparison of complexes. -/
public def tensorDiagramIso : ambientDiagram B r q ≅ modelAmbientDiagram B r q :=
  ((W).mapCochainComplexPlus ⋙ (V).mapCochainComplexPlus).mapIso (tensorExtendedIso hO)

variable [IsAffine S.S.scheme]

/-- The comparison on actual extended diagrams, in the form used by reduction. -/
@[expose] public def modelChartIso (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) :
    largeDiagram (assemble P) ≅ modelAmbientDiagram B r q :=
  affineDiagramIso B r q hw ≪≫ tensorDiagramIso B r q

/-- The comparison comes from the actual affine tensor isomorphism
followed by the isomorphism of the two sheaf models. -/
public theorem modelChartIso_app (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) (d : ℕ) (c : C) :
    ((modelChartIso B r q hw).hom.hom.f (d : ℤ)).app c =
      (((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} T)).map
        ((assemble P).extendXIso E (i := d) (i' := (d : ℤ)) rfl).hom).app c ≫
      (tensorIso (S := S) ⟨B.restrictOpen (r.obj c).unop, hw c, ⊤, isAffineOpen_top _, le_top⟩
        q d).hom ≫ ((W ⋙ V).map (asModelIso S d).hom).app c := by
  change ((affineDiagramIso B r q hw).hom.hom.f (d : ℤ)).app c ≫
    ((W ⋙ V).map ((tensorExtendedIso hO).hom.hom.f (d : ℤ))).app c = _
  erw [tensorExtendedIso_term, Functor.map_comp, NatTrans.comp_app, ← Category.assoc,
    affineDiagramIso_app B r q hw d c, Category.assoc]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
