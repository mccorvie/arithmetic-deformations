module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Acyclic
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
Linear chart descent for the explicit ambient complex. Affine acyclicity
is checked on the underlying abelian PD forms. The isomorphism on derived
sections retains the given action through the Γ-Spec map.
-/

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

private def ambientTop : ambientΓ B ≅ (sheafSections J (ModuleCat.{u+1} A)).obj (op ⊤) := by
  let i := Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u+1} isTerminalTop
  exact NatIso.ofComponents (fun M => ModuleCat.isoMk (i.app ((U).obj M))
    (fun a => (i.hom.naturality (action M a).asHom).symm))
      (fun g => (ab A).map_injective (i.hom.naturality ((U).map g)))

variable {C : Type u} [Preorder C]
  (r : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
  {T : Type u} [CommRing T] (q : T ≃+* Γ(S.S.scheme, ⊤))

local notation "H" => ModuleCat.restrictScalars q.toRingHom
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) H

/-- Evaluate on chart opens, transporting the base action along the
prescribed identification of base rings. -/
@[expose] public def ambientEvaluation :
    Sheaf J (ModuleCat.{u+1} A) ⥤ C ⥤ ModuleCat.{u+1} T :=
  onCharts r A ⋙ (Functor.whiskeringRight C _ _).obj (ModuleCat.restrictScalars.{u+1} q.toRingHom)

private instance evalAdditive : (ambientEvaluation B r q).Additive where
  map_add := by intros; rfl

/-- The linear complex of PD forms on chart opens, over the actual
coefficient ring. No resolution is made in its definition. -/
@[expose] public def ambientDiagram :
    CochainComplex.Plus (C ⥤ ModuleCat.{u+1} T) :=
  letI : (ambientEvaluation B r q).Additive := ⟨by intros; rfl⟩
  (ambientEvaluation B r q).mapCochainComplexPlus.obj K

private def projected :
    ambientΓ B ⋙ ModuleCat.restrictScalars.{u+1} q.toRingHom ⟶
      ambientEvaluation B r q ⋙ lim := by
  let D := ModuleCat.restrictScalars.{u+1} q.toRingHom
  have : D.IsEquivalence := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u,u+1} q).isEquivalence_functor
  have : D.IsRightAdjoint := D.asEquivalence.symm.toAdjunction.isRightAdjoint
  let a := (ambientTop B).hom ≫ toChartLimit r A
  let b := preservesLimitNatIso («J» := C) D
  exact Functor.whiskerRight a D ≫ Functor.whiskerLeft (onCharts r A) b.hom

private theorem projected_isIso
    (hf : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (I : Sheaf J (ModuleCat.{u+1} A)) [Injective I] :
    IsIso ((projected B r q).app I) := by
  let D := ModuleCat.restrictScalars.{u+1} q.toRingHom
  have : D.IsEquivalence := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u,u+1} q).isEquivalence_functor
  have : D.IsRightAdjoint := D.asEquivalence.symm.toAdjunction.isRightAdjoint
  let b := preservesLimitNatIso («J» := C) D
  have := toChartLimit_isIso r I hf
  exact inferInstanceAs (IsIso (D.map ((ambientTop B).hom.app I ≫ (toChartLimit r A).app I) ≫
    b.hom.app ((onCharts r A).obj I)))

private theorem ambient_injective
    (hf : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (I : Sheaf J (ModuleCat.{u+1} A)) [Injective I] :
    Injective ((ambientEvaluation B r q).obj I) := by
  let D := ModuleCat.restrictScalars.{u+1} q.toRingHom
  have : D.IsEquivalence := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u,u+1} q).isEquivalence_functor
  have : D.IsRightAdjoint := D.asEquivalence.symm.toAdjunction.isRightAdjoint
  have : D.PreservesInjectiveObjects :=
    ⟨fun {Y} hy => D.asEquivalence.symm.toAdjunction.map_injective Y hy⟩
  let V := (Functor.whiskeringRight C _ _).obj D
  have : V.PreservesInjectiveObjects := CoefficientReduction.whisker_injectives D
  have := onCharts_injective r I hf
  exact V.injective_obj ((onCharts r A).obj I)

private theorem ambient_quasi (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme)
    (r.obj c).unop) (I : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} A)))
    (a : (K).obj ⟶ I.obj) (ha : QuasiIso a) (hi : ∀ n, Injective (I.obj.X n)) :
    QuasiIso (((ambientEvaluation B r q).mapHomologicalComplex upZ).map a) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro c
  let D := ModuleCat.restrictScalars.{u+1} q.toRingHom
  have : D.IsEquivalence := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u,u,u+1} q).isEquivalence_functor
  have : D.IsRightAdjoint := D.asEquivalence.symm.toAdjunction.isRightAdjoint
  let E := (sheafSections J (ModuleCat.{u+1} A)).obj (r.obj c)
  have : QuasiIso ((E.mapHomologicalComplex upZ).map a) :=
    ambient_affine B (r.obj c).unop (hw c) I a ha hi
  exact inferInstanceAs (QuasiIso ((D.mapHomologicalComplex upZ).map
    ((E.mapHomologicalComplex upZ).map a)))

/-- The derived linear sections on an ambient thickening are the derived
limit of its actual PD forms evaluated on any affine chart system with
filtered point neighborhoods. -/
public def ambientChartIso
    (hf : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (hw : ∀ c, IsAffineOpen (X := B.obj.thickening.target.scheme) (r.obj c).unop) :
    (ModuleCat.restrictScalars.{u+1} q.toRingHom).mapDerivedCategory.obj
      (Plus.ι.obj (explicitSections B)) ≅ chartLimit (ambientDiagram B r q) := by
  letI : EnoughInjectives (C ⥤ ModuleCat.{u+1} T) := CoefficientReduction.enoughDiagrams
  letI : (Functor.const C (C := ModuleCat.{u+1} T)).Additive := ⟨by intros; rfl⟩
  let L := lim («J» := C) (C := ModuleCat.{u+1} T)
  letI : L.Additive := constLimAdj.right_adjoint_additive
  exact deriveDiagram (ambientΓ B) (ambientEvaluation B r q) L
    (ModuleCat.restrictScalars.{u+1} q.toRingHom) (projected B r q)
    (fun I _ => projected_isIso B r q hf I) (fun I _ => ambient_injective B r q hf I)
    K (ambient_quasi B r q hw)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
