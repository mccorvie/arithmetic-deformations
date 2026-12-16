module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartAcyclic
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! Scalar restriction and derived limits of the diagrams of affine charts. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
universe u
variable (C : Type u) [SmallCategory C] {A S : Type u} [CommRing A] [CommRing S]

local instance chartEnough (R : Type u) [CommRing R] :
    EnoughInjectives (C ⥤ ModuleCat.{u+1} R) := CoefficientReduction.enoughDiagrams

local instance chartConst (R : Type u) [CommRing R] :
    (Functor.const C (C := ModuleCat.{u+1} R)).Additive := ⟨by intros; rfl⟩

local instance chartAdd (R : Type u) [CommRing R] :
    (lim (J := C) (C := ModuleCat.{u+1} R)).Additive :=
  constLimAdj.right_adjoint_additive

variable (q : A →+* S)
local notation "V" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)

theorem chartWhiskerFinite {D E : Type*} [Category* D] [Category* E]
    [HasFiniteLimits D] [HasFiniteColimits D] (H : D ⥤ E) [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] :
    PreservesFiniteLimits ((Functor.whiskeringRight C _ _).obj H) ∧
      PreservesFiniteColimits ((Functor.whiskeringRight C _ _).obj H) :=
  ⟨⟨fun _ _ _ => whiskeringRight_preservesLimitsOfShape H⟩,
   ⟨fun _ _ _ => whiskeringRight_preservesColimitsOfShape H⟩⟩

/-- Restricting the scalar action commutes with derived chart limits. -/
@[expose] def chartScalarsIso :
    (V).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ (lim (J := C) (C := ModuleCat.{u+1} A)).rightDerivedFunctorPlus ≅
      (Plus.Qh ⋙ (lim (J := C) (C := ModuleCat.{u+1} S)).rightDerivedFunctorPlus) ⋙
        (ModuleCat.restrictScalars q).mapDerivedCategoryPlus := by
  let H := ModuleCat.restrictScalars.{u+1} q
  have : H.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).isRightAdjoint
  have : H.IsLeftAdjoint := (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} q).isLeftAdjoint
  let W := (Functor.whiskeringRight C _ _).obj H
  have : PreservesFiniteLimits W := (chartWhiskerFinite C H).1
  have : PreservesFiniteColimits W := (chartWhiskerFinite C H).2
  let T := lim (J := C) (C := ModuleCat.{u+1} S)
  let L := lim (J := C) (C := ModuleCat.{u+1} A)
  let t : T ⋙ H ≅ W ⋙ L := preservesLimitNatIso H
  exact Functor.isoWhiskerRight W.mapDerivedCategoryPlusFactorsh.symm
      (lim (J := C) (C := ModuleCat.{u+1} A)).rightDerivedFunctorPlus ≪≫
    Functor.isoWhiskerLeft Plus.Qh
      (Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
        W H T L t.symm (fun I _ => chartRestriction_acyclic q I))

variable {C}
open StacksDraft.StupidFiltration
variable {X X' : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)}
  {Y Y' : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)}

/-- Derived limit of a chain map of bounded below diagrams. -/
@[expose] def chartLimitMap (a : X ⟶ X') : chartLimit X ⟶ chartLimit X' :=
  let L := lim (J := C) (C := ModuleCat.{u+1} A)
  (derivedUnbounded L).map ((HomotopyCategory.Plus.quotient _).map a)

/-- Derived chart limits send quasi-isomorphisms to isomorphisms. -/
theorem chartLimitMap_isIso (a : X ⟶ X') (ha : QuasiIso a.hom) :
    IsIso (chartLimitMap a) := by
  let j := (HomotopyCategory.Plus.quotient _).map a
  have hj : HomotopyCategory.Plus.quasiIso _ j := by
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom,
      HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact ha
  have : IsIso (Plus.Qh.map j) :=
    Localization.inverts Plus.Qh (HomotopyCategory.Plus.quasiIso _) j hj
  let L := lim (J := C) (C := ModuleCat.{u+1} A)
  exact (L.rightDerivedFunctorPlus ⋙ Plus.ι).map_isIso (Plus.Qh.map j)

/-- The base change isomorphism on a chart complex. -/
@[expose] def chartLimitScalars (Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)) :
    chartLimit ((V).mapCochainComplexPlus.obj Y) ≅
      (ModuleCat.restrictScalars q).mapDerivedCategory.obj (chartLimit Y) :=
  Plus.ι.mapIso ((chartScalarsIso C q).app ((HomotopyCategory.Plus.quotient _).obj Y))

/-- Derived limit of a semilinear morphism of diagrams. -/
@[expose] def chartLimitStep (a : X ⟶ (V).mapCochainComplexPlus.obj Y) :
    chartLimit X ⟶ (ModuleCat.restrictScalars q).mapDerivedCategory.obj (chartLimit Y) :=
  chartLimitMap a ≫ (chartLimitScalars q Y).hom

theorem chartLimitMap_comp {Z : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} A)}
    (a : X ⟶ X') (b : X' ⟶ Z) :
    chartLimitMap (a ≫ b) = chartLimitMap a ≫ chartLimitMap b := by
  unfold chartLimitMap
  rw [Functor.map_comp, Functor.map_comp]
  rfl

theorem chartLimitScalars_natural (b : Y ⟶ Y') :
    chartLimitMap ((V).mapCochainComplexPlus.map b) ≫ (chartLimitScalars q Y').hom =
      (chartLimitScalars q Y).hom ≫
        (ModuleCat.restrictScalars q).mapDerivedCategory.map (chartLimitMap b) := by
  have h := (chartScalarsIso C q).hom.naturality ((HomotopyCategory.Plus.quotient _).map b)
  exact (Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map h).trans (Plus.ι.map_comp _ _))

/-- Passing a square of semilinear diagram morphisms to derived limits. -/
theorem chartLimitStep_square (a : X ⟶ (V).mapCochainComplexPlus.obj Y)
    (b : X' ⟶ (V).mapCochainComplexPlus.obj Y') (i : X ⟶ X') (j : Y ⟶ Y')
    (h : a ≫ (V).mapCochainComplexPlus.map j = i ≫ b) :
    chartLimitStep q a ≫ (ModuleCat.restrictScalars q).mapDerivedCategory.map (chartLimitMap j) =
      chartLimitMap i ≫ chartLimitStep q b := by
  unfold chartLimitStep
  rw [Category.assoc, ← chartLimitScalars_natural, ← Category.assoc, ← chartLimitMap_comp,
    h, chartLimitMap_comp, Category.assoc]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
