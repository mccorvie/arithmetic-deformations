module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartFamilyScalars

/-! Semilinear restriction and descent on derived sections. -/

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

private theorem squareOfInverse {D : Type*} [Category* D] {I J K L : D}
    (a : I ≅ J) (b : K ≅ L) (f : I ⟶ K) (g : J ⟶ L)
    (h : a.inv ≫ f = g ≫ b.inv) : a.hom ≫ g = f ≫ b.hom := by
  apply (cancel_epi a.inv).mp
  rw [a.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc,
    b.inv_hom_id, Category.comp_id]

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
open Linear.Transition
attribute [local instance] chartEnough chartAdd chartConst additiveMapΓ
variable {C : Type u} [Preorder C]
  (s : C ⥤ B.obj.thickening.target.scheme.Opensᵒᵖ)
  {R : Type u} [CommRing R] (q : R →+* Γ(S.S.scheme, ⊤))
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)
local notation:max "mc" P:arg => Functor.mapCochainComplexPlus P
local notation:max "mh" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "rf" P:arg => Functor.rightDerivedFunctorPlus P
local notation "Q₀" => HomotopyCategory.Plus.quotient _
local notation "V" => onCharts s A
local notation "V'" => onCharts s R
local notation "Z" => scalars J q

/-- Descent respects restriction of the module action on a sheaf complex. -/
public theorem chartMap_ambientScalars
    (hs : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (s.obj c).unop})
    (Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} A))) :
    (chartLimitScalars q ((mc V).obj Y)).hom ≫
        (ModuleCat.restrictScalars q).mapDerivedCategory.map
          (Plus.ι.map ((chartMap s A hs).app ((Q₀).obj Y))) =
      Plus.ι.map ((chartMap s R hs).app ((Q₀).obj ((mc Z).obj Y))) ≫
        Plus.ι.map (ambientScalars q B ((Q₀).obj Y)).hom := by
  let : EnoughInjectives (Sheaf J AddCommGrpCat.{u+1}) :=
    Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _
  have : PreservesFiniteLimits (underlying R J) := limitsForget.{u,u,u,u+1} J R
  have : PreservesFiniteColimits (underlying R J) := colimitsForget.{u,u,u,u+1} J R
  have : PreservesFiniteLimits (underlying A J) := limitsForget.{u,u,u,u+1} J A
  have : PreservesFiniteColimits (underlying A J) := colimitsForget.{u,u,u,u+1} J A
  have e := chartMap_scalars s q hs ((Q₀).obj Y)
  let a := (chartScalarsIso C q).app ((mh V).obj ((Q₀).obj Y))
  let b := ambientScalars q B ((Q₀).obj Y)
  have h := squareOfInverse a b ((chartMap s R hs).app ((Q₀).obj ((mc Z).obj Y)))
    ((ModuleCat.restrictScalars q).mapDerivedCategoryPlus.map ((chartMap s A hs).app ((Q₀).obj Y))) e
  exact (Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map h).trans (Plus.ι.map_comp _ _))

/-- A morphism to a scalar restriction of an ambient complex induces
the same semilinear map on the chart computation as on derived sections. -/
public theorem chartMap_semilinear
    (hs : ∀ x : B.obj.thickening.target.scheme, IsFiltered {c : C // x ∈ (s.obj c).unop})
    {X : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} R))}
    {Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} A))}
    (φ : X ⟶ (mc Z).obj Y) :
    chartLimitStep q (Y := (mc V).obj Y) ((mc V').map φ) ≫
        (ModuleCat.restrictScalars q).mapDerivedCategory.map
          (Plus.ι.map ((chartMap s A hs).app ((Q₀).obj Y))) =
      Plus.ι.map ((chartMap s R hs).app ((Q₀).obj X)) ≫
        Plus.ι.map ((sectionsOver.{u+1} («J» := J) R (Sheaf.Γ J AddCommGrpCat.{u+1})).rightDerivedFunctorPlus.map
          (Plus.Qh.map ((Q₀).map φ))) ≫ Plus.ι.map (ambientScalars q B ((Q₀).obj Y)).hom := by
  have hn := (chartMap s R hs).naturality ((Q₀).map φ)
  have h := congrArg Plus.ι.map hn
  rw [Functor.map_comp, Functor.map_comp] at h
  erw [chartLimitStep, Category.assoc, chartMap_ambientScalars, ← Category.assoc, h, Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
