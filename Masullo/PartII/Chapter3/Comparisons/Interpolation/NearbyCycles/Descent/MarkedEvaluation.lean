module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedDerived
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCriterion

/-! Complete II.3.8.4.1. Recover the generic input of the comparison
from one affine evaluation of the p-adic arc resolution. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B

open LiftConstants
local notation "G" => forget p B
local notation "J" => testTopology p B
local notation "K" => GrothendieckTopology.over (topology (Subtype.val p)) (op (CommRingCat.of B))

local notation "L" => topology (Subtype.val p)
local notation "b" => op (CommRingCat.of B)
open HomologicalComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
local notation "N" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ
variable (B)
  {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- Restrict an affine arc resolution to the marked site. -/
@[expose] public def restrictMap (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) :
    GenericZero.model p B ⟶ restricted P B hp I :=
  ObjectProperty.homMk ((modelIso P B hp).hom ≫
    ((pull P B hp).mapHomologicalComplex Z).map (extendMap t N))

/-- The restricted resolution still computes the marked complex. -/
public theorem restrict_quasi (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    QuasiIso (restrictMap P B hp t).hom := by
  have : QuasiIso (extendMap t N) := (quasiIso_extendMap_iff t N).mpr ht
  exact inferInstanceAs (QuasiIso ((modelIso P B hp).hom ≫
    ((pull P B hp).mapHomologicalComplex Z).map (extendMap t N)))

variable [∀ i, Injective (I.X i)]

private def transport {C D : Type*} [Category* C] [Abelian C] [Category* D]
    [HasDerivedCategory C] (U : DerivedCategory.Plus C ⥤ D)
    {M W : CochainComplex.Plus C} (f : M ⟶ W) (hf : QuasiIso f.hom) :
    (DerivedCategory.Plus.Q ⋙ U).obj M ≅ (DerivedCategory.Plus.Q ⋙ U).obj W := by
  have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map f)) :=
    (isIso_Q_map_iff_quasiIso C _).mpr hf
  have : IsIso (DerivedCategory.Plus.Q.map f) :=
    isIso_of_fully_faithful DerivedCategory.Plus.ι _
  exact U.mapIso (asIso (DerivedCategory.Plus.Q.map f))

/-- At the integral level, derived sections on marked tests are computed
by the value of the affine arc resolution at B itself. -/
public def evaluationIso (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    GenericZero.sections p B ≅
      Q.obj (((ArcResolution.sections I).obj (CommRingCat.of B)).extend N) := by
  exact transport ((ResidueFibre.sections p B).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι)
    (restrictMap P B hp t) (restrict_quasi P B hp t ht) ≪≫ compute P B hp I

/-- Only recovery at the original affine is required. No comparison on
any terms of its perfected Čech presentation enters the generic input. -/
public theorem affine (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t)
    (h : QuasiIso ((ArcResolution.modCoefficients p.val).map
      ((ArcResolution.recovery t).app (CommRingCat.of B)))) :
    let W := AdicCompletion (Ideal.span {(p.val : B)}) B
    let Y := AlgebraicGeometry.Spec (CommRingCat.of (Localization.Away (p.val : W)))
    Nonempty (CommonTarget p.val (EtaleCoefficients.integralSections Y) (GenericZero.sections p B)) := by
  let f := extendMap ((ArcResolution.recovery t).app (CommRingCat.of B)) N
  have hf := (FiniteFixed.isIso_derivedReduction_map_iff p.val f).mpr h
  let w := CommonTarget.ofMap _ hf
  exact ⟨(w.pre (Generic.integralIso p.val (CommRingCat.of B)).symm).post
    (evaluationIso P B hp t ht).symm⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
