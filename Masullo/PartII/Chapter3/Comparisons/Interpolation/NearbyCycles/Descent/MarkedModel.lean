module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedCollect
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedPull
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecovery

/-! Complete II.3.8.4.1. Pull the actual étale complexes from the affine
site to the marked site, before computing their derived sections. -/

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
open HomologicalComplex
local notation "N" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ
variable (B)

/-- Forget the marking of a presheaf argument, retaining its residue. -/
@[expose] public def pre :
    (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) ⥤
      ((𝒯)ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  (Functor.whiskeringLeft _ _ _).obj ((G).op ⋙ (Over.forget b).op)

/-- Precomposition acts on morphisms pointwise. -/
public instance pre_additive : (pre P B).Additive := by
  unfold pre
  infer_instance

/-- The presheaf complex over the marked tests is the restriction of
the simultaneous big étale model on rings. -/
public def presheafIso :
    GenericZero.presheaves p B ≅
      ((pre P B).mapHomologicalComplex Z).obj ((ArcResolution.presheaves p.val).extend N) :=
  (collectIso (((pre P B).mapHomologicalComplex (.up ℕ)).obj
    (ArcResolution.presheaves p.val))).symm ≪≫
    mapHomologicalComplexExtendIso (pre P B) (ArcResolution.presheaves p.val) N

/-- The sheafified complex on marked tests can be computed by first
sheafifying on all rings, then applying exact restriction. -/
public def modelIso (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (GenericZero.model p B).obj ≅
      ((pull P B hp).mapHomologicalComplex Z).obj ((ArcResolution.sheaves p.val).extend N) :=
  ((presheafToSheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).mapIso (presheafIso P B) ≪≫
    (NatIso.mapHomologicalComplex (pullIso P B hp) Z).app
      ((ArcResolution.presheaves p.val).extend N) ≪≫
    ((pull P B hp).mapHomologicalComplex Z).mapIso
      (mapHomologicalComplexExtendIso (presheafToSheaf L AddCommGrpCat.{u+1})
        (ArcResolution.presheaves p.val) N).symm


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
