module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedSections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfALocalizedSite

/-! Complete II.3.8.4.1. Restriction from all affine rings to the marked
tests preserves injectives and commutes with associated sheaves. -/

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
open Stacks.Cohomology.LocalizedSite
variable (B)

/-- Restrict to the slice and then to its dense subsite. -/
@[expose] public def pull (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    Sheaf L AddCommGrpCat.{u+1} ⥤ Sheaf J AddCommGrpCat.{u+1} :=
  (L).overPullback _ b ⋙ (equiv (B := B) P hp).inverse

/-- The associated sheaf of the restricted presheaf is the restriction
of the associated sheaf on the affine site. -/
public def pullIso (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
      ((G).op ⋙ (Over.forget b).op) ⋙ presheafToSheaf J _ ≅
    presheafToSheaf L _ ⋙ pull P B hp :=
  Functor.isoWhiskerLeft ((Functor.whiskeringLeft _ _ _).obj (Over.forget b).op)
    (commute (B := B) P hp) ≪≫
    Functor.isoWhiskerRight
      ((Over.forget b).pushforwardContinuousSheafificationCompatibility
        AddCommGrpCat.{u+1} K L) (equiv (B := B) P hp).inverse

/-- Evaluating at B computes compatible families on the marked tests for
a sheaf originally defined on all affine rings. -/
public def pullSections (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    pull P B hp ⋙ ResidueFibre.sections p B ≅
      (sheafSections L AddCommGrpCat.{u+1}).obj (op b) := by
  let E := equiv (B := B) P hp
  let U := (L).overPullback AddCommGrpCat.{u+1} b
  let V := (sheafSections K AddCommGrpCat.{u+1}).obj (op (Over.mk (𝟙 b)))
  exact Functor.isoWhiskerLeft (pull P B hp) (sectionsIso (B := B) P hp) ≪≫
    Functor.isoWhiskerLeft U (Functor.isoWhiskerRight E.counitIso V)

/-- An injective affine sheaf remains injective after restriction. -/
public instance pull_injective (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (pull P B hp).PreservesInjectiveObjects := by
  have : ((L).overPullback AddCommGrpCat.{u+1} b).PreservesInjectiveObjects :=
    preservesInjectiveObjects_overPullback.{u,u+1,u+1} L b
  unfold pull
  infer_instance

/-- Exactness of restriction on abelian sheaves. -/
public instance pull_colimits (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    PreservesFiniteColimits (pull P B hp) := by
  have : PreservesFiniteColimits ((L).overPullback AddCommGrpCat.{u+1} b) :=
    preservesFiniteColimits_overPullback.{u,u+1,u+1} L b
  unfold pull
  infer_instance

/-- Restriction preserves finite limits. -/
public instance pull_limits (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    PreservesFiniteLimits (pull P B hp) := by
  unfold pull
  infer_instance


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
