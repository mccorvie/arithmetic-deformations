module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedModel
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResolve

/-! Complete II.3.8.4.1. Compute derived sections on marked tests from a
bounded below complex of injective affine arc sheaves. -/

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

attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts in
/-- Restriction on abelian sheaves is additive. -/
public instance pull_additive (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (pull P B hp).Additive := by infer_instance

/-- Restrict the extended resolution to the site of marked tests. -/
@[expose] public def restricted (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf L AddCommGrpCat.{u+1}) ℕ) :
    CochainComplex.Plus (Sheaf J AddCommGrpCat.{u+1}) := by
  let M := I.extend N
  exact ⟨((pull P B hp).mapHomologicalComplex Z).obj M, 0, by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ (pull P B hp).map_isZero (I.isZero_extend_X N i
      (fun j ↦ by rw [ComplexShape.embeddingUpNat_f]; omega))⟩

/-- The global comparison before passing to the derived category. -/
public def ordinary (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf L AddCommGrpCat.{u+1}) ℕ) :
    ((ResidueFibre.sections p B).mapHomologicalComplex Z).obj (restricted P B hp I).obj ≅
      ((ArcResolution.sections I).obj (CommRingCat.of B)).extend N :=
  (NatIso.mapHomologicalComplex (pullSections P B hp) Z).app (I.extend N) ≪≫
    (mapHomologicalComplexExtendIso
      ((sheafSections L AddCommGrpCat.{u+1}).obj (op b)) I N).symm

/-- The derived sections of the restricted complex are the value of the
original resolution on the affine algebra B. -/
public def compute (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf L AddCommGrpCat.{u+1}) ℕ) [∀ i, Injective (I.X i)] :
    (ResidueFibre.derivedSections p B).obj (restricted P B hp I) ≅
      Q.obj (((ArcResolution.sections I).obj (CommRingCat.of B)).extend N) := by
  have hi (i : ℤ) : Injective ((restricted P B hp I).obj.X i) :=
    inferInstanceAs (Injective ((pull P B hp).obj ((I.extend N).X i)))
  exact (GenericUnit.deriveIso (ResidueFibre.sections p B) (restricted P B hp I)).symm ≪≫
    Q.mapIso (ordinary P B hp I)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
