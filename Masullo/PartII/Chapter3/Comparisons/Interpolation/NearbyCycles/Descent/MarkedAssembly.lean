module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedEvaluation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueResult

/-! Complete II.3.8.4.1. Two geometric inputs for the common affine comparison.
Only the generic recovery map at the original affine is required. -/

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


open AlgebraicGeometry LiftConstants FixedRecovery
attribute [local instance] ResidueFibre.enough
local notation "J" => testTopology p B
variable {e : T} [Algebra.Smooth (T ⧸ P.ideal) B]
local notation "M" => laurentDiagram p B e ⋙ residueGroups p

/-- Affine arc recovery at B together with ordinary Laurent descent
and acyclicity on one perfected presentation gives the common target. -/
public theorem presentation (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (left : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
            Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ,
                (∀ i, Injective (I.X i)) ∧ ∃ t : ArcResolution.sheaves p.val ⟶ I,
                QuasiIso t ∧ QuasiIso ((ArcResolution.modCoefficients p.val).map
                   ((ArcResolution.recovery t).app (CommRingCat.of B))))
    (right : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
             Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ (D : RelativeCech p B) (hM : Presheaf.IsSheaf J M),
                ∀ (a : SimplexCategory) (n : ℕ), 0 < n → IsZero
                  ((((sheafSections J AddCommGrpCat.{u+1}).obj ((simplices he D).obj a)).rightDerived n).obj
                    ⟨M, hM⟩)) :
    let W := AdicCompletion (Ideal.span {(p.val : B)}) B
    Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
      ∃ (A : RelativeCech p B) (E : RelativeLaurent A e), E.HasCommonTarget := by
  apply GenericZero.presentation P he hb hp
  · intro W Y hY
    obtain ⟨I, hi, t, ht, h⟩ := left hY
    exact affine P B hp t ht h
  · intro W hY
    obtain ⟨D, hM, h⟩ := right hY
    exact ⟨D, FixedResidue.common he D hM h⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
