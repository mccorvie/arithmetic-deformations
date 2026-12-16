module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechAcyclic
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedAssembly
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSheaf

/-! Complete II.3.8.4.1. Higher Laurent vanishing on all perfect
marked tests and the fixed-point side of the affine comparison. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

open LiftConstants
local notation "N" => laurentDiagram p B e ⋙ residueGroups p
local notation "L" => Sharp.tilt p B e

open Limits FixedRecovery DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough

/-- The actual Laurent sheaf after reduction modulo p is acyclic
for evaluation on every marked perfect test. -/
public theorem marked_acyclic (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (Z : (𝒯)ᵒᵖᵒᵖ)
    (n : ℕ) (hn : 0 < n) :
    IsZero ((((sheafSections (testTopology p B) AddCommGrpCat.{u+1}).obj Z).rightDerived n).obj
      ⟨N, TiltSpread.ordinary P he hp⟩) := by
  exact CechBasis.acyclic (J := testTopology p B) (A := ⟨N, TiltSpread.ordinary P he hp⟩)
    (marked_basis P he hp) Z.unop.unop n hn

/-- On any perfected relative presentation the fixed-point complex
and the marked sheaf have a common target after reduction. -/
public theorem marked_fixed (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (D : RelativeCech p B) :
    Nonempty (CommonTarget p.val
      (Q.obj (completedFixed p (Reflection.action he D))) (ResidueFibre.fixed p B e)) :=
  FixedResidue.common he D (TiltSpread.ordinary P he hp) fun a ↦
    marked_acyclic P he hp ((simplices he D).obj a)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
