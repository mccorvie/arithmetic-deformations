module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMarkedPositive

/-! Complete II.3.8.4.1. A basis of covering arrows with exact
positive Čech rows for the reduced Laurent presheaf. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open CategoryTheory Opposite

/-- Every covering sieve contains a single covering arrow with
relative powers giving exact cochains in all positive degrees. -/
@[expose] public def CechBasis {C : Type (u+1)} [Category.{u} C]
    (J : GrothendieckTopology Cᵒᵖ) (A : C ⥤ AddCommGrpCat.{u+1}) : Prop :=
  ∀ (X : C) (S : Sieve (op X)), S ∈ J (op X) →
    ∃ (Y : C) (f : X ⟶ Y) (D : PowersOf f), S f.op ∧
      Sieve.ofArrows _ (fun _ : Unit ↦ f.op) ∈ J (op X) ∧ D.Positive A

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

open LiftConstants
local notation "J" => testTopology p B
local notation "N" => laurentDiagram p B e ⋙ residueGroups p
local notation "A" => opOp 𝒯 ⋙ (N)
local notation "L" => Sharp.tilt p B e

/-- The covering sieves used in the fixed-point calculation admit
single-arrow refinements with exact positive cochains for the
actual first-precision coefficients. -/
public theorem marked_basis (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    CechBasis (testTopology p B) (A) := by
  intro X S hS
  obtain ⟨Y, f, hf, hu⟩ := (MarkedCover.mem_iff P hp S).mp hS
  obtain ⟨D⟩ := marked_system P he f.unop hu
  exact ⟨Y.unop, f.unop, D, hf, test_cover f.unop hu, marked_positive P he f.unop hu D⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
