module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPowerTransport

/-! Complete II.3.8.4.1. Ring models for arbitrary choices of the
marked powers occurring in a Čech diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action Terms.ring Terms.action

/-- The same completed tensor powers compute reductions for any
choice of marked Čech objects, with the parameter and legs tracked. -/
public theorem TestPower.ring_model (he : P.ideal = Ideal.span {e}) {X Y Z : 𝒯}
    (f : X ⟶ Y) (hf : IsArcAt p.val ((perfectResidue p B).map f).hom) (n : ℕ)
    {a : X ⟶ Z} {s : Fin (n+1) → (Y ⟶ Z)} (hs : TestPower P f a s) :
    let U := markedCover P he f hf
    let A := (amitsur p.val n).T.B U
    let I := (Ideal.span {U.d}).map (algebraMap U.R A)
    let j := algebraMap A (AdicCompletion I A)
    ∃ i : ModP Z.obj.ring p.val ≃+* AdicCompletion I A,
      i (parameter P e Z) = j (algebraMap U.R A U.d) ∧
      ∀ k, i.toRingHom.comp (TiltPair.restrict P (s k)) = j.comp (amitsurLeg U n k) := by
  obtain ⟨W, b, t, i, ht, hb, hi⟩ := marked_amitsur P he f hf n
  obtain ⟨u, hu, hu'⟩ := hs.transport P ht i
  refine ⟨u, ?_, fun k ↦ (hu' k).trans (hi k)⟩
  rw [← restrict_parameter P e a]
  exact RingHom.congr_fun (hu.trans hb) (parameter P e X)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
