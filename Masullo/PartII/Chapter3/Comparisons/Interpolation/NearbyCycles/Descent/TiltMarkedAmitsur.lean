module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurLeg

/-! Complete II.3.8.4.1. Realization of each completed Amitsur term on
the site of perfect marked tests. -/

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

/-- For each generating cover, the actual n+1 relative coproduct in
marked tests exists. Its mod-p reduction is the ring completion of
the n-th Amitsur term with the ordered maps from all factors. -/
public theorem marked_amitsur (he : P.ideal = Ideal.span {e}) {X Y : 𝒯}
    (f : X ⟶ Y) (hf : IsArcAt p.val ((perfectResidue p B).map f).hom) (n : ℕ) :
    let U := markedCover P he f hf
    let A := (amitsur p.val n).T.B U
    let I := (Ideal.span {U.d}).map (algebraMap U.R A)
    let j := algebraMap A (AdicCompletion I A)
    ∃ (Z : 𝒯) (b : X ⟶ Z) (s : Fin (n+1) → (Y ⟶ Z))
      (i : ModP Z.obj.ring p.val ≃+* AdicCompletion I A),
      TestPower P f b s ∧ i.toRingHom.comp (TiltPair.restrict P b) = j.comp (algebraMap U.R A) ∧
      ∀ k, i.toRingHom.comp (TiltPair.restrict P (s k)) = j.comp (amitsurLeg U n k) := by
  let U := markedCover P he f hf
  let A := (amitsur p.val n).T.B U
  have hA : Powers p.val A := amitsur_powers U (marked_powers P X) (marked_powers P Y) n
  have hz : (p.val : A) = 0 := by
    rw [← map_natCast (algebraMap U.R A), U.char, map_zero]
  have fg : ((Ideal.span {U.d}).map (algebraMap U.R A)).FG :=
    Ideal.FG.map (Submodule.fg_span_singleton _) _
  exact realize_power P he f _ _ (hA.complete hz fg) (completed_algebra (A := A) U.d)
    ((amitsur_raw U n).completed U.d)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
