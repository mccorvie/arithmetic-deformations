module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Zigzag

/-! Complete II.3.8.4.1. Use the common integral object of derived
locally constant sections on the marked site in the affine criterion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits TauCeti PrimeComparison DerivedCategory AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

/-- Compare the two derived objects on the marked site without any
hypothesis about recovery by a Čech diagram. -/
public def onSite (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    CommonTarget p.val (constants p B e) (fixed p B e) := by
  have h := restriction_pow (B := B) P he hp 1
  rw [pow_one] at h
  exact CommonTarget.ofMap _ h

/-- If the completed fixed cochains recover the fixed object of the
marked site, the desired right-hand term can be replaced in either
direction by the derived locally constant sections. -/
public theorem fixed_iff (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (A : RelativeCech p B)
    (h : Nonempty (CommonTarget p.val
      (Q.obj (LiftConstants.completedFixed p (Reflection.action he A))) (fixed p B e)))
    (Z : DerivedCategory AddCommGrpCat.{u+1}) :
    Nonempty (CommonTarget p.val Z (Reflection.fixed he A)) ↔
      Nonempty (CommonTarget p.val Z (constants p B e)) := by
  obtain ⟨w⟩ := h
  obtain ⟨v⟩ := w.join (onSite P he hp).reverse
  have hi := LiftConstants.completeFixed_pow he A 1
  rw [pow_one] at hi
  obtain ⟨t⟩ := (CommonTarget.ofMap _ hi).join v
  exact ⟨fun ⟨u⟩ ↦ u.join t, fun ⟨u⟩ ↦ u.join t.reverse⟩

variable [Algebra.Smooth (T ⧸ P.ideal) B]

/-- Two recoveries now suffice, one relating the generic étale object
to the derived locally constant sections, and one comparing fixed cochains
with the fixed object after derived sections. -/
public theorem presentation (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (left : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
            let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
            Nonempty Y → Nonempty (CommonTarget p.val
              (EtaleCoefficients.integralSections Y) (constants p B e)))
    (right : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
             Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ A : RelativeCech p B, Nonempty (CommonTarget p.val
                (Q.obj (LiftConstants.completedFixed p (Reflection.action he A))) (fixed p B e))) :
    let W := AdicCompletion (Ideal.span {(p.val : B)}) B
    Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
      ∃ (A : RelativeCech p B) (E : RelativeLaurent A e), E.HasCommonTarget := by
  apply Reflection.common_presentation P he hb hp
  intro W Y hY
  obtain ⟨A, hA⟩ := right hY
  exact ⟨A, (fixed_iff P he hp A hA _).mpr (left hY)⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
