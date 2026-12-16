module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericSections

/-! Complete II.3.8.4.1. Compare the two derived objects on the marked
site, retaining the two integral maps out of the tilted constants. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory TauCeti PrimeComparison DerivedCategory AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}

/-- The integral span on the marked site completes to a commutative
square whose remaining sides become equivalences after reduction. -/
public theorem common (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    ∃ w : CommonTarget p.val (sections p B) (ResidueFibre.fixed p B e),
      lift he ≫ w.left = ResidueFibre.restriction p B e ≫ w.right := by
  have h := lift_pow (B := B) P he hp 1
  have k := ResidueFibre.restriction_pow (B := B) P he hp 1
  rw [pow_one] at h k
  exact CommonTarget.fill _ _ h k

variable [Algebra.Smooth (T ⧸ P.ideal) B]

/-- The affine criterion now needs recovery for the generic cochains
and for the completed Frobenius fibre, each on its own side. -/
public theorem presentation (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (left : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
            let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
            Nonempty Y → Nonempty (CommonTarget p.val
              (EtaleCoefficients.integralSections Y) (sections p B)))
    (right : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
             Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ A : RelativeCech p B, Nonempty (CommonTarget p.val
                (Q.obj (LiftConstants.completedFixed p (Reflection.action he A))) (ResidueFibre.fixed p B e))) :
    let W := AdicCompletion (Ideal.span {(p.val : B)}) B
    let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
    Nonempty Y → ∃ (A : RelativeCech p B) (E : RelativeLaurent A e), E.HasCommonTarget :=
  ResidueFibre.presentation P he hb hp
    (fun hY ↦ (recovery_iff P he hp _).mpr (left hY)) right


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
