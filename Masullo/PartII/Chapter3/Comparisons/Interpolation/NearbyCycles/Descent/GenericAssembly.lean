module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericProjection
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryResult

/-! Complete II.3.8.4.1. Two tests on explicit maps of complexes, with
independent choices of injective replacements, give the affine criterion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
universe u

open CategoryTheory TauCeti PrimeComparison AlgebraicGeometry LiftConstants
attribute [local instance] ResidueFibre.enough
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {e : T} (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
    [Algebra.Smooth (T ⧸ P.ideal) B]

/-- Each condition is on ordinary complexes. On the generic side the map is
restriction to all marked tests. On the Laurent side the condition is on
individual terms of one perfected presentation, before taking fixed points. -/
public theorem presentation (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (left : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
            let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
            Nonempty Y →
              ∃ I : CochainComplex.Plus (Sheaf (testTopology p B) AddCommGrpCat.{u+1}),
                (∀ i, Injective (I.obj.X i)) ∧ ∃ t : GenericZero.model p B ⟶ I,
                QuasiIso t.hom ∧ QuasiIso ((FiniteFixed.reduction p.val).map (resolved t)))
    (right : let W := AdicCompletion (Ideal.span {(p.val : B)}) B
             Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
              ∃ (A : RelativeCech p B)
                (J : InjectiveResolution ((presheafToSheaf (testTopology p B) _).obj
                  (FixedRecovery.coefficients p B e))),
                ∀ a, FixedRecovery.recovers he A J a) :
    let W := AdicCompletion (Ideal.span {(p.val : B)}) B
    let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
    Nonempty Y → ∃ (A : RelativeCech p B) (E : RelativeLaurent A e), E.HasCommonTarget := by
  apply GenericZero.presentation P he hb hp
  · intro W Y hY
    obtain ⟨I, hi, t, ht, h⟩ := left hY
    exact recover t ht h
  · intro W hY
    obtain ⟨A, J, h⟩ := right hY
    exact ⟨A, FixedRecovery.common he A J h⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
