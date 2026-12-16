module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowDerived
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowAction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowTerms
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Smooth
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Localization

/-! Complete II.3.8.4.1. Specialization to perfect marked tests
is an isomorphism on the fixed object at every finite p-power level. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti CategoryTheory PrimeComparison AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {e : T} (P : Prism p.val T)
    {R : CommAlgCat.{u} (T ⧸ P.ideal)} [Algebra.Smooth (T ⧸ P.ideal) R]
    {D : RelativeCech p R}

/-- For the smooth affines in the two targets, the map to the perfected
presentation is invertible after derived reduction modulo p. -/
public theorem invert_toPerfect (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e) :
    IsIso ((FiniteFixed.derivedReduction p.val).map (toPerfect he L)) := by
  have h (a) := regular_laurent L a
    (CrystallinePullback.relative_prime_regular p (P := P) ⟨e, he⟩ hb hp D a)
  exact invert_induced p L.frob (action he D) (comparison he L) (comparison_comm he L)
    (relative_reduced_frob L) (action_power he D) h (regular_rings he D) (quasiIso_comparison he L)

/-- One integral map works simultaneously at all powers of p. -/
public theorem invert_toPerfect_pow (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e) (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map (toPerfect he L)) :=
  FiniteFixed.isIso_derivedReduction_pow _ _ (invert_toPerfect P he hb hp L) r

/-- The perfect-test comparison with generic étale sections now suffices
for every original Laurent presentation of this Čech diagram. -/
public theorem common_of_sections (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e)
    (h : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
         let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
         Nonempty (CommonTarget p.val (EtaleCoefficients.integralSections Y) (fixed he D))) :
    L.HasCommonTarget :=
  common_of_perfect he L (invert_toPerfect P he hb hp L) h

/-- The hypothesis still needed by both smooth-affine reductions.
It involves just one choice of generators and no Laurent presentation. -/
public theorem common_presentation (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (h : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
         let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
         Nonempty Y → ∃ A : RelativeCech p R, Nonempty
           (CommonTarget p.val (EtaleCoefficients.integralSections Y) (fixed he A))) :
    let W := AdicCompletion (Ideal.span {(p.val : R)}) R
    Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
      ∃ (A : RelativeCech p R) (E : RelativeLaurent A e), E.HasCommonTarget := by
  intro W hY
  obtain ⟨A, hw⟩ := h hY
  exact ⟨A, RelativeLaurent.ofCech A e, common_of_sections P he hb hp _ hw⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
