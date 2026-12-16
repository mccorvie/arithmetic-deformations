module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltApproximation

/-! Complete II.3.8.4.1. Effective Laurent descent and the
ordinary sheaf condition on the site of perfect marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u


open TiltPair

/-- Matching Laurent sections on any punctured cover of perfect
complete characteristic-p rings descend to the base. -/
public theorem laurent (p : ℕ) [Fact p.Prime] : LaurentDescent.{u} p := by
  apply (criterion p).mpr
  intro R S _ _ _ _ _ _ d f _ _ hf z hz
  exact approximate p (CharP.cast_eq_zero R p) hf (hz 3)

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic LiftConstants
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}

/-- Ordinary sections of the reduced Laurent diagram form a sheaf on
the marked test site. Higher cohomology is a separate assertion. -/
public theorem ordinary (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    Presheaf.IsSheaf (testTopology p B) (laurentDiagram p B e ⋙ residueGroups p) :=
  of_descent P he hp (laurent p.val)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
