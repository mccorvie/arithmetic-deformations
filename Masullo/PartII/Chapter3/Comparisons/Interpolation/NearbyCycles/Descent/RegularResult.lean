module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularHomology
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage

/-! Complete II.3.8.4.1. Reduction of the integral map into the
Frobenius fibre on perfect marked tests at all finite levels. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits Preadditive LiftConstants HomologicalComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C] {m : ℕ}
open PrimeComparison.FiniteFixed

/-- Regular reduction to a short exact sequence suffices for
the integral fibre map to be an equivalence modulo m. -/
public theorem quasi_of_exact_reduction {s d : ShortComplex C} {u : s ⟶ d}
    (h : ExactReduction m u) :
    QuasiIso ((reduction m).map (into (s.map (singleFunctor C 0)))) := by
  let F := singleFunctor C (0 : ℤ)
  have hf := h.map F
  exact (into_iff (F.mapShortComplex.map u) hf.first hf.middle hf.last).mpr
    (quasi_single d h.exact)

open TauCeti Reflection
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

variable (p R) in
/-- Lifted integral constants, completed Laurent coefficients and
one minus Frobenius on the site, placed in degree zero. -/
@[expose] public def integral (e : T) :
    ShortComplex (CochainComplex (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) ℤ) :=
  ((integralSequence p R e).map (presheafToSheaf (testTopology p R) _)).map
    (singleFunctor _ 0)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

/-- The canonical integral comparison over perfect marked tests
becomes a quasi-isomorphism after reduction at every power of p. -/
public theorem finite (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    QuasiIso ((reduction (p.val ^ r)).map (into (integral p B e))) :=
  quasiIso_reduction_pow _ p.val (quasi_of_exact_reduction
    (exact_reduction (B := B) P he hp)) r


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
