module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Opens
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Concentration
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Tilt

/-! Complete II.3.8.4.1. The affine comparison on absolutely integrally
closed perfectoid bases. Both opens are allowed to be disconnected or empty. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Absolute
open TauCeti PrimeComparison Acyclic

universe u
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T}
    {D : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent D e)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For the base algebra of
a bounded perfect prism with absolutely integrally closed quotient, all
relative Laurent presentations admit a common integral target. -/
public theorem common (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    (hB : IsAbsolutelyIntegrallyClosed (T ⧸ P.ideal)) : L.HasCommonTarget := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  let E := Localization (BaseOpen.orbit p e)
  have hR := isAbsolutelyIntegrallyClosed_quotient _ (Ideal.span {(p.val : T ⧸ P.ideal)}) hB
  refine Primary.common_of_vanishing P E L he hb perf ?_ ?_
  · exact fun n hn => value_away hB _ p.val _ (by omega)
  · exact fun n hn => value_tilt P E he perf hR.exists_root _ (by omega)

/-- A presentation of the quotient as any product of integrally closed
domains with algebraically closed fraction fields suffices. In particular
this permits products of valuation rings and inversion of p after forming
the product. -/
public theorem common_of_product (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, IsDomain (A i)] [∀ i, IsIntegrallyClosed (A i)]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Algebra (A i) (K i)]
    [∀ i, IsFractionRing (A i) (K i)] [∀ i, IsAlgClosed (K i)]
    (w : (∀ i, A i) ≃+* (T ⧸ P.ideal)) : L.HasCommonTarget :=
  common P L he hb perf
    (isAbsolutelyIntegrallyClosed_of_surjective w.toRingHom w.surjective
      (product_aic_of_fraction A K))

end Masullo.ADIV.Interpolation.NearbyCycles.Absolute
