module

public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Roots

/-! Complete II.3.8.4.1. Absolute integral closedness of the product and of
the localization in which the parameter becomes a unit. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Acyclic

/-- The product can be infinite. The argument includes trivial factors. -/
theorem product_aic {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (h : ∀ i, IsAbsolutelyIntegrallyClosed (A i)) : IsAbsolutelyIntegrallyClosed (∀ i, A i) :=
  isAbsolutelyIntegrallyClosed_of_exists_root (root_product A (fun i => (h i).exists_root))

/-- A criterion for a product of normal domains with algebraically closed fraction fields,
in particular for products of valuation rings in algebraically closed fields. -/
theorem product_aic_of_fraction {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, IsDomain (A i)] [∀ i, IsIntegrallyClosed (A i)]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Algebra (A i) (K i)]
    [∀ i, IsFractionRing (A i) (K i)] [∀ i, IsAlgClosed (K i)] :
    IsAbsolutelyIntegrallyClosed (∀ i, A i) :=
  product_aic A fun i =>
    (isAbsolutelyIntegrallyClosed_iff_isAlgClosed_fractionRing (A i) (K i)).mpr inferInstance

/-- The localization need not be injective. -/
theorem away_aic {A : Type*} [CommRing A] (h : IsAbsolutelyIntegrallyClosed A) (t : A) :
    IsAbsolutelyIntegrallyClosed (Localization.Away t) :=
  isAbsolutelyIntegrallyClosed_localization A (Submonoid.powers t) (Localization.Away t) h

end Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
