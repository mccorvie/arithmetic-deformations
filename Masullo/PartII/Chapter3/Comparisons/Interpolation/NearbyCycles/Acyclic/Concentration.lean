module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Absolutely
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Sections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AbsolutelyIntegrallyClosed.Vanishing

/-! Complete II.3.8.4.1. Concentration of finite étale coefficients on
absolutely integrally closed generic rings. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
open CategoryTheory Limits AlgebraicGeometry PrimeComparison.EtaleCoefficients
open Stacks.EtaleCohomology.AbsolutelyIntegrallyClosed
attribute [local instance] HasDerivedCategory.standard enoughInjectives
universe u

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. At an absolutely integrally
closed affine, higher cohomology vanishes for the precise finite coefficient
object used in the comparison. Negative degrees vanish as well. -/
theorem value_spec {A : Type u} [CommRing A] (hA : IsAbsolutelyIntegrallyClosed A)
    (m : ℕ) [NeZero m] (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} i).obj
      (value (Spec (CommRingCat.of A)) m)) := by
  let X := Spec (CommRingCat.of A)
  have : HasExt.{u+1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1}) :=
    hasExt_of_enoughInjectives _
  refine value_of_subsingleton X m (fun q hq => ?_) i hi
  have : Finite (AddCommGrpCat.of (ULift.{u+1} (ZMod m))) :=
    inferInstanceAs (Finite (ULift.{u+1} (ZMod m)))
  exact subsingleton_H_constantSheaf_smallEtale hA
    (AddCommGrpCat.of (ULift.{u+1} (ZMod m))) q hq

/-- Concentration after inverting an arbitrary parameter. -/
theorem value_away {A : Type u} [CommRing A] (hA : IsAbsolutelyIntegrallyClosed A) (t : A)
    (m : ℕ) [NeZero m] (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} i).obj
      (value (Spec (CommRingCat.of (Localization.Away t))) m)) :=
  value_spec (away_aic hA t) m i hi

/-- The parameter is inverted after taking the product. -/
theorem value_product_away {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]
    (hA : ∀ j, IsAbsolutelyIntegrallyClosed (A j)) (t : ∀ j, A j)
    (m : ℕ) [NeZero m] (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} i).obj
      (value (Spec (CommRingCat.of (Localization.Away t))) m)) :=
  value_away (product_aic A hA) t m i hi

end Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
