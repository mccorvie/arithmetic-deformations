module

public import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.Base
import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.SixthTensor
import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.SixthNerve
import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.SixthFractions

/-!
## The original torus at a primitive sixth root

The polynomial calculation applies in each degree of the original nerve.
Its contraction computes the fibre for every choice of derived completion.
-/

noncomputable section

namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem polynomial_coefficients {e : ℕ} {R : Type} [CommRing R] [Algebra (Polynomial ℤ) R]
    (U : ToricPresentation e R) : Function.Bijective (SixthNerve.coefficient U) := by
  refine SixthNerve.coefficient_bijective_of_tmul U (ambientSpecialization U 6)
    (ambientSpecialization_six_bijective U) ?_
  exact fun c f => ambientSpecialization_tmul U 6 c f

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The original Habiro complex of the torus
has sixth cyclotomic fibre concentrated in degree zero, with value the cyclotomic field.
The isomorphism here is taken after restriction to Habiro modules. -/
public theorem original_torus_fibre {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    Nonempty (zetaSixFibre C ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      zetaSixModule) :=
  torus_fibre_of_ordinary (SixthNerve.torus_iso polynomial_coefficients) hC

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The first cohomology of the original
derived torus fibre vanishes. -/
public theorem original_torus_fibre_H1 {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 1).obj (zetaSixFibre C)) :=
  torus_fibre_H1_of_ordinary (SixthNerve.torus_iso polynomial_coefficients) hC

/-- Paper: ADII Theorem 10.2.1, p. 33. The original fibre cannot be the ordinary
de Rham complex of the torus, whose first cohomology contains the logarithmic class. -/
public theorem original_torus_comparison_fails {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    IsEmpty (zetaSixFibre C ≅
      DerivedCategory.Q.obj (torusDeRham.extend ComplexShape.embeddingUpNat)) :=
  torus_comparison_fails_of_ordinary (SixthNerve.torus_iso polynomial_coefficients) hC

end Masullo.ADII.Hab
