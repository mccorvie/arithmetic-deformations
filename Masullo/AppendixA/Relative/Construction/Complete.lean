module

public import Masullo.AppendixA.Relative.Construction.CompatiblePrecision
public import Masullo.AppendixA.Relative.Construction.DeRhamAlgebra
public import Masullo.AppendixA.Relative.Construction.Precision
import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison

/-! Complete A.7.3.6–A.7.3.8, pp. 578–579. The same chain algebra and
nonnegative complex used in the relative connection comparison satisfy
all the integral construction and projectivity clauses. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open Masullo.ADII.Scholze RelativeTotal
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

/-- Paper: Complete Theorem A.7.3.6, p. 578. The Part I construction
admits the stronger integral comparisons with every common target. -/
theorem compatiblePrec : CompatiblePrec (chainModel F) := by
  obtain ⟨_,_,_,_,_,κ,hκ⟩ := (chainModel_and_properProjective F).1
  exact IntegralOrbit.compatible_of_realization F (chainModel F) κ hκ

/-- Paper: Complete Theorem A.7.3.6, p. 578. The strict relative algebra,
with compatible integral precisions and multiplicative reduction. -/
theorem isRelConstruction : IsRelConstruction F (chainModel F) :=
  ⟨(chainModel_and_properProjective F).1.1, compatiblePrec F, deRhamAlgebra F⟩

/-- Paper: Complete Theorem A.7.3.6, Lemma A.7.3.7 and Proposition
A.7.3.8, pp. 578–579. Integral construction, layers and finite
projectivity hold for the chosen Part I model. -/
theorem relative_projectivity :
    IsRelConstruction F (chainModel F) ∧
    IsRelativeComplexModel F (chainModel F) (relativeComplex F) ∧
    ComputesPrec (relativeComplex F) ∧ LayerSequences (relativeComplex F) ∧
    ProperProjective (relativeComplex F) :=
  ⟨isRelConstruction F, (chainModel_and_properProjective F).1, computesPrec F,
    layerSequences F, (chainModel_and_properProjective F).2⟩

end Masullo.ADI.Scholze.Construction
