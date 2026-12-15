module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightDiagrams
import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonDiscrete
import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonHomotopy
import Masullo.PartI.Chapter1.TaylorModel.Weights.TotalSwap
import Masullo.PartI.Chapter1.TaylorModel.Totalization.OrdinalContractions
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness

/-! Theorem I.1.6.4.3, p. 46. The additive tests for weighted totalization. -/

noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory IAlgebra Masullo.ADII.Affine Masullo.ADII.Descent

local notation "Δ" => SimplexCategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "T" => total (simplexChains Sh)

private def toModules :=
  forget₂ (CommAlgCat.{0} Sh) (AlgCat.{0} Sh) ⋙ forget₂ (AlgCat.{0} Sh) (ModuleCat.{0} Sh)

private def toSimplex :
    normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶
      (Functor.whiskeringRight Δ _ _).obj discreteModules ⋙ T :=
  Functor.whiskerRight normalizationInclusion _ ≫
    Functor.whiskerLeft ((Functor.whiskeringRight Δ _ _).obj toModules) (singletonDiscreteIso Sh).hom

private theorem quasiIso_toSimplex (X : Δ ⥤ CommAlgCat.{0} Sh) : QuasiIso (toSimplex.app X) := by
  have h₁ := (HomologicalComplex.quasiIso_extendMap_iff (normalizationInclusion.app X)
    ComplexShape.embeddingUpNat).mpr (quasiIso_normalizationInclusion X)
  exact quasiIso_comp _ ((singletonDiscreteIso Sh).hom.app (X ⋙ toModules))
    (hφ := h₁) (hφ' := quasiIso_of_isIso _)

/-- Paper: Theorem I.1.6.4.3, p. 46. The two ordinal sum restrictions,
the interchange test on unbounded complexes and the natural comparison with
normalization follow from the additive simplex resolution. It remains to
give the augmented weights, their algebra operations and the comparison
on constant algebras. -/
public theorem WeightDiagram.totalization_of_operations
    (D : WeightDiagram (CommRingCat.of Sh))
    (operations : D.toSimplexWeights.Operations)
    (η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ D.toSimplexWeights.integral operations)
    (hη : ∀ A, weakEquivalences (η.app A))
    (M : DiscreteModel) : Nonempty (Totalization M) := by
  refine D.totalization operations η hη ?_ ?_ (fun f => quasiIso_total_of_flip _ f)
    toSimplex quasiIso_toSimplex M
  · intro X m
    refine quasiIso_total_map_of_alternatingHomotopy _ (frontRowRetraction X m) ?_
      (frontRowHomotopy X m)
    rw [frontRow_retraction_alternating]
  · intro X m
    refine quasiIso_total_map_of_alternatingHomotopy _ (backColumnRetraction X m) ?_
      (backColumnHomotopy X m)
    rw [backColumn_retraction_alternating]

end Masullo.ADII.Higher.Weighted
