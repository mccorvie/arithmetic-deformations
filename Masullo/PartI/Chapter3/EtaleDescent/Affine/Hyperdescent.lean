module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Core
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsAcyclic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import Masullo.PartI.Chapter3.EtaleDescent.Affine.Imports
import Masullo.ArithmeticDeformations.II.Sec7g_Reduction

/-! §I.3.2.1. Étale affine hypercovers, products, and their diagonal cochains.

These results concern étale descent for the Taylor-completed model
over Ŝ. Identifying this model with both sites and the derived Habiro
tower of Theorem I.3.2.1.4 requires additional comparisons. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ

variable {X : Scheme.{0}}

/-- Paper: Theorem I.3.2.1.4, p. 84. A map of affine hypercovers over the identity
induces a quasi-isomorphism on the normalized diagonal algebras. -/
theorem refinement {U V : AffineHypercover X} (f : U.U ⟶ V.U)
    («over» : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    QuasiIso (normalizeMap (diagonalMap f)) :=
  refinement_of_diagram_comparison reduction_as_diagrams f «over»

/-- Paper: Theorem I.3.2.1.4, p. 84. On an affine base the augmentation into
each component induces a map from the common cosimplicial algebra to the
diagonal. Its normalized map is a quasi-isomorphism. -/
theorem affine_hyperdescent (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    ∃ η : common A ⟶ diagonal U.U, QuasiIso (normalizeMap η) ∧
      ∀ (a : SimplexCategory) (i : (U.U.obj (op a)).I),
        let B := ((U.U.obj (op a)).obj i).unop
        let inc := Sigma.ι (fun k => (smoothRings.ι.op ⋙ Scheme.Spec).obj ((U.U.obj (op a)).obj k)) i
        let π := Pi.π (fun k => common (((U.U.obj (op a)).obj k).unop)) i
        ∃ f : A ⟶ B, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
          η.app a ≫ π.app a = (commonMap f).app a := by
  apply (affine_hyperdescent_iff A U).mpr
  apply (diagonalAugmentation_quasiIso_iff_singleton A U).mpr
  exact refinement (toSingleton A U) (toSingleton_over A U)

end Masullo.ADII.Descent
