module

public import Masullo.ArithmeticDeformations.II.Sec7g_Core
import Masullo.ArithmeticDeformations.II.Sec7h_FormsAcyclic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import Masullo.ArithmeticDeformations.II.Sec7g_Imports
import Masullo.ArithmeticDeformations.II.Sec7g_Reduction

/-! ADII v1, §7.3. Étale affine hypercovers, products, and their diagonal cochains. -/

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

/-- Paper: Theorem 7.3.1, p. 16. A map of affine hypercovers over the identity
induces a quasi-isomorphism on the normalized diagonal algebras. -/
theorem refinement {U V : AffineHypercover X} (f : U.U ⟶ V.U)
    («over» : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    QuasiIso (normalizeMap (diagonalMap f)) :=
  refinement_of_diagram_comparison reduction_as_diagrams f «over»

/-- Paper: Theorem 7.3.1, p. 16. On an affine base the augmentation into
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
