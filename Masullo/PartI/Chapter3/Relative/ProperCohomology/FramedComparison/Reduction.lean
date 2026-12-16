module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Criterion
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Dense
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Frame

/-! Complete I.3.5.5.1. Pass from the finite fibre computation to
a quasi-isomorphism on the exact expanded nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R]
variable (E : (smoothAlgebras R).FullSubcategory)

variable {e : ℕ} (L : RelFrame d e R E.obj)
local notation "F" => RelFrame.base L
local notation "G" => RelFrame.total L
local notation "B" => baseObject E.obj
local notation "A" => Ah(R)

attribute [local instance] HasDerivedCategory.standard
open HomologicalComplex
local notation "H" => algebraMap S Habiro h
local notation "emb" => ComplexShape.embeddingUpNat

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Pass to the completed
coefficient rings without changing the fibre test. -/
private theorem simplexTest_of_nerveTest (a : SimplexCategory) (ht : nerveTest E L a) :
    simplexTest E L a := by
  let D := fun j : Fin e => nervePartial G (B) a (Fin.natAdd d j)
  have hq := fibreExact_expand ((insertNerve E L).app a) D
    (RelativeTotal.nerve_regular F E a) (RelativeTotal.nerve_regular G (B) a) ht
  have hs : (fun x : ((relativeNerve F).obj E).obj a => algebraMap S (A) h • x) =
      (fun x : ((expandedNerve F).obj E).obj a => H • x) :=
    funext (relativeNerve_h_smul F E a)
  have ht' : (fun x : ((relativeNerve G).obj (B)).obj a => algebraMap S Ah(E.obj) h • x) =
      (fun x : ((expandedNerve G).obj (B)).obj a => H • x) :=
    funext (relativeNerve_h_smul G (B) a)
  unfold simplexTest
  erw [hs, ht']
  exact hq

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The augmented column
on each expanded simplex is exact modulo the parameter. -/
theorem simplex_exact (a : SimplexCategory) : simplexTest E L a :=
  simplexTest_of_nerveTest E L a (nerveTest_of_stages E L a (cofinal_exact E L a))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The map from the
expanded relative nerve into the total complex is a quasi-isomorphism. -/
theorem fromNerve_quasiIso : QuasiIso (fromNerve E L) :=
  fromNerve_quasiIso_of_columns E L fun n => vertical_quasiIso E L n (simplex_exact E L _)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Invert the two
quasi-isomorphisms after extension to cohomological degrees in ℤ. -/
def framedIso : DerivedCategory.Q.obj (((relativeComplex F).obj E).extend emb) ≅
    DerivedCategory.Q.obj (L.relComplex.extend emb) :=
  have := comparison_isIso E L (fun _ => simplex_exact E L _)
  asIso (comparison E L)

end Masullo.ADII.Scholze.RelativeTotal.Framed
