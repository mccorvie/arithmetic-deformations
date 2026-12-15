module

public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentReducedForms
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentPurity
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBound

/-! # Completed base change to a perfect prism

On the closed fibre the Čech–Alexander cochains map by a quasi-isomorphism
to a bounded complex of flat forms. Purity of the acyclic cone over the
Noetherian closed fibre gives a uniform bound after every prime quotient.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti LaurentChart
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {p : Nat.Primes} {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
variable (T : PerfectTarget p N B')
variable {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R] {V : Chart G R}
variable (D : MarkedDiagram N V p)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Prismatic base change on an affine
supplies the bounded-prism pushouts and the localized Frobenius diagram. -/
theorem laurentChart_exists (hD : D.IsCechAlexander) :
    let m := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor m (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) := by
  apply laurentChart_exists_of_boundedFlatComparison T D hD
  · intro hnoeth K a ha hflat hK P
    exact acyclic_tensor_of_isStrictlyGE K hflat hK a ha _
  · obtain ⟨K, f, hf, hge, hle, hflat⟩ := cechAlexander_reduced_boundedFlat D hD
    exact ⟨K, 0, _, hge, hle, hflat, .inl ⟨f, hf⟩⟩

end Masullo.ADIV.PrimeComparison
