module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CompletedScalar
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CoordinateLift

/-! Complete I.3.5.7. Descending the comparison to the module on
the completed right chart before applying the arithmetic diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (E : MixedTriple F G H p)

/-- Paper: Complete (I.3.5.7.2), p. 112. The composite on the integral
triple comes from the p-completed target via the direct comparison. -/
theorem right_descent (P : CanonicalFrameChange F G) (Q : CanonicalFrameChange G H)
    (T : CanonicalFrameChange F H) : E.RightDescent P Q T := by
  intro X v
  let Z := T.equiv.functor.obj X
  let W := Q.equiv.functor.obj (P.equiv.functor.obj X)
  let z := (E.comparison P Q T).hom.app X (gen E.right W.M v)
  have := Z.finite
  have := Z.projective
  obtain ⟨w,hw⟩ := vector_lift Z.M _ _ E.completedRight E.completedRight_spec z
    (fun l => completed_scalar E _ (E.coefficient_fixed P Q T X v l))
  refine ⟨w,?_⟩
  rw [hw]
  unfold z
  rw [E.comparison_apply]
  exact (congrArg (fun k => k ((P.tested E.ab).hom.app X
    ((Q.tested E.bc).hom.app (P.equiv.functor.obj X) (gen E.right W.M v))))
    ((T.tested E.ac).app X).inv_hom_id).symm

end Masullo.ADII.Scholze.TaylorCrystal
