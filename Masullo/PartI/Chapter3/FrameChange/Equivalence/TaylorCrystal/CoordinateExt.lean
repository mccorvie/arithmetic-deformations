module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Coordinates
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Complete I.3.5.6.1. Linear functionals separate sections after
a scalar change of a finite projective module. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.PairInvariant
open CategoryTheory ModuleCat MixedTest MixedTriple
variable {A B : Type} [CommRing A] [CommRing B]
  (a : A →+* B) (M : ModuleCat.{0} A)

private theorem expand {n : ℕ} (v : Fin n → M) (w : Fin n → M →ₗ[A] A)
    (h : ∀ x, ∑ i, w i x • v i = x) (x : (extendScalars a).obj M) :
    ∑ i, (show B from coordinate a M (w i) x) • gen a M (v i) = x := by
  refine gen_induct a M (fun x =>
    ∑ i, (show B from coordinate a M (w i) x) • gen a M (v i) = x) ?_ ?_ x
  · intro x y hx hy
    simp only [map_add,add_smul,Finset.sum_add_distrib,hx,hy]
  · intro b y
    let u : M →+ (extendScalars a).obj M :=
      ((extendRestrictScalarsAdj a).unit.app M).hom.toAddMonoidHom
    have he : ∑ i, a (w i y) • gen a M (v i) = gen a M y := by
      simp only [← gen_scalar]
      exact (map_sum u _ _).symm.trans (congrArg u (h y))
    refine Eq.trans ?_ (congrArg (fun z => b • z) he)
    simp only [map_smul,Finset.smul_sum,smul_assoc]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : B => b • z • gen a M (v i))
      (coordinate_gen a M (w i) y)

theorem coordinate_ext [Module.Finite A M] [Module.Projective A M]
    {x y : (extendScalars a).obj M} (h : ∀ l, coordinate a M l x = coordinate a M l y) :
    x = y := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  have hr : LinearMap.range (Fintype.linearCombination A v) = ⊤ := by
    rw [Fintype.range_linearCombination,hv]
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  let w := fun i => (LinearMap.proj i).comp s
  have he := expand a M v w (fun z => DFunLike.congr_fun hs z)
  exact (he x).symm.trans ((Finset.sum_congr rfl fun i _ =>
    congrArg (fun b : B => b • gen a M (v i)) (h (w i))).trans (he y))

end Masullo.ADII.Scholze.TaylorCrystal.PairInvariant
