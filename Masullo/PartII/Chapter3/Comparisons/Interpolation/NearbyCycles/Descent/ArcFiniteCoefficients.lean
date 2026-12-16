module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLiterature
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonArc

/-! Complete II.3.8.4.1. Apply ordinary arc descent before any completion.
The shift between derived reduction and the kernel of multiplication
is handled on both sides of the actual Čech map. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary

open CategoryTheory AlgebraicGeometry Opposite Generic TorsionTotal ArcHigher RigidValue
attribute [local instance] AffineCris.cochainSigns
universe u

/-- Ordinary arc descent for torsion in the fixed big-site complex.
The external input concerns the cone of multiplication on the integral
Čech map. Divisibility and finite diagonals identify its test with this one. -/
public theorem finite_etale (m : ℕ) [NeZero m] : Ordinary (ArcSupport.etale.{u} m) := by
  intro a ha
  apply (ArcComparison.part_edge m (a.cechConerve ⋙ integral) (aug integral a)
    (aug (integral ⋙ part m _) a) rfl).mpr
  apply (TorsionTotal.reduction_iff m _ (divisible m a.left)
    (total_divisible m (a.cechConerve ⋙ integral) (fun i ↦ divisible m (a.cechConerve.obj i)))).mp
  let P := sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  let E := opOp CommRingCat.{u} ⋙ Scheme.Spec.op ⋙
    ((P.mapHomologicalComplex (.up ℕ)).obj integers.cocomplex).asFunctor
  have he : integral.{u} = E := by
    unfold integral
    rw [Big.evaluate_asFunctor]
  rw [he]
  exact EtaleDescent.bhattMathew_arc m a ha integers
    (totalAugmentation (aug E a)) (totalAugmentation_f (aug E a))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
