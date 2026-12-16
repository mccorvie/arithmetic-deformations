module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportPairs
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCollapse
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComplement

/-! Complete II.3.8.4.1. Formal glueing for a complex whose underlying affine
functor satisfies ordinary arc descent. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory LiftConstants ArcOrdinary ArcComparison

/-- A complex supported on the special fibre is insensitive to completion.
Restriction is assumed degreewise surjective to compute support by a kernel. -/
public theorem formal (p : ℕ)
    (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (h : Ordinary F) (he : ∀ R, Epi ((restriction p F).app R)) (hf : Pairs F)
    (R : CommRingCat.{u}) :
    QuasiIso ((supported p F).map ((unit p).app R)) := by
  have hd := ArcComplement.descends p (supported p F) (ordinary_supported p F h he)
    (drop_unit p F hf he)
  exact ArcCollapse.quasiIso p _ hd (Arrow.mk ((unit p).app R)) (completion_tests p)

/-- The supported term drops out of the punctured comparison test. -/
public theorem generic_of_pairs (p m : ℕ) (h : Ordinary (etale.{u} m))
    (he : ∀ R, Epi ((restriction p (etale.{u} m)).app R)) (hf : Pairs (etale.{u} m))
    (hr : ∀ R, QuasiIso ((etale.{u} m).map ((reduction p).app ((completion p).obj R)))) :
    GenericDescent.{u} p m :=
  generic p m h he hr (formal p _ h he hf)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
