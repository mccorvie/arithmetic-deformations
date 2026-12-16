module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportEtale

/-! Complete II.3.8.4.1. A sufficient pair of uncompleted étale results for
both affine comparisons. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory ArcOrdinary ArcComparison LiftConstants

/-- Rigidity only for the quotient of a p-adic completion by p, with
constant m-torsion coefficients in the fixed étale cochain model. -/
@[expose] public def Rigidity (p m : ℕ) : Prop :=
  ∀ R : CommRingCat.{u},
    QuasiIso ((etale m).map ((reduction p).app ((completion p).obj R)))

/-- The comparison of complexes with support under completion requires
only ordinary arc descent of uncompleted étale cochains. -/
public theorem etale_support (p m : ℕ) (h : Ordinary (etale.{u} m))
    (R : CommRingCat.{u}) :
    QuasiIso ((supported p (etale m)).map ((unit p).app R)) :=
  formal p _ h (etale_epi p m) (etale_pairs m) R

/-- The punctured comparison reduces to ordinary arc descent for
uncompleted torsion étale cochains and rigidity along the special fibre.
No torsion bound on rings or completeness of the Čech terms is assumed. -/
public theorem from_ordinary (p m : ℕ) (h : Ordinary (etale.{u} m)) (hr : Rigidity.{u} p m) :
    GenericDescent.{u} p m :=
  generic_of_pairs p m h (etale_epi p m) (etale_pairs m) hr

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
