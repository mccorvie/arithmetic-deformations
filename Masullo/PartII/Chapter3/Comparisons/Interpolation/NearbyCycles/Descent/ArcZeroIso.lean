module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcFiniteIso
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBoolean
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatchEffective

/-! Complete II.3.8.4.1. Effective degree-zero recovery for the generic étale
comparison. The resulting isomorphisms concern the actual canonical maps. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
universe u


open CategoryTheory HomologicalComplex Opposite

/-- Locally constant functions on the punctured completion with any
additive coefficients satisfy descent on the affine arc site at p. -/
public theorem locally_constant (p : ℕ) (L : Type (u+1)) [AddCommGroup L] :
    Presheaf.IsSheaf (topology.{u} p) (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L) :=
  ArcClopen.sheaf p L (fun f hf z hz h ↦ effective p f hf z hz h)

variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- The integral comparison is an isomorphism on zeroth cohomology
at every affine. -/
public theorem integral_zero (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t)
    (R : CommRingCat.{u}) :
    IsIso (homologyMap ((ArcResolution.recovery t).app R) 0) :=
  ArcFinite.integral_iso (locally_constant p) t ht R

/-- The comparison after derived reduction by any positive integer
is an isomorphism on zeroth cohomology at every affine. -/
public theorem finite_zero (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t)
    (m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    IsIso (homologyMap ((ArcResolution.modCoefficients m).map
      ((ArcResolution.recovery t).app R)) 0) :=
  ArcFinite.recovery_zero_iso (locally_constant p) t ht m R


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
