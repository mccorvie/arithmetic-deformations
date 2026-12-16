module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValue
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidConerve
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidCover
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidClopens
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCechBaseRings

/-! Complete II.3.8.4.1. Rigidity on the special fibre from ordinary arc
descent, using integral covers and lifting of idempotents. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidDescent
universe u


open CategoryTheory ArcOrdinary ArcSupport RigidClopens

private theorem cover (p m : ℕ) [NeZero m] (R : CommRingCat.{u}) (hR : Good p R) :
    ∃ (S : CommRingCat.{u}) (a : R ⟶ S), a.hom.IsArcCover ∧ a.hom.IsIntegral ∧
      QuasiIso ((etale m).map ((reduction p).app S)) := by
  obtain ⟨S, i, a, hi, ha, hs⟩ := RigidCover.exists_cover R
  let f : R ⟶ CommRingCat.of S := CommRingCat.ofHom a
  have h := good_of_integral p f hi hR
  refine ⟨_, f, ha, hi, ?_⟩
  exact RigidValue.compare _ m hs (isAbsolutelyIntegrallyClosed_quotient S
    (Ideal.span {(p : S)}) hs) (iso_functions p _ h _)

/-- The special-fibre comparison on every ring satisfying the integral
idempotent criterion, assuming only ordinary descent for the given coefficients. -/
public theorem special (p m : ℕ) [NeZero m] (h : Ordinary (etale.{u} m))
    (R : CommRingCat.{u}) (hr : Good p R) :
    QuasiIso ((etale m).map ((reduction p).app R)) := by
  let F := etale.{u} m
  let f : F ⟶ Sharp.modFunctor p ⋙ F := Functor.whiskerRight (reduction p) F
  exact RigidConerve.compare (Good p) F _ f h (ArcCechBase.ordinary_mod p h)
    (fun T ht ↦ RigidValue.zero _ m (iso_functions p T ht _)) (cover p m)
    (fun _ _ a ht hi ↦ good_of_integral p a hi ht) R hr

/-- Ordinary descent for torsion étale cochains implies the requisite rigidity
for the p-adic completion of every ring. -/
public theorem rigidity (p m : ℕ) [NeZero m] (h : Ordinary (etale.{u} m)) :
    Rigidity.{u} p m :=
  fun R ↦ special p m h _ (good_completion p R)

/-- The punctured comparison follows from ordinary descent for uncompleted
torsion étale cochains, with no independent rigidity hypothesis. -/
public theorem generic (p m : ℕ) [NeZero m] (h : Ordinary (etale.{u} m)) :
    ArcComparison.GenericDescent.{u} p m :=
  from_ordinary p m h (rigidity p m h)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidDescent
