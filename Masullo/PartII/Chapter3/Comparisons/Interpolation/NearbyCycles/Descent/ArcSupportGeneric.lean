module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportDescent

/-! Complete II.3.8.4.1. Cohomological inputs to the punctured comparison
on the ordinary arc site. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory Limits HomologicalComplex ArcOrdinary ArcHigher Generic
attribute [local instance] AffineCris.cochainSigns

variable {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

open AlgebraicGeometry Opposite LiftConstants ArcComparison

/-- The m-torsion in the sections of the fixed big étale resolution
on uncompleted affines. -/
@[expose] public def etale (m : ℕ) :
    CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  opOp _ ⋙ Scheme.Spec.op ⋙ Big.evaluate integers.cocomplex ⋙ TorsionTotal.part m _

/-- Generic Čech descent follows from ordinary arc descent of uncompleted
étale cochains, surjective restriction, rigidity on complete rings,
and invariance of cohomology with support under completion. -/
public theorem generic (p m : ℕ) (h : Ordinary (etale.{u} m))
    (he : ∀ R, Epi ((restriction p (etale.{u} m)).app R))
    (hr : ∀ R, QuasiIso ((etale.{u} m).map ((reduction p).app ((completion p).obj R))))
    (hs : ∀ R, QuasiIso ((supported p (etale.{u} m)).map ((unit p).app R))) :
    GenericDescent.{u} p m := by
  obtain ⟨i⟩ := natural.{u} p
  apply (descent_iff p m).mpr
  exact (transfer (Functor.whiskerRight i.hom (etale m)) (fun R ↦ by
    change QuasiIso ((etale m).map (i.hom.app R))
    infer_instance)).mpr (punctured p (etale m) h he hr hs)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
