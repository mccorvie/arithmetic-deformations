module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportSequence
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCechBaseRings
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcTotalExact

/-! Complete II.3.8.4.1. Descent for supported cochains and reduction of the
punctured problem to rigidity and invariance with supports. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory Limits HomologicalComplex ArcOrdinary ArcHigher Generic
attribute [local instance] AffineCris.cochainSigns

variable {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

open LiftConstants
variable (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

private theorem away_loc (R : CommRingCat.{u}) :
    @IsLocalization.Away R _ (p : R) ((away p).obj R) _ ((toAway p).app R).hom.toAlgebra := by
  change @IsLocalization.Away R _ (p : R) (Localization.Away (p : R)) _
    (algebraMap R (Localization.Away (p : R))).toAlgebra
  rw [toAlgebra_algebraMap]
  infer_instance

/-- Ordinary descent passes to the functor of sections on the open. -/
public theorem ordinary_away (h : Ordinary F) : Ordinary (away p ⋙ F) := by
  refine ArcCechBase.ordinary (away p) (toAway p) (fun {R S} a ↦ ?_) h
  exact ArcCechBase.away p _ _ _ _ ((toAway p).naturality a).symm
    (away_loc p R) (away_loc p S)

/-- Descent for the whole affine and the open implies descent with support. -/
public theorem ordinary_supported (h : Ordinary F)
    (he : ∀ R, Epi ((restriction p F).app R)) : Ordinary (supported p F) := by
  intro a ha
  exact ArcTotalExact.descends_left _ _ _ (fun R ↦
    (supported_exact p F he).map_of_exact ((evaluation _ _).obj R)) a (h a ha)
      (ordinary_away p F h a ha)

/-- The quotient morphism to the special fibre. -/
@[expose] public def reduction : 𝟭 CommRingCat.{u} ⟶ Sharp.modFunctor p where
  app R := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : R)}))
  naturality _ _ _ := rfl

/-- If cochains on the completion are invariant under passage to its
special fibre, they inherit ordinary descent from uncompleted cochains. -/
public theorem ordinary_complete (h : Ordinary F)
    (hr : ∀ R, QuasiIso (F.map ((reduction p).app ((completion p).obj R)))) :
    Ordinary (completion p ⋙ F) := by
  let i := Functor.whiskerRight (unit p) (Sharp.modFunctor p ⋙ F)
  have hi (R : CommRingCat.{u}) : QuasiIso (i.app R) := by
    have hj : IsIso ((Sharp.modFunctor p).map ((unit p).app R)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (bijective p R)
    change QuasiIso (F.map ((Sharp.modFunctor p).map ((unit p).app R)))
    infer_instance
  let j := Functor.whiskerLeft (completion p) (Functor.whiskerRight (reduction p) F)
  exact (transfer j hr).mpr ((transfer i hi).mp (ArcCechBase.ordinary_mod p h))

/-- Descent for the open of the completion follows from ordinary descent
before completion, rigidity of complete rings, and invariance with supports. -/
public theorem punctured (h : Ordinary F) (he : ∀ R, Epi ((restriction p F).app R))
    (hr : ∀ R, QuasiIso (F.map ((reduction p).app ((completion p).obj R))))
    (hs : ∀ R, QuasiIso ((supported p F).map ((unit p).app R))) :
    Ordinary (completion p ⋙ away p ⋙ F) := by
  have hk := (transfer (Functor.whiskerRight (unit p) (supported p F)) hs).mp
    (ordinary_supported p F h he)
  intro a ha
  let w := (Functor.whiskeringLeft _ _ (CochainComplex AddCommGrpCat.{u+1} ℕ)).obj
    (completion.{u} p)
  let s := (sequence p F).map w
  exact ArcTotalExact.descends_right s.f s.g s.zero (fun R ↦
    (supported_exact p F he).map_of_exact ((evaluation _ _).obj ((completion p).obj R)))
      a (hk a ha) (ordinary_complete p F h hr a ha)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
