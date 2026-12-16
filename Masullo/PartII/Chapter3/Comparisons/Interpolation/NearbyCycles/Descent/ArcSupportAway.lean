module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCompletion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericFunctor

/-! Complete II.3.8.4.1. Inverting p before and after taking p-adic completions. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory Completed LiftConstants
variable (p : ℕ)

local notation:max "L(" R ")" => Localization.Away (p : R)
local notation:max "j(" R ")" => algebraMap R L(R)

/-- The localization of a ring map at the image of p. -/
@[expose] public def loc {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    L(R) →+* L(S) :=
  IsLocalization.Away.lift (p : R) (g := (j(S)).comp f)
    (by rw [RingHom.comp_apply, map_natCast f]; exact IsLocalization.Away.algebraMap_isUnit _)

/-- Computation of the localized map on elements of the ring. -/
public theorem loc_eq {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    loc p f (j(R) x) = j(S) (f x) :=
  IsLocalization.Away.lift_eq (p : R) _ x

/-- The open complement of the special fibre, on the ring side. -/
@[expose] public def away : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of L(R)
  map f := CommRingCat.ofHom (loc p f.hom)
  map_id R := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L(R)) (Submonoid.powers (p : R))
      (RingHom.ext fun x ↦ ?_)
    exact loc_eq p (RingHom.id R) x
  map_comp {R S T} f g := by
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (S := L(R)) (Submonoid.powers (p : R))
      (RingHom.ext fun x ↦ ?_)
    exact (loc_eq p (g.hom.comp f.hom) x).trans
      ((congrArg (loc p g.hom) (loc_eq p f.hom x)).trans (loc_eq p g.hom (f.hom x))).symm

/-- The localization map is natural in the ring. -/
@[expose] public def toAway : 𝟭 CommRingCat.{u} ⟶ away p where
  app R := CommRingCat.ofHom (j(R))
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x ↦ (loc_eq p f.hom x).symm)

/-- Restriction along localization at one element is induced by a
monomorphism on affine schemes. -/
public theorem epi (R : CommRingCat.{u}) : Epi ((toAway p).app R) := by
  constructor
  intro S g h e
  apply CommRingCat.hom_ext
  exact IsLocalization.ringHom_ext (S := L(R)) (Submonoid.powers (p : R))
    (congrArg CommRingCat.Hom.hom e)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
