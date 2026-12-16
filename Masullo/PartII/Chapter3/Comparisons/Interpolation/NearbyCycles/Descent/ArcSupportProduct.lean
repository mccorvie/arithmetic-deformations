module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportGeneric
import TauCeti.RingTheory.Localization.Prod

/-! Complete II.3.8.4.1. Localization preserves products of two affine rings.
This controls the restriction map on a disjoint union. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory
variable (p : ℕ)

local notation:max "L(" R ")" => Localization.Away (p : R)
local notation:max "j(" R ")" => algebraMap R L(R)

/-- On a ring in which p is invertible, restriction to the open is
already an isomorphism of rings. -/
public theorem iso_away (B : Type u) [CommRing B] (hu : IsUnit (p : B)) :
    IsIso ((toAway p).app (CommRingCat.of B)) := by
  let f : L(B) →+* B := IsLocalization.Away.lift (p : B) (g := RingHom.id B) hu
  have h (x : B) : f (j(B) x) = x :=
    IsLocalization.Away.lift_eq (p : B) (g := RingHom.id B) hu x
  refine ⟨CommRingCat.ofHom f, CommRingCat.hom_ext (RingHom.ext h), ?_⟩
  apply CommRingCat.hom_ext
  refine IsLocalization.ringHom_ext (S := L(B)) (Submonoid.powers (p : B))
    (RingHom.ext fun x ↦ ?_)
  exact congrArg (j(B)) (h x)

private theorem loc_away {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    [IsLocalization.Away (f (p : R)) L(S)] :
    loc p f = IsLocalization.Away.map L(R) L(S) f (p : R) := by
  refine IsLocalization.ringHom_ext (S := L(R)) (Submonoid.powers (p : R))
    (RingHom.ext fun x ↦ ?_)
  refine (loc_eq p f x).trans ?_
  symm
  simp only [RingHom.comp_apply, IsLocalization.Away.map, IsLocalization.map_eq]

variable (A B : Type u) [CommRing A] [CommRing B]

/-- The product of the two projections after inverting p. -/
@[expose] public def pair :
    (away p).obj (CommRingCat.of (A × B)) ⟶ CommRingCat.of (L(A) × L(B)) :=
  CommRingCat.ofHom ((loc p (RingHom.fst A B)).prod (loc p (RingHom.snd A B)))

/-- The canonical product comparison for localization is invertible. -/
public theorem pair_iso : IsIso (pair p A B) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have : IsLocalization.Away (RingHom.fst A B (p : A × B)) L(A) := by
    rw [map_natCast]
    infer_instance
  have : IsLocalization.Away (RingHom.snd A B (p : A × B)) L(B) := by
    rw [map_natCast]
    infer_instance
  have h := IsLocalization.Away.bijective_prod_map (S := L(A × B)) (S₁ := L(A)) (S₂ := L(B))
    (p : A × B) (RingHom.fst A B) (RingHom.snd A B) Function.bijective_id
  rw [← loc_away, ← loc_away] at h
  exact h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
