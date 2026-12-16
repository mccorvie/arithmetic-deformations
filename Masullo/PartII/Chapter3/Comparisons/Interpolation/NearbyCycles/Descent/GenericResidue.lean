module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectAdjunction

/-! Complete II.3.8.4.1. Residue rings of bounded tests and their
functorial R-points, including restriction to the perfect tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
open TauCeti CategoryTheory Coherent Reflection
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

/-- A map of tests descends to the residue rings. -/
public theorem compatible {X Y : Test p R} (f : X ⟶ Y) :
    H.map (algebraMap T X.ring) ≤
      (H.map (algebraMap T Y.ring)).comap f.val.hom.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
    show f.val.hom.toRingHom.comp (algebraMap T X.ring) = algebraMap T Y.ring from
      RingHom.ext f.val.hom.commutes]

variable (p R)

/-- Reduce each marked prism by the image of the base ideal. -/
@[expose] public def residue : Test p R ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (X.ring ⧸ H.map (algebraMap T X.ring))
  map f := CommRingCat.ofHom (Ideal.quotientMap _ f.val.hom.toRingHom (compatible f))
  map_id X := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- The residue markings are compatible with every refinement of tests. -/
@[expose] public def marking :
    (Functor.const (Test p R)).obj (CommRingCat.of R) ⟶ residue p R where
  app X := CommRingCat.ofHom X.point.mark
  naturality X Y f := by
    refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    change Y.point.mark r = Ideal.quotientMap _ f.val.hom.toRingHom (compatible f) (X.point.mark r)
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.point.mark r)
    rw [← hx]
    exact f.property.2 r x hx.symm

/-- Residue rings on the perfect subcategory. -/
@[expose] public def perfectResidue :
    (tests p R).FullSubcategory ⥤ CommRingCat.{u} :=
  (tests p R).ι ⋙ residue p R

/-- The affine point of each perfect test. -/
@[expose] public def perfectMarking :
    (Functor.const (tests p R).FullSubcategory).obj (CommRingCat.of R) ⟶ perfectResidue p R :=
  Functor.whiskerLeft (tests p R).ι (marking p R)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
