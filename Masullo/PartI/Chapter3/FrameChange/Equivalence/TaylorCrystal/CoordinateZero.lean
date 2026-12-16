module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JointLift
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient

/-! Complete I.3.5.7. A specialized vector has the same coordinates before and after factoring the coefficient map. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest
variable {R B C L A : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing L] [CommRing A]
  {a : A →+* R} {l : A →+* L} {r : A →+* C} {b : R →+* B} {c d : A →+* B}
  {M : ModuleCat.{0} A} {N : ModuleCat.{0} R}

theorem moved_twice (t : R →+* L) (ht : t.comp a = l) (i : L →+* C) (hi : i.comp l = r)
    (x : (extendScalars a).obj M) :
    moved l i hi M (moved a t ht M x) =
      moved (r := r) a (i.comp t) (by rw [RingHom.comp_assoc,ht,hi]) M x := by
  let e : (i.comp t).comp a = r := by rw [RingHom.comp_assoc,ht,hi]
  refine gen_induct a M (fun y =>
    moved l i hi M (moved a t ht M y) = moved a (i.comp t) e M y) ?_ ?_ x
  · intro y z hy hz
    rw [map_add,map_add,map_add,hy,hz]
  · intro z v
    rw [moved_scalar,moved_scalar,moved_scalar,moved_gen,moved_gen,moved_gen]
    rfl

theorem coordinate_zero (hd : b.comp a = d)
    (e : (extendScalars b).obj N ≅ (extendScalars c).obj M)
    (f : N ≅ (extendScalars a).obj M)
    (t : R →+* L) (ht : t.comp a = l)
    (i : L →+* C) (hi : i.comp l = r)
    (g : B →+* C) (hg : g.comp c = r) (hg' : g.comp d = r)
    (he : i.comp t = g.comp b) (x : N)
    (hx : moved c g hg M (e.hom (gen b N x)) = 0) :
    moved (r := r) a (i.comp t) (by rw [RingHom.comp_assoc,ht,hi]) M (f.hom x) = 0 := by
  rw [← moved_twice t ht i hi]
  apply (ConcreteCategory.bijective_of_isIso
    (evaluate g hg hg' (inCoordinates hd e f)).hom).injective
  rw [map_zero,coordinates_apply hd e f t ht i hi g hg hg' he,Iso.hom_inv_id_apply]
  exact hx

end Masullo.ADII.Scholze.TaylorCrystal
