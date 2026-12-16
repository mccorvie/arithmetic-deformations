module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpNatural
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-! Complete II.3.8.4.1. Functorial p-adic completion, with its
natural unit and reduction isomorphism. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open CategoryTheory Completed TauCeti
universe u
variable (p : ℕ)
local notation "I(" A ")" => Ideal.span {(p : A)}
local notation "W(" A ")" => AdicCompletion I(A) A

/-- Completeness in the ring of scalars of the target. -/
public theorem complete (A : Type*) [CommRing A] :
    IsAdicComplete (Ideal.span {(p : W(A))}) W(A) :=
  (IsAdicComplete.span_natCast_iff (R := A) (S := W(A)) (M := W(A)) p).mp
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))

private theorem ext {A B : Type*} [CommRing A] [CommRing B] {g h : W(A) →+* W(B)}
    (he : ∀ x, g (algebraMap A W(A) x) = h (algebraMap A W(A) x)) : g = h := by
  have := complete p B
  apply AdicCompletion.ringHom_ext (J := I(W(B))) (Submodule.fg_span_singleton _)
  · rw [Ideal.map_span, Set.image_singleton, map_natCast, ← Ideal.map_le_iff_le_comap,
      Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [Ideal.map_span, Set.image_singleton, map_natCast, ← Ideal.map_le_iff_le_comap,
      Ideal.map_span, Set.image_singleton, map_natCast]
  · exact RingHom.ext he

/-- Complete ring homomorphisms by functoriality at every finite level. -/
@[expose] public def completion : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := CommRingCat.of W(A)
  map f := CommRingCat.ofHom (adicHom f.hom (map_natCast _ p))
  map_id A := by
    apply CommRingCat.hom_ext
    apply ext p
    intro x
    exact adicHom_of (RingHom.id A) (map_natCast _ p) x
  map_comp {A B C} f g := by
    apply CommRingCat.hom_ext
    apply ext p
    intro x
    refine (adicHom_of (g.hom.comp f.hom) (map_natCast _ p) x).trans ?_
    exact ((congrArg (adicHom g.hom (map_natCast _ p))
      (adicHom_of f.hom (map_natCast _ p) x)).trans (adicHom_of g.hom (map_natCast _ p) _)).symm

/-- The canonical ring map into the completion. -/
@[expose] public def unit : 𝟭 CommRingCat.{u} ⟶ completion p where
  app A := CommRingCat.ofHom (algebraMap A W(A))
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x ↦
    (adicHom_of f.hom (map_natCast _ p) x).symm)

/-- Left regularity of p survives completion. -/
public theorem regular (A : CommRingCat.{u}) (h : IsLeftRegular (p : A)) :
    IsLeftRegular (p : (completion p).obj A) := by
  change IsLeftRegular (p : W(A))
  simpa only [map_natCast] using (isLeftRegular_iff_isRegular.mp h).adicCompletion.left

/-- The canonical map on reductions is bijective, even with p-torsion. -/
public theorem bijective (A : CommRingCat.{u}) :
    Function.Bijective (Sharp.modMap p ((unit p).app A).hom) := by
  have h := AdicCompletion.quotientMap_algebraMap_bijective_one
    (Submodule.fg_span_singleton (p : A))
  have hm : (I(A)).map (algebraMap A W(A)) = I(W(A)) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have aux (J : Ideal W(A)) (hJ : (I(A)).map (algebraMap A W(A)) = J)
      (hle : I(A) ≤ J.comap (algebraMap A W(A))) :
      Function.Bijective (Ideal.quotientMap J (algebraMap A W(A)) hle) := by
    subst J
    exact h
  exact aux _ hm (Ideal.map_le_iff_le_comap.mp hm.le)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
