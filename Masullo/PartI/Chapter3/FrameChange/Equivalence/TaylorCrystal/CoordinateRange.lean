module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InCoordinates
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorChange
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient

/-! Complete I.3.5.7. The lattice test in coordinates is equivalent to
belonging to the specialized right module. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct

variable {A R B L C : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing L] [CommRing C]
  {a : A →+* R} {b : R →+* B} {c d : A →+* B} {l : A →+* L} {r : A →+* C}
  {M : ModuleCat.{0} A} {N : ModuleCat.{0} R}

theorem moved_surjective (t : R →+* L) (ht : t.comp a = l) (hs : Function.Surjective t)
    (M : ModuleCat.{0} A) : Function.Surjective (moved a t ht M) := by
  intro x
  refine gen_induct l M (fun x => ∃ y, moved a t ht M y = x) ?_ ?_ x
  · rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v+w,map_add _ _ _⟩
  · intro z v
    obtain ⟨y,rfl⟩ := hs z
    exact ⟨y • gen a M v,by rw [moved_scalar,moved_gen]⟩

theorem coordinates_apply
    (hd : b.comp a = d)
    (e : (extendScalars b).obj N ≅ (extendScalars c).obj M)
    (f : N ≅ (extendScalars a).obj M)
    (t : R →+* L) (ht : t.comp a = l)
    (i : L →+* C) (hi : i.comp l = r)
    (g : B →+* C) (hg : g.comp c = r) (hg' : g.comp d = r)
    (he : i.comp t = g.comp b) (x : (extendScalars a).obj M) :
    (evaluate g hg hg' (inCoordinates hd e f)).hom (moved l i hi M (moved a t ht M x)) =
      moved c g hg M (e.hom (gen b N (f.inv x))) := by
  let η : N →+ (extendScalars c).obj M :=
    e.hom.hom.toAddMonoidHom.comp ((extendRestrictScalarsAdj b).unit.app N).hom.toAddMonoidHom
  have hη (z : R) (y : N) : η (z • y) = b z • η y :=
    (congrArg e.hom (gen_scalar b N z y)).trans (map_smul _ _ _)
  refine gen_induct a M (fun x => (evaluate g hg hg' (inCoordinates hd e f)).hom (moved l i hi M (moved a t ht M x)) =
      moved c g hg M (η (f.inv x))) ?_ ?_ x
  · intro u v hu hv
    rw [map_add,map_add,map_add,hu,hv,map_add,map_add,map_add]
  · intro z v
    rw [moved_scalar,moved_gen,moved_scalar,moved_gen,map_smul,evaluate_gen,
      inCoordinates_gen,map_smul,hη,moved_scalar,← RingHom.comp_apply,he]
    rfl

theorem coordinates_range
    (hd : b.comp a = d)
    (e : (extendScalars b).obj N ≅ (extendScalars c).obj M)
    (f : N ≅ (extendScalars a).obj M)
    (t : R →+* L) (ht : t.comp a = l)
    (i : L →+* C) (hi : i.comp l = r)
    (g : B →+* C) (hg : g.comp c = r) (hg' : g.comp d = r)
    (he : i.comp t = g.comp b) (hs : Function.Surjective t)
    (x : (extendScalars r).obj M) :
    (∃ z, moved l i hi M z = (evaluate g hg hg' (inCoordinates hd e f)).inv x) ↔
    ∃ y : N, x = moved c g hg M (e.hom (gen b N y)) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := moved_surjective t ht hs M z
    refine ⟨f.inv w,?_⟩
    rw [← coordinates_apply hd e f t ht i hi g hg hg' he,hz,Iso.inv_hom_id_apply]
  · rintro ⟨y,rfl⟩
    refine ⟨moved a t ht M (f.hom y),?_⟩
    have h := coordinates_apply hd e f t ht i hi g hg hg' he (f.hom y)
    rw [Iso.hom_inv_id_apply] at h
    rw [← h,Iso.hom_inv_id_apply]

theorem backward_range [Algebra A L] [Algebra A C]
    (hl : l = algebraMap A L) (hr : r = algebraMap A C)
    (j : L →ₐ[A] C) (hj : j.toRingHom.comp l = r)
    (u : (extendScalars r).obj M ≅ (extendScalars r).obj M) (x : C ⊗[A] M) :
    backward M hr u x ∈ LinearMap.range (j.toLinearMap.rTensor M) ↔
      ∃ z, moved l j.toRingHom hj M z = u.inv ((tensorIso r hr M).hom x) := by
  rw [← backward_apply M hr u x]
  have hh (y : L ⊗[A] M) : moved l j.toRingHom hj M ((tensorIso l hl M).hom y) =
      (tensorIso r hr M).hom (j.toLinearMap.rTensor M y) := tensor_change M hl hr j hj y
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(hh y).trans (congrArg (tensorIso r hr M).hom hy)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (tensorIso l hl M).hom).mp
      inferInstance).2 z
    refine ⟨y,?_⟩
    exact ((ConcreteCategory.isIso_iff_bijective (tensorIso r hr M).hom).mp
      inferInstance).1 ((hh y).symm.trans hz)

end Masullo.ADII.Scholze.TaylorCrystal
