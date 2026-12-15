module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.6, p. 21 (`cor:crystal-lift`, lines 1205–1210).
Transport of identified fibres along the given equivalence of categories. -/

public section
namespace Masullo.ADIV
open CategoryTheory

section

private theorem identified_closed {C D : Type*} [Category* C] [Category* D]
    (r : C ⥤ D) (T : D) : (Identified r T).IsClosedUnderIsomorphisms where
  of_iso {X Y} i hX := by
    have : IsIso i.hom.left := (CostructuredArrow.proj r T).map_isIso i.hom
    rw [identified_iff_isIso, ← isIso_comp_left_iff (r.map i.hom.left), CostructuredArrow.w]
    exact identified_iff_isIso.mp hX

end

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    (e : C₁ ≌ C₂) (r : C₁ ⥤ C₃) (T : C₃)

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The equivalence carries systems with an
identified first level to lifts with identified fibre. It lies over `e.functor`
and transports the identification by the inverse unit of `e`. -/
theorem identified_equivalence :
    let fibre := e.inverse ⋙ r
    ∃ a : (Identified r T).FullSubcategory ≌ (Identified fibre T).FullSubcategory,
      ∃ u : a.functor ⋙ (Identified fibre T).ι ⋙ CostructuredArrow.proj fibre T ≅
          (Identified r T).ι ⋙ CostructuredArrow.proj r T ⋙ e.functor,
        ∀ S, (a.functor.obj S).obj.hom =
          fibre.map (u.hom.app S) ≫ r.map (e.unitIso.inv.app S.obj.left) ≫ S.obj.hom := by
  let fibre := e.inverse ⋙ r
  let E : CostructuredArrow r T ≌ CostructuredArrow fibre T :=
    (CostructuredArrow.mapNatIso (e.funInvIdAssoc r).symm).trans
      (CostructuredArrow.pre e.functor fibre T).asEquivalence
  have h : (Identified fibre T).inverseImage E.functor = Identified r T := by
    funext X
    apply propext
    rw [ObjectProperty.prop_inverseImage_iff, identified_iff_isIso, identified_iff_isIso]
    exact isIso_comp_left_iff ((e.funInvIdAssoc r).hom.app X.left) X.hom
  have := identified_closed fibre T
  refine ⟨E.congrFullSubcategory h, Iso.refl _, fun S => ?_⟩
  change (e.funInvIdAssoc r).hom.app S.obj.left ≫ S.obj.hom =
    fibre.map (𝟙 (e.functor.obj S.obj.left)) ≫ r.map (e.unitIso.inv.app S.obj.left) ≫ S.obj.hom
  rw [fibre.map_id, Category.id_comp, e.funInvIdAssoc_hom_app]

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. A lift whose fibre is isomorphic to `T`
exists exactly when some system has first level isomorphic to `T`. -/
theorem lift_criterion_exists_iff :
    let fibre := e.inverse ⋙ r
    (∃ F : C₂, Nonempty (fibre.obj F ≅ T)) ↔ (∃ S : C₁, Nonempty (r.obj S ≅ T)) := by
  constructor
  · rintro ⟨F, h⟩
    exact ⟨e.inverse.obj F, h⟩
  · rintro ⟨S, ⟨i⟩⟩
    exact ⟨e.functor.obj S, ⟨r.mapIso (e.unitIso.app S).symm ≪≫ i⟩⟩

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The existence criterion follows for any
family of horizontal identifications once these correspond to fibre isomorphisms. -/
theorem lift_criterion_exists_iff_of_horizontal (horizontal : C₂ → Sort*)
    (h : ∀ F, Nonempty (horizontal F ≃ ((e.inverse ⋙ r).obj F ≅ T))) :
    (∃ F : C₂, Nonempty (horizontal F)) ↔ (∃ S : C₁, Nonempty (r.obj S ≅ T)) := by
  refine Iff.trans (exists_congr fun F => ?_) (lift_criterion_exists_iff e r T)
  exact (h F).elim fun i => i.nonempty_congr

end Masullo.ADIV
