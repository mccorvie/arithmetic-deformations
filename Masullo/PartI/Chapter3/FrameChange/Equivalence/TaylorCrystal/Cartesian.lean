module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Reflect

/-! Complete I.3.5.7. Two tests for cartesian arrows on a diagram of modules. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat MixedTest
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  (a : A →+* B) (b : B →+* C) {M : ModuleCat.{0} A} {N : ModuleCat.{0} B} {P : ModuleCat.{0} C}

/-- The linear extension of a semilinear arrow. -/
@[expose] def extension (u : M ⟶ (restrictScalars a).obj N) : (extendScalars a).obj M ⟶ N :=
  ((extendRestrictScalarsAdj a).homEquiv M N).symm u

theorem extension_gen (u : M ⟶ (restrictScalars a).obj N) (m : M) :
    extension a u (gen a M m) = (u m : N) :=
  congrArg (fun z => z m) (((extendRestrictScalarsAdj a).homEquiv M N).apply_symm_apply u)

theorem extension_comp (u : M ⟶ (restrictScalars a).obj N) (v : N ⟶ (restrictScalars b).obj P)
    (w : M ⟶ (restrictScalars (b.comp a)).obj P) (hw : ∀ x : M, w x = v (u x)) :
    extension (b.comp a) w =
      (extendScalarsComp a b).hom.app M ≫ (extendScalars b).map (extension a u) ≫
        extension b v := by
  apply ExtendScalars.hom_ext
  intro m
  have h : (extendScalarsComp a b).hom.app M (gen (b.comp a) M m) = gen b _ (gen a M m) :=
    extendScalarsComp_hom_app_one_tmul a b M m
  have h' (x : (extendScalars a).obj M) :
      (extendScalars b).map (extension a u) (gen b _ x) = gen b N (extension a u x) := rfl
  refine (extension_gen (b.comp a) w m).trans ?_
  change _ = extension b v ((extendScalars b).map (extension a u)
    ((extendScalarsComp a b).hom.app M (gen (b.comp a) M m)))
  rw [h,h',extension_gen,extension_gen]
  exact hw m

theorem cartesian_comp (u : M ⟶ (restrictScalars a).obj N) (v : N ⟶ (restrictScalars b).obj P)
    {c : A →+* C} (hc : b.comp a = c) (w : M ⟶ (restrictScalars c).obj P)
    (hw : ∀ x : M, w x = v (u x)) (hu : IsIso (extension a u)) (hv : IsIso (extension b v)) :
    IsIso (extension c w) := by
  subst c
  rw [extension_comp a b u v w hw]
  infer_instance

/-- A first arrow followed by cartesian restriction along a split map is
cartesian if the composite is. -/
theorem cartesian_cancel (u : M ⟶ (restrictScalars a).obj N) (v : N ⟶ (restrictScalars b).obj P)
    {c : A →+* C} (hc : b.comp a = c) (w : M ⟶ (restrictScalars c).obj P)
    (hw : ∀ x : M, w x = v (u x)) (hv : IsIso (extension b v)) (hi : IsIso (extension c w))
    (hr : letI := b.toAlgebra
          ∃ r : C →ₗ[B] B, r 1 = 1) : IsIso (extension a u) := by
  subst c
  rw [extension_comp a b u v w hw] at hi
  apply reflect_iso b hr
  have hj := IsIso.of_isIso_comp_left ((extendScalarsComp a b).hom.app M)
    ((extendScalars b).map (extension a u) ≫ extension b v)
  exact IsIso.of_isIso_comp_right _ (extension b v)

end Masullo.ADII.Scholze.TaylorCrystal
