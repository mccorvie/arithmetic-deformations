module

public import Mathlib.Algebra.Category.Ring.Basic
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tests
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherCech
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLegs
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionColumns

/-! Complete II.3.8.4.1, p. 211. Descent implies invariance under
maps inducing bijections on complete tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcCollapse

open CategoryTheory Limits Generic ArcHigher ArcResolution
attribute [local instance] AffineCris.cochainSigns

universe u
variable (a : Arrow CommRingCat.{u})

private def fold (i : SimplexCategory) : a.cechConerve.obj i ⟶ a.right :=
  WidePushout.desc (arrows := fun _ : Fin (i.len+1) ↦ a.hom) a.hom
    (fun _ ↦ 𝟙 a.right) (fun _ ↦ Category.comp_id _)

private theorem leg_fold (i : SimplexCategory) (j : Fin (i.len+1)) :
    leg a i j ≫ fold a i = 𝟙 a.right := by
  erw [leg, fold, WidePushout.ι_desc]

private theorem head_fold (i : SimplexCategory) :
    a.augmentedCechConerve.hom.app i ≫ fold a i = a.hom := by
  erw [← leg_base a i 0, Category.assoc, leg_fold, Category.comp_id]

private def collapse (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) :
    a.cechConerve ⋙ F ⟶ (Functor.const SimplexCategory).obj (F.obj a.right) where
  app i := F.map (fold a i)
  naturality i j k := by
    change F.map (a.cechConerve.map k) ≫ F.map (fold a j) = F.map (fold a i) ≫ 𝟙 _
    rw [← F.map_comp, Category.comp_id]
    apply congrArg F.map
    apply ArcResolution.ext a
    intro l
    erw [← Category.assoc, leg_map, leg_fold, leg_fold]

private theorem fold_iso [Epi a.hom] (i : SimplexCategory) : IsIso (fold a i) := by
  refine ⟨leg a i 0, ?_, leg_fold a i 0⟩
  apply ArcResolution.ext a
  intro j
  rw [← Category.assoc, leg_fold, Category.id_comp, Category.comp_id]
  apply (cancel_epi a.hom).mp
  rw [leg_base, leg_base]

private theorem fold_epi (i : SimplexCategory) : Epi (fold a i) where
  left_cancellation g h e := by
    simpa only [← Category.assoc, leg_fold, Category.id_comp] using
      congrArg (leg a i 0 ≫ ·) e

private theorem fold_tests (p : ℕ) (ha : CompleteTests p a.hom.hom) (i : SimplexCategory) :
    CompleteTests p (fold a i).hom := by
  intro D _ _ g
  let x : a.cechConerve.obj i ⟶ CommRingCat.of D := CommRingCat.ofHom g
  obtain ⟨k, _, hu⟩ := ha D (a.augmentedCechConerve.hom.app i ≫ x).hom
  have e : fold a i ≫ CommRingCat.ofHom k = x := by
    apply ArcResolution.ext a
    intro j
    rw [← Category.assoc, leg_fold, Category.id_comp]
    symm
    apply CommRingCat.hom_ext
    apply hu (leg a i j ≫ x).hom
    exact congrArg CommRingCat.Hom.hom ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ x) (leg_base a i j)))
  refine ⟨k, congrArg CommRingCat.Hom.hom e, ?_⟩
  intro l hl
  have hl' : fold a i ≫ CommRingCat.ofHom l = x := CommRingCat.hom_ext hl
  have := fold_epi a i
  exact congrArg CommRingCat.Hom.hom ((cancel_epi (fold a i)).mp (hl'.trans e.symm))


variable (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

private def unitAug (R : CommRingCat.{u}) :
    (Functor.const SimplexCategory).obj (F.obj R) ⟶
    (Functor.const SimplexCategory).obj (F.obj R) := 𝟙 _

private theorem compare (hd : Descends F a) (hf : ∀ i, QuasiIso (F.map (fold a i))) :
    QuasiIso (F.map a.hom ≫ totalAugmentation (unitAug F a.right)) := by
  let g : a.cechConerve ⋙ F ⟶ (Functor.const SimplexCategory).obj (F.obj a.right) :=
    collapse a F
  have hq : QuasiIso ((totalCochains _).map g) := TorsionTotal.total_map g hf
  have e : aug F a ≫ g = (Functor.const SimplexCategory).map (F.map a.hom) ≫
      unitAug F a.right := by
    apply NatTrans.ext
    funext i
    exact ((F.map_comp _ _).symm.trans (congrArg F.map (head_fold a i))).trans
      (Category.comp_id _).symm
  rw [← totalAugmentation_naturality _ _ _ _ e]
  exact (quasiIso_iff_comp_right _ _).mpr hd

private theorem compare_epi [Epi a.hom] (hd : Descends F a) :
    QuasiIso (F.map a.hom ≫ totalAugmentation (unitAug F a.right)) := by
  apply compare a F hd
  intro i
  have := fold_iso a i
  infer_instance

private theorem unit_quasiIso (p : ℕ)
    (h : ∀ b : Arrow CommRingCat.{u}, CompleteTests p b.hom.hom → Descends F b)
    (R : CommRingCat.{u}) : QuasiIso (totalAugmentation (unitAug F R)) := by
  have hd : Descends F (Arrow.mk (𝟙 R)) :=
    h _ (fun _ _ _ x ↦ ⟨x, rfl, fun _ e ↦ e⟩)
  have he : Epi (Arrow.mk (𝟙 R)).hom := by change Epi (𝟙 R); infer_instance
  have hq := compare_epi (Arrow.mk (𝟙 R)) F hd
  change QuasiIso (F.map (𝟙 R) ≫ totalAugmentation (unitAug F R)) at hq
  rwa [F.map_id, Category.id_comp] at hq

/-- A functor satisfying Čech descent for all maps inducing bijections
on complete tests inverts each of these maps up to quasi-isomorphism. -/
public theorem quasiIso (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (h : ∀ b : Arrow CommRingCat.{u}, CompleteTests p b.hom.hom → Descends F b)
    (a : Arrow CommRingCat.{u}) (ha : CompleteTests p a.hom.hom) : QuasiIso (F.map a.hom) := by
  have := unit_quasiIso F p h a.right
  apply (quasiIso_iff_comp_right _ (totalAugmentation (unitAug F a.right))).mp
  apply compare a F (h a ha)
  intro i
  have he : Epi (Arrow.mk (fold a i)).hom := fold_epi a i
  apply (quasiIso_iff_comp_right _ (totalAugmentation (unitAug F a.right))).mp
  exact compare_epi (Arrow.mk (fold a i)) F (h _ (fold_tests a p ha i))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcCollapse
