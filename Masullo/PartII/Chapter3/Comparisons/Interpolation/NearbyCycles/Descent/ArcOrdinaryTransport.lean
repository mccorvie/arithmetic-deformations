module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryProjector
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonRecovery

/-! Complete II.3.8.4.1. Transport of descent along a morphism of Čech diagrams
which is an isomorphism after punctured completion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
universe u

open CategoryTheory Limits Generic ArcHigher
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

variable {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : R ⟶ T)
    (q : Arrow.mk a ⟶ Arrow.mk b) (H : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

private theorem aug_comm (h : q.left = 𝟙 R) :
    aug H (Arrow.mk a) ≫ Functor.whiskerRight (Arrow.mapCechConerve q) H =
    (Functor.const SimplexCategory).map (𝟙 (H.obj R)) ≫ aug H (Arrow.mk b) := by
  apply NatTrans.ext
  funext i
  have w : q.left ≫ (Arrow.mk b).augmentedCechConerve.hom.app i =
      (Arrow.mk a).augmentedCechConerve.hom.app i ≫ (Arrow.mapCechConerve q).app i :=
    NatTrans.congr_app (Arrow.mapAugmentedCechConerve q).w i
  erw [h, Category.id_comp] at w
  exact ((H.map_comp _ _).symm.trans (congrArg H.map w.symm)).trans (Category.id_comp _).symm

/-- Čech descent is insensitive to a change of covering object which
induces termwise isomorphisms of coefficient complexes. -/
public theorem transport (h : q.left = 𝟙 R)
    (hi : ∀ i, IsIso (H.map ((Arrow.mapCechConerve q).app i))) :
    Descends H (Arrow.mk a) ↔ Descends H (Arrow.mk b) := by
  let g := Functor.whiskerRight (Arrow.mapCechConerve q) H
  have hm : QuasiIso ((totalCochains _).map g) := TorsionTotal.total_map g
    (fun i ↦ by
      change QuasiIso (H.map ((Arrow.mapCechConerve q).app i))
      infer_instance)
  have hs := totalAugmentation_naturality (aug H (Arrow.mk a)) (aug H (Arrow.mk b))
    (𝟙 (H.obj R)) g (aug_comm a b q H h)
  erw [Category.id_comp] at hs
  unfold Descends
  refine (quasiIso_iff_comp_right (totalAugmentation (aug H (Arrow.mk a)))
    ((totalCochains _).map g)).symm.trans ?_
  erw [hs]

/-- A morphism of rings which becomes bijective on punctured completion
induces isomorphisms on the actual generic torsion cochains. -/
public theorem puncture_iso (p m : ℕ) (a : R ⟶ S)
    (h : Function.Bijective (Completed.punctureMap a.hom (map_natCast a.hom p))) :
    IsIso ((cochains p ⋙ TorsionTotal.part m _).map a) := by
  obtain ⟨i, j, e⟩ := Big.punctured_map p a
  have he : (j : _ → _ ) ∘ ((Big.punctured p).map a).hom =
      (Completed.punctureMap a.hom (map_natCast a.hom p)) ∘ i := funext e
  have hf : Function.Bijective ((Big.punctured p).map a).hom :=
    (Function.Bijective.of_comp_iff' j.bijective _).mp (he.symm ▸ h.comp i.bijective)
  have hi : IsIso ((Big.punctured p).map a) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hf
  unfold cochains
  simp only [Functor.comp_map]
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcOrdinary
