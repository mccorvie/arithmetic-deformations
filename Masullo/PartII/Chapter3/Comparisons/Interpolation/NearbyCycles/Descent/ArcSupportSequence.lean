module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportPuncture
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryReduction

/-! Complete II.3.8.4.1. The complex of sections supported on the special fibre
and transport of ordinary arc descent along quasi-isomorphisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory Limits HomologicalComplex ArcOrdinary ArcHigher Generic
attribute [local instance] AffineCris.cochainSigns

variable {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

/-- Descent transfers to an objectwise quasi-isomorphic model. -/
public theorem transfer (f : F ⟶ G) (h : ∀ R, QuasiIso (f.app R)) :
    Ordinary F ↔ Ordinary G := by
  have eq (a : Arrow CommRingCat.{u}) : Descends F a ↔ Descends G a := by
    have hm := TorsionTotal.total_map (Functor.whiskerLeft a.cechConerve f)
      (fun i ↦ h (a.cechConerve.obj i))
    have hl := h a.left
    unfold Descends
    refine (quasiIso_iff_comp_right (totalAugmentation (aug F a))
      ((totalCochains _).map (Functor.whiskerLeft a.cechConerve f))).symm.trans ?_
    rw [← square f a]
    exact quasiIso_iff_comp_left _ _
  exact ⟨fun hf a ha ↦ (eq a).mp (hf a ha), fun hg a ha ↦ (eq a).mpr (hg a ha)⟩

variable (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

/-- The natural restriction of a complex to the complement of p. -/
@[expose] public def restriction : F ⟶ away p ⋙ F where
  app R := F.map ((toAway p).app R)
  naturality _ _ f := (F.map_comp _ _).symm.trans
    ((congrArg F.map ((toAway p).naturality f)).trans (F.map_comp _ _))

/-- For a complex whose restrictions are degreewise surjective, this
kernel models cochains with support in the special fibre. -/
@[expose] public def supported : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  kernel (restriction p F)

/-- The support sequence. -/
@[expose] public def sequence : ShortComplex (CommRingCat.{u} ⥤
    CochainComplex AddCommGrpCat.{u+1} ℕ) :=
  ShortComplex.mk _ _ (kernel.condition (restriction p F))

/-- On this model exactness requires only surjectivity of restriction. -/
public theorem supported_exact (h : ∀ R, Epi ((restriction p F).app R)) :
    (sequence p F).ShortExact := by
  have he : Epi (restriction p F) := (NatTrans.epi_iff_epi_app _).mpr h
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (restriction p F))
    (inferInstanceAs (Mono (kernel.ι (restriction p F)))) he

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
