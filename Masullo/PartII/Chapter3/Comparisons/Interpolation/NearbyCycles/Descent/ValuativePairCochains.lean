module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativePairs
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportPairs

/-! Complete II.3.8.4.1. Transporting the cochain product property along
an arbitrary presentation of a product of rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativePairs
universe u


open CategoryTheory Limits HomologicalComplex

/-- A functor which separates the two factors of the Cartesian product of
rings does so on every binary product cone. -/
public theorem cochains {F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (hf : ArcSupport.Pairs F) {P X Y : CommRingCat.{u}} (a : P ⟶ X) (b : P ⟶ Y)
    (h : IsLimit (BinaryFan.mk a b)) (n : ℕ) :
    Function.Bijective (fun x ↦ ((F.map a).f n x, (F.map b).f n x)) := by
  let l := CommRingCat.prodFanIsLimit X Y
  let e : P ≅ CommRingCat.of (X × Y) := h.conePointUniqueUpToIso l
  let i := CommRingCat.ofHom (RingHom.fst X Y)
  let j := CommRingCat.ofHom (RingHom.snd X Y)
  have he : e.hom ≫ i = a := h.conePointUniqueUpToIso_hom_comp l ⟨WalkingPair.left⟩
  have he' : e.hom ≫ j = b := h.conePointUniqueUpToIso_hom_comp l ⟨WalkingPair.right⟩
  have hi : IsIso ((F.map e.hom).f n) :=
    inferInstanceAs (IsIso ((eval _ _ n).map (F.map e.hom)))
  rw [← he, ← he', F.map_comp, F.map_comp, comp_f, comp_f]
  exact (hf X Y n).comp ((ConcreteCategory.isIso_iff_bijective _).mp hi)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativePairs
