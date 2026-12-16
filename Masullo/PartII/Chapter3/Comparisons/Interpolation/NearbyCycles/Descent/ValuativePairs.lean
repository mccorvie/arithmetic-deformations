module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeResult
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! Complete II.3.8.4.1. A change of scalars described by pushout squares
preserves binary products of algebras under a fixed ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativePairs
universe u


open CategoryTheory Limits

variable {B : CommRingCat.{u}}
    (U : Under B ⥤ Under B) (i : 𝟭 (Under B) ⟶ U)
    (hi : ∀ {R S : Under B} (a : R ⟶ S), IsPushout (i.app R).right a.right
      (U.map a).right (i.app S).right)

private def root (R : Under B) : Under.mk (𝟙 B) ⟶ R := Under.homMk R.hom (Category.id_comp _)

private theorem root_comp {R S : Under B} (a : R ⟶ S) : root R ≫ a = root S :=
  Under.UnderMorphism.ext (Under.w a)

private def tip (i : 𝟭 (Under B) ⟶ U) := (i.app (Under.mk (𝟙 B))).right

include hi in
private def presentation :
    Under.pushout (tip U i) ⋙ Under.forget _ ≅ U ⋙ Under.forget B :=
  NatIso.ofComponents (fun R ↦ (hi (root R)).flip.isoPushout.symm) (by
    intro R S a
    apply pushout.hom_ext
    · change pushout.inl R.hom (tip U i) ≫ pushout.desc _ _ _ ≫ _ = _
      erw [pushout.inl_desc_assoc, Category.assoc, (hi (root S)).flip.inl_isoPushout_inv,
        ← Category.assoc, (hi (root R)).flip.inl_isoPushout_inv]
      exact (hi a).w.symm
    · change pushout.inr R.hom (tip U i) ≫ pushout.desc _ _ _ ≫ _ = _
      erw [pushout.inr_desc_assoc, (hi (root S)).flip.inr_isoPushout_inv,
        ← Category.assoc, (hi (root R)).flip.inr_isoPushout_inv]
      exact congrArg (fun k ↦ (U.map k).right) (root_comp a).symm |>.trans
        (congrArg (fun k ↦ k.right) (U.map_comp (root R) a)))

include hi in
/-- The underlying rings after base change preserve a chosen binary product. -/
public def mapped {P X Y : Under B} (a : P ⟶ X) (b : P ⟶ Y)
    (h : IsLimit (BinaryFan.mk a.right b.right)) :
    IsLimit (BinaryFan.mk (U.map a).right (U.map b).right) := by
  let F := U ⋙ Under.forget B
  have : PreservesLimit (pair X Y) F :=
    preservesLimit_of_natIso _ (presentation U i hi)
  exact mapIsLimitOfPreservesOfIsLimit F a b
    (isLimitOfReflectsOfMapIsLimit (Under.forget B) a b h)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativePairs
