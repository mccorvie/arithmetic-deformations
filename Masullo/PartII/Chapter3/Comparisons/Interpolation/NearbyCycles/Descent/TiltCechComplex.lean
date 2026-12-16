module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechFamilies
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-! Complete II.3.8.4.1. The cosimplicial identities on arbitrary
choices of the powers of a marked arrow. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

open AlgebraicTopology
open scoped Simplicial

private def reindex {a b : ℕ} (g : Fin (a+1) → Fin (b+1)) : D.obj a ⟶ D.obj b :=
  (D.universal a _ (D.base b) (fun i ↦ D.slot b (g i)) (fun i ↦ D.over _ (g i))).exists.choose

private theorem slot_reindex {a b : ℕ} (g : Fin (a+1) → Fin (b+1)) (i : Fin (a+1)) :
    D.slot a i ≫ reindex D g = D.slot b (g i) :=
  (D.universal a _ (D.base b) (fun i ↦ D.slot b (g i))
    (fun i ↦ D.over _ (g i))).exists.choose_spec.2 i

private def diagram : SimplexCategory ⥤ C where
  obj n := D.obj n.len
  map g := reindex D g.toOrderHom
  map_id n := by
    apply D.ext
    intro i
    rw [slot_reindex, Category.comp_id]
    rfl
  map_comp g h := by
    apply D.ext
    intro i
    rw [slot_reindex, ← Category.assoc, slot_reindex, slot_reindex]
    rfl

private theorem diff_eq (A : C ⥤ AddCommGrpCat.{u+1}) (n : ℕ) :
    D.diff A n = (AlternatingCofaceMapComplex.objD (diagram D ⋙ A) n).hom := by
  let h : (A.obj (D.obj n) ⟶ A.obj (D.obj (n+1))) →+
      (A.obj (D.obj n) →+ A.obj (D.obj (n+1))) :=
    { toFun := fun f ↦ f.hom
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change D.diff A n = h (∑ i : Fin (n+2), (-1 : ℤ)^i.val • A.map
    ((diagram D).map (SimplexCategory.δ i)))
  erw [map_sum h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [map_zsmul h]
  rfl

/-- The Čech coboundary squares to zero. -/
public theorem PowersOf.diff_diff (A : C ⥤ AddCommGrpCat.{u+1}) (n : ℕ)
    (x : A.obj (D.obj n)) : D.diff A (n+1) (D.diff A n x) = 0 := by
  rw [diff_eq, diff_eq]
  exact ConcreteCategory.congr_hom
    (AlternatingCofaceMapComplex.d_squared (diagram D ⋙ A) n) x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
