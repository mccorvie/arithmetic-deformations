module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechQuotient

/-! Complete II.3.8.4.1. The kernel of the first differential consists
of matching sections for the single augmentation arrow. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

/-- Every pair of arrows agreeing on the base factors through the
two faces of the first power. -/
public theorem PowersOf.overlap {Z : C} (u v : D.obj 0 ⟶ Z)
    (h : D.base 0 ≫ u = D.base 0 ≫ v) :
    ∃ w : D.obj 1 ⟶ Z, D.face 0 0 ≫ w = u ∧ D.face 0 1 ≫ w = v := by
  let t : Fin 2 → (Y ⟶ Z) := Fin.cons (α := fun _ ↦ Y ⟶ Z)
    (D.slot 0 0 ≫ v) (fun _ ↦ D.slot 0 0 ≫ u)
  have ht (i) : f ≫ t i = D.base 0 ≫ u := by
    cases i using Fin.cases with
    | zero => rw [show t 0 = D.slot 0 0 ≫ v from rfl, ← Category.assoc, D.over, h]
    | succ j => rw [show t j.succ = D.slot 0 0 ≫ u by simp only [t, Fin.cons_succ],
        ← Category.assoc, D.over]
  obtain ⟨w, ⟨_, hw⟩, _⟩ := D.universal 1 Z _ _ ht
  refine ⟨w, D.ext ?_, D.ext ?_⟩
  · intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [← Category.assoc, D.slot_face, Fin.zero_succAbove, hw]
    rfl
  · intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [← Category.assoc, D.slot_face, Fin.one_succAbove_zero, hw]
    rfl

/-- The two terms of the first differential are equal precisely
when the section matches after every pair of restrictions. -/
public theorem PowersOf.matches (A : C ⥤ AddCommGrpCat.{u+1}) (x : A.obj (D.obj 0)) :
    D.diff A 0 x = 0 ↔ ∀ (Z : C) (u v : D.obj 0 ⟶ Z), D.base 0 ≫ u = D.base 0 ≫ v →
      A.map u x = A.map v x := by
  rw [D.diff_apply, Fin.sum_univ_succ, Fin.sum_univ_one, Fin.val_zero, Fin.val_succ,
    Fin.val_zero, pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg,
    sub_eq_zero]
  constructor
  · intro he Z u v h
    obtain ⟨w, rfl, rfl⟩ := D.overlap u v h
    rw [A.map_comp, A.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, he]
    rfl
  · intro h
    exact h _ _ _ (by rw [D.base_face, D.base_face])

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
