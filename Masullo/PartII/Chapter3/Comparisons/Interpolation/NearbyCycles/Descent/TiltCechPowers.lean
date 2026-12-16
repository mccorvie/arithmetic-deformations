module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechExact

/-! Complete II.3.8.4.1. Čech rows for a cover by one arrow,
without a global finite limits assumption on the site. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

/-- The powers of one arrow, written in ring direction. Every
compatible tuple is represented by a unique map out of the power. -/
public structure PowersOf {C : Type (u+1)} [Category.{u} C] {X Y : C} (f : X ⟶ Y) where
  obj : ℕ → C
  base : ∀ n, X ⟶ obj n
  slot : ∀ n, Fin (n+1) → (Y ⟶ obj n)
  over : ∀ n i, f ≫ slot n i = base n
  universal : ∀ n (W : C) (b : X ⟶ W) (t : Fin (n+1) → (Y ⟶ W)),
    (∀ i, f ≫ t i = b) → ∃! u : obj n ⟶ W, base n ≫ u = b ∧ ∀ i, slot n i ≫ u = t i

variable (D : PowersOf f)

/-- The coface omitting the given slot. -/
@[expose] public def PowersOf.face (n : ℕ) (i : Fin (n+2)) : D.obj n ⟶ D.obj (n+1) :=
  (D.universal n _ (D.base (n+1)) (fun j ↦ D.slot (n+1) (i.succAbove j))
    (fun _ ↦ D.over _ _)).exists.choose

public theorem PowersOf.slot_face (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)) :
    D.slot n j ≫ D.face n i = D.slot (n+1) (i.succAbove j) :=
  (D.universal n _ (D.base (n+1)) (fun j ↦ D.slot (n+1) (i.succAbove j))
    (fun _ ↦ D.over _ _)).exists.choose_spec.2 j

public theorem PowersOf.base_face (n : ℕ) (i : Fin (n+2)) :
    D.base n ≫ D.face n i = D.base (n+1) :=
  (D.universal n _ (D.base (n+1)) (fun j ↦ D.slot (n+1) (i.succAbove j))
    (fun _ ↦ D.over _ _)).exists.choose_spec.1

/-- Equality can be checked on all slots. -/
public theorem PowersOf.ext {n : ℕ} {W : C} {v w : D.obj n ⟶ W}
    (h : ∀ j, D.slot n j ≫ v = D.slot n j ≫ w) : v = w := by
  have hh (j) : f ≫ (D.slot n j ≫ v) = D.base n ≫ v := by rw [← Category.assoc, D.over]
  apply (D.universal _ _ _ _ hh).unique
  · exact ⟨rfl, fun _ ↦ rfl⟩
  · exact ⟨by rw [← D.over n 0, Category.assoc, Category.assoc, h], fun j ↦ (h j).symm⟩

/-- Alternating cochain operator on the given additive presheaf. -/
@[expose] public def PowersOf.diff (A : C ⥤ AddCommGrpCat.{u+1}) (n : ℕ) :
    A.obj (D.obj n) →+ A.obj (D.obj (n+1)) :=
  ∑ i, (-1 : ℤ) ^ i.val • (A.map (D.face n i)).hom

/-- Vanishing in every strictly positive degree for this Čech row. -/
@[expose] public def PowersOf.Positive (A : C ⥤ AddCommGrpCat.{u+1}) : Prop :=
  ∀ n, Function.Exact (D.diff A n) (D.diff A (n+1))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
