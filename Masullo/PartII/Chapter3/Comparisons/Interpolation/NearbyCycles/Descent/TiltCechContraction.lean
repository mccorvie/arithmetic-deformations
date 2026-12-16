module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechBasis

/-! Complete II.3.8.4.1. Contraction on the tuples over a point of
the representable presheaf. No functorial choice of a lift is needed. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

private def liftAt {T : C} (b : X ⟶ T) (h : ∃ y : Y ⟶ T, f ≫ y = b) : Y ⟶ T :=
  h.choose

private theorem base_lifts {n : ℕ} {T : C} (t : D.obj n ⟶ T) :
    ∃ y : Y ⟶ T, f ≫ y = D.base n ≫ t :=
  ⟨D.slot n 0 ≫ t, by rw [← Category.assoc, D.over]⟩

private def newSlot {n : ℕ} {T : C} (t : D.obj n ⟶ T) : Fin (n+2) → (Y ⟶ T) :=
  Fin.cons (α := fun _ ↦ Y ⟶ T) (liftAt _ (base_lifts D t)) (fun j ↦ D.slot n j ≫ t)

private theorem newSlot_over {n : ℕ} {T : C} (t : D.obj n ⟶ T) (i : Fin (n+2)) :
    f ≫ newSlot D t i = D.base n ≫ t := by
  cases i using Fin.cases with
  | zero => exact (base_lifts D t).choose_spec
  | succ j => rw [newSlot, Fin.cons_succ, ← Category.assoc, D.over]

/-- Prepend one fixed slot chosen only from the common base map. -/
public def PowersOf.prepend {n : ℕ} {T : C} (t : D.obj n ⟶ T) :
    D.obj (n+1) ⟶ T :=
  (D.universal _ _ _ _ (newSlot_over D t)).exists.choose

private theorem slot_prepend {n : ℕ} {T : C} (t : D.obj n ⟶ T) (i : Fin (n+2)) :
    D.slot (n+1) i ≫ D.prepend t = newSlot D t i :=
  (D.universal _ _ _ _ (newSlot_over D t)).exists.choose_spec.2 i

/-- Forgetting the prepended slot recovers the tuple. -/
public theorem PowersOf.face_prepend_zero {n : ℕ} {T : C} (t : D.obj n ⟶ T) :
    D.face n 0 ≫ D.prepend t = t := by
  apply D.ext
  intro j
  rw [← Category.assoc, D.slot_face, Fin.zero_succAbove, slot_prepend, newSlot, Fin.cons_succ]

private theorem liftAt_eq {T : C} {b c : X ⟶ T} (hb : ∃ y : Y ⟶ T, f ≫ y = b)
    (hc : ∃ y : Y ⟶ T, f ≫ y = c) (eq : b = c) : liftAt b hb = liftAt c hc := by
  subst c
  rfl

/-- Skipping any old slot commutes with insertion at the beginning. -/
public theorem PowersOf.face_prepend_succ {n : ℕ} {T : C} (t : D.obj (n+1) ⟶ T)
    (i : Fin (n+2)) :
    D.face (n+1) i.succ ≫ D.prepend t = D.prepend (D.face n i ≫ t) := by
  apply D.ext
  intro j
  rw [← Category.assoc, D.slot_face, slot_prepend, slot_prepend]
  cases j using Fin.cases with
  | zero =>
    rw [Fin.succ_succAbove_zero, newSlot, newSlot, Fin.cons_zero, Fin.cons_zero]
    exact liftAt_eq _ _ (by rw [← Category.assoc, D.base_face])
  | succ j =>
    rw [Fin.succ_succAbove_succ, newSlot, newSlot, Fin.cons_succ, Fin.cons_succ,
      ← Category.assoc, D.slot_face]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
