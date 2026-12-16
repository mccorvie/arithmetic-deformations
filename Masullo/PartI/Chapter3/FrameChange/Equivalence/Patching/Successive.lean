module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Lifting

/-! Complete I.3.5.7. Initial and terminal precision conventions and
successive choices for the open changes of lattice. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching

/-- Choose a coherent family starting at an arbitrary first object. -/
theorem successive {X : ℕ → Type} (P : ∀ n, X n → Prop) (T : ∀ n, X n → X (n+1) → Prop)
    (x : X 0) (hx : P 0 x)
    (step : ∀ n a, P n a → ∃ b, P (n+1) b ∧ T n a b) :
    ∃ s : ∀ n, X n, s 0 = x ∧ (∀ n, P n (s n)) ∧ ∀ n, T n (s n) (s (n+1)) := by
  let f (n : ℕ) (a : {v : X n // P n v}) : {v : X (n+1) // P (n+1) v} :=
    ⟨(step n a.val a.property).choose,(step n a.val a.property).choose_spec.1⟩
  let s : ∀ n, {v : X n // P n v} := Nat.rec (motive := fun n => {v : X n // P n v}) ⟨x,hx⟩ f
  exact ⟨fun n => (s n).val,rfl,fun n => (s n).property,
    fun n => (step n (s n).val (s n).property).choose_spec.2⟩

end Masullo.ADII.Scholze.Patching
