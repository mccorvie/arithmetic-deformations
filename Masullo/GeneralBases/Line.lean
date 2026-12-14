module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Nat.Cast.Basic

public section
namespace Masullo.Line

/-- The coefficient test in GB, PDF p. 6, in the basis e_j = u^[j]. -/
def Decays (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ j ≥ k, (n.factorial : ℤ) ∣ a j

/-- At level n we must agree exactly in low degrees and modulo n! above. -/
def Printable (a : ℕ → ℤ) (n : ℕ) : Prop :=
  ∃ b : ℕ → ℤ, (∃ k : ℕ, ∀ j ≥ k, b j = 0) ∧
    (∀ j < n, b j = a j) ∧ ∀ j ≥ n, (n.factorial : ℤ) ∣ a j - b j

/-- A printable sequence admits a finitely supported representative at level `n`. -/
theorem printable_iff (a : ℕ → ℤ) (n : ℕ) :
    Printable a n ↔
      ∃ b : ℕ → ℤ, (∃ k : ℕ, ∀ j ≥ k, b j = 0) ∧
        (∀ j < n, b j = a j) ∧ ∀ j ≥ n, (n.factorial : ℤ) ∣ a j - b j :=
  Iff.rfl

theorem decays_iff (a : ℕ → ℤ) : Decays a ↔ ∀ n, Printable a n := by
  constructor
  · intro h n
    obtain ⟨k, hk⟩ := h n
    refine ⟨fun j => if j < max n k then a j else 0, ⟨max n k, ?_⟩, ?_, ?_⟩
    · intro j hj
      exact ite_eq_right (not_lt.mpr hj)
    · intro j hj
      exact ite_eq_left (lt_of_lt_of_le hj (le_max_left _ _))
    · intro j _
      dsimp only
      split
      · simp
      · rename_i hj
        rw [sub_zero]
        exact hk j ((Nat.le_trans (le_max_right _ _)) (le_of_not_gt hj))
  · intro h n
    obtain ⟨b, ⟨k, hk⟩, _, hb⟩ := h n
    refine ⟨max k n, fun j hj => ?_⟩
    have e := hb j ((Nat.le_trans (le_max_right _ _)) hj)
    rwa [hk j ((Nat.le_trans (le_max_left _ _)) hj), sub_zero] at e

theorem factorial_decays : Decays (fun j => j.factorial) := by
  intro n
  refine ⟨n, fun j hj => ?_⟩
  obtain ⟨d, e⟩ := Nat.factorial_dvd_factorial hj
  exact ⟨d, by dsimp only; rw [e, Nat.cast_mul]⟩

theorem ones_fail : ¬ Decays (fun _ => 1) := by
  intro h
  obtain ⟨k, hk⟩ := h 2
  exact (by decide : ¬ ((Nat.factorial 2 : ℤ) ∣ 1)) (hk k le_rfl)

end Masullo.Line
