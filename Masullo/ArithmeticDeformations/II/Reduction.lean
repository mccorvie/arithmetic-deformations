module

public import Masullo.Foundations.DividedPowers.Factorial

public section
namespace Masullo

/-- ADII, proof of Prop. 4.2.1, PDF p. 8. Only regularity at p is needed. -/
theorem pd_reduction {R : Type*} [CommRing R] {I : Ideal R} (γ : DividedPowers I)
    (p : ℕ) (hp : p.Prime) (h : Function.Injective ((p : R) * ·)) :
    Function.Injective ((pdSystem γ).of (p : R) * ·) ∧
      ∀ k : ℕ, Function.Bijective ((pdSystem γ).reduce ((p : R)^k)) := by
  have shrink (k : ℕ) : (pdSystem γ).Shrinks ((p : R)^k) := by
    rw [← Nat.cast_pow]
    exact System.factorial_shrinks _ _ (Nat.pow_pos hp.pos)
  have reg (k : ℕ) : Function.Injective (((p : R)^k) * ·) := by
    induction k with
    | zero => simp; exact fun _ _ e => e
    | succ k ih =>
      intro x y e
      simp only [pow_succ, mul_assoc] at e
      exact h (ih e)
  exact ⟨(pdSystem γ).regular _ h (by simpa using shrink 1),
    fun k => ⟨(pdSystem γ).reduce_injective _ (shrink k),
      (pdSystem γ).reduce_surjective _ (reg k) (shrink k)⟩⟩

end Masullo
