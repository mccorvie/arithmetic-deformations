module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltStepMap

/-! Complete II.3.8.4.1. The successive Amitsur differentials,
with their chain, Frobenius and naturality identities. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

/-- A functorial tensor term with a differential to the next term.
The chain condition refers to the alternating differential obtained by
inserting one more unit. -/
public structure Degree (p : ℕ) where
  T : Terms.{u} p
  δ : ∀ X, T.B X →ₗ[X.R] T.B X ⊗[X.R] X.S
  power : ∀ X x (k : ℕ), δ X (x ^ p^k) = δ X x ^ p^k
  closed : ∀ X x, step (δ X) (δ X x) = 0
  natural : ∀ {X Y} (i : Arrow X Y) x, δ Y (T.map i x) = T.next.map i (δ X x)

variable [Fact p.Prime]

/-- The alternating difference on the cover. -/
@[expose] public def Degree.start (p : ℕ) [Fact p.Prime] : Degree.{u} p where
  T := Terms.start p
  δ X := first X.R X.S
  power X := first_power (S := X.S) X.char
  closed X := first_closed (S := X.S) X.R
  natural i := first_natural i

/-- Assemble the next differential by the alternating formula. -/
@[expose] public def Degree.next (D : Degree.{u} p) : Degree.{u} p where
  T := D.T.next
  δ X := step (D.δ X)
  power X := step_power X.char (D.δ X) (D.power X)
  closed X := step_closed (D.δ X) (D.closed X)
  natural i := step_natural D.T i _ _ (D.natural i)

/-- The degree-n Amitsur differential on all punctured covers at once.
There are n+1 tensor factors in its domain. -/
@[expose] public def amitsur (p : ℕ) [Fact p.Prime] : ℕ → Degree.{u} p
  | 0 => Degree.start p
  | n+1 => (amitsur p n).next

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
