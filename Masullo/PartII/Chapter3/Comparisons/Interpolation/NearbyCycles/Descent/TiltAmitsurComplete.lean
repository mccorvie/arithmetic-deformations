module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAdicLift

/-! Complete II.3.8.4.1. The completed Amitsur complex of
every perfect cover has positive cohomology annihilated by d. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

variable [Fact p.Prime]

/-- The uniform finite lifting argument applies to the Amitsur
differential in every positive degree. -/
public theorem amitsur_liftable (X : Cover.{u} p)
    (hR : Powers p X.R) (hS : Powers p X.S) (n : ℕ) :
    Liftable X.d ((amitsur p n).δ X) (step ((amitsur p n).δ X)) := by
  refine ⟨?_, (amitsur p n).closed X, ?_⟩
  · have h := amitsur_powers X hR hS n
    exact (Powers.tensor X.char hR (Powers.tensor X.char hR h hS) hS).reduced
  · intro z hz
    exact amitsur_perfect X hR hS n 1 Nat.one_pos z hz

/-- The positive cohomology of the termwise completed Amitsur
complex of a perfect cover is killed by the parameter. This holds
before inverting it, without requiring flat tensor powers. -/
public theorem amitsur_complete (X : Cover.{u} p)
    (hR : Powers p X.R) (hS : Powers p X.S) (n : ℕ)
    (z : AdicCompletion (Ideal.span {X.d}) ((amitsur p n).T.B X ⊗[X.R] X.S))
    (hz : AdicCompletion.map (Ideal.span {X.d}) (step ((amitsur p n).δ X)) z = 0) :
    ∃ y, AdicCompletion.map (Ideal.span {X.d}) ((amitsur p n).δ X) y = X.d • z :=
  (amitsur_liftable X hR hS n).complete z hz

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
