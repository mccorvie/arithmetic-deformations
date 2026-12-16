module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltUnscale

/-! Complete II.3.8.4.1. Uniform descent modulo any precision
in the ordinary tensor complex of a perfect cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

variable [Fact p.Prime]

/-- All ordinary tensor powers of a perfect algebra over a perfect
ring have invertible Frobenius. -/
public theorem amitsur_powers (X : Cover.{u} p) (hR : Powers p X.R) (hS : Powers p X.S)
    (n : ℕ) : Powers p ((amitsur p n).T.B X) := by
  induction n with
  | zero => exact hS
  | succ n ih => exact Powers.tensor X.char hR ih hS

/-- Uniform estimate for perfect rings. A degree n+1 cocycle modulo
d^(3q) becomes a boundary modulo that same ideal after multiplication
by d, with no dependence of this multiplier on n or q. -/
public theorem amitsur_perfect (X : Cover.{u} p)
    (hR : Powers p X.R) (hS : Powers p X.S) (n q : ℕ) (hq : 0 < q)
    (z : (amitsur p n).T.B X ⊗[X.R] X.S)
    (hz : algebraMap X.R (((amitsur p n).T.B X ⊗[X.R] X.S) ⊗[X.R] X.S) X.d ^ (3*q) ∣
      step ((amitsur p n).δ X) z) :
    ∃ y, algebraMap X.R ((amitsur p n).T.B X ⊗[X.R] X.S) X.d ^ (3*q) ∣
      (amitsur p n).δ X y - algebraMap X.R ((amitsur p n).T.B X ⊗[X.R] X.S) X.d * z := by
  have h := amitsur_powers X hR hS n
  exact h.unscale (Powers.tensor X.char hR h hS) ((amitsur p n).δ X)
    ((amitsur p n).power X) X.d (3*q) z (amitsur_primitive p n X q hq z hz 1)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
