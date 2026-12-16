module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsur

/-! Complete II.3.8.4.1. An explicit primitive, measured in the
original parameter, in every positive Amitsur degree. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action Row.ring
variable (D : Degree.{u} p) {q : ℕ}

variable {D} in
/-- The estimate gives a primitive at a chosen loss bound K in the
original parameter d, uniformly in the input precision 3q. -/
public theorem Degree.Estimate.primitive (h : D.Estimate)
    (X : Cover.{u} p) (q : ℕ) (hq : 0 < q) (z : D.T.B X ⊗[X.R] X.S)
    (hz : algebraMap X.R ((D.T.B X ⊗[X.R] X.S) ⊗[X.R] X.S) X.d ^ (3*q) ∣ step (D.δ X) z)
    (K : ℕ) :
    ∃ (k t : ℕ) (y : D.T.B X), t*K < p^k ∧
      algebraMap X.R (D.T.B X ⊗[X.R] X.S) X.d ^ (3*q*p^k) ∣
        D.δ X y - algebraMap X.R (D.T.B X ⊗[X.R] X.S) X.d ^ t * z ^ p^k := by
  obtain ⟨k, s, hs, ha⟩ := h X q hq z hz (q*K)
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := mem_residual.mp ha
  refine ⟨k, q*s, y, ?_, ?_⟩
  · rwa [Nat.mul_comm q s, Nat.mul_assoc]
  rw [map_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc, Nat.mul_comm q 3] at hy
  exact hy

/-- Given an Amitsur cochain z in degree n+1 with δz divisible by
d^(3q), a Frobenius power of z multiplied by d^t is the boundary of a
cochain y in degree n modulo d^(3q p^k), with tK strictly below p^k.
This uses only the valuative condition on the original ring map. -/
public theorem amitsur_primitive (p : ℕ) [Fact p.Prime] (n : ℕ)
    (X : Cover.{u} p) (q : ℕ) (hq : 0 < q)
    (z : (amitsur p n).T.B X ⊗[X.R] X.S)
    (hz : algebraMap X.R (((amitsur p n).T.B X ⊗[X.R] X.S) ⊗[X.R] X.S) X.d ^ (3*q) ∣
      step ((amitsur p n).δ X) z) (K : ℕ) :
    ∃ (k t : ℕ) (y : (amitsur p n).T.B X), t*K < p^k ∧
      algebraMap X.R ((amitsur p n).T.B X ⊗[X.R] X.S) X.d ^ (3*q*p^k) ∣
        (amitsur p n).δ X y -
          algebraMap X.R ((amitsur p n).T.B X ⊗[X.R] X.S) X.d ^ t * z ^ p^k :=
  (amitsur_estimate p n).primitive X q hq z hz K

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
