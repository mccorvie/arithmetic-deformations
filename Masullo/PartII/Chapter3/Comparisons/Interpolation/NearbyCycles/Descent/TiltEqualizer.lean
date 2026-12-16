module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAugment

/-! Complete II.3.8.4.1. The first degree of the Amitsur
approximation, with arbitrary control of loss and precision. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open scoped TensorProduct
attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action Row.ring
attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

variable [hp : Fact p.Prime]

include hp in
/-- An element with equal projections modulo the cube of the
parameter comes from the base up to arbitrarily small fractional
parameter loss after Frobenius. -/
public theorem Cover.equalizer (X : Cover.{u} p) (z : X.S)
    (hz : algebraMap X.R (X.S ⊗[X.R] X.S) X.d ^ 3 ∣
      z ⊗ₜ[X.R] (1 : X.S) - (1 : X.S) ⊗ₜ[X.R] z) :
    Approx p X.d (LinearMap.range (Algebra.linearMap X.R X.S)) z := by
  let : Module X.aug.X.R X.aug.B := inferInstanceAs (Module X.R X.R)
  refine admits_aug.approx (X := X.aug) (z := z) ⟨X, rfl⟩
    (Algebra.linearMap X.R X.S) (fun _ ↦ rfl) ?_
  have e : X.aug.X.f.toAlgebra = X.action := Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [e]
  let v : X.R ⊗[X.R] X.S := (1 : X.R) ⊗ₜ[X.R] z
  refine ⟨v, ?_⟩
  change algebraMap X.R (X.S ⊗[X.R] X.S) X.d ^ 3 ∣
    z ⊗ₜ[X.R] (1 : X.S) -
      LinearMap.rTensor X.S (Algebra.linearMap X.R X.S) ((1 : X.R) ⊗ₜ[X.R] z)
  rwa [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]

include hp in
/-- The same approximation with precision scaled by any positive q.
This is the preceding-degree input at a binary overlap. -/
public theorem Cover.equalizer_pow (X : Cover.{u} p) {q : ℕ} (hq : 0 < q) (z : X.S)
    (hz : algebraMap X.R (X.S ⊗[X.R] X.S) X.d ^ (3*q) ∣
      z ⊗ₜ[X.R] (1 : X.S) - (1 : X.S) ⊗ₜ[X.R] z) :
    Approx p (X.d^q) (LinearMap.range (Algebra.linearMap X.R X.S)) z := by
  apply (X.rescale q hq).equalizer z
  change algebraMap X.R (X.S ⊗[X.R] X.S) (X.d^q) ^ 3 ∣
    z ⊗ₜ[X.R] (1 : X.S) - (1 : X.S) ⊗ₜ[X.R] z
  rw [Nat.mul_comm 3 q, pow_mul] at hz
  rw [map_pow]
  exact hz

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
