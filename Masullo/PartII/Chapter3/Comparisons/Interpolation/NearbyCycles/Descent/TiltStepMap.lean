module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltStepPower

/-! Complete II.3.8.4.1. Naturality of the differential along
changes of both rings of a cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

/-- The induced map on a pure tensor. -/
public theorem Terms.map_tmul (T : Terms.{u} p) (i : Arrow X Y) (z : T.B X) (s : X.S) :
    T.next.map i (z ⊗ₜ[X.R] s) = T.map i z ⊗ₜ[Y.R] i.m s :=
  mapRingHom_tmul i.i (T.map i) i.m (T.scalar i) i.comm z s

/-- Naturality of the initial alternating difference. -/
public theorem first_natural (i : Arrow X Y) (z : X.S) :
    first Y.R Y.S (i.m z) = (Terms.start p).next.map i (first X.R X.S z) := by
  erw [first_apply, first_apply, map_sub]
  have e (x y : X.S) : (Terms.start p).next.map i (x ⊗ₜ[X.R] y) =
      i.m x ⊗ₜ[Y.R] i.m y := (Terms.start p).map_tmul i x y
  erw [e, e, map_one]
  rfl

private theorem tensor_natural (T : Terms.{u} p) (i : Arrow X Y)
    (δ : T.B X →ₗ[X.R] T.B X ⊗[X.R] X.S)
    (ε : T.B Y →ₗ[Y.R] T.B Y ⊗[Y.R] Y.S)
    (h : ∀ x, ε (T.map i x) = T.next.map i (δ x)) (z : T.B X ⊗[X.R] X.S) :
    LinearMap.rTensor Y.S ε (T.next.map i z) =
      T.next.next.map i (LinearMap.rTensor X.S δ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    erw [T.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h]
    exact (T.next.map_tmul i (δ x) y).symm
  | add x y hx hy =>
    erw [map_add, map_add, map_add, map_add, hx, hy]
    rfl

/-- Naturality propagates to the next term. -/
public theorem step_natural (T : Terms.{u} p) (i : Arrow X Y)
    (δ : T.B X →ₗ[X.R] T.B X ⊗[X.R] X.S)
    (ε : T.B Y →ₗ[Y.R] T.B Y ⊗[Y.R] Y.S)
    (h : ∀ x, ε (T.map i x) = T.next.map i (δ x)) (z : T.B X ⊗[X.R] X.S) :
    step ε (T.next.map i z) = T.next.next.map i (step δ z) := by
  erw [step_apply, step_apply, map_sub, tensor_natural T i δ ε h]
  have e := T.next.map_tmul i z 1
  erw [map_one] at e
  erw [e]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
