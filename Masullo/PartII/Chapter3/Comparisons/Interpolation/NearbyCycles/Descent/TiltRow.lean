module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCocycle

/-! Complete II.3.8.4.1. A differential together with its
source and target under changes of the ground ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

/-- The source term and differential realizing the boundary submodule
of a stage. Only linearity in the parameter is used for patching. -/
public structure Row (p : ℕ) where
  X : Stage.{u} p
  B : Type u
  [ring : CommRing B]
  b : B
  δ : B →+ X.A
  charB : (p : B) = 0
  linear : ∀ y, δ (b*y) = algebraMap X.R X.A X.d * δ y
  power : ∀ y (k : ℕ), δ (y ^ p^k) = δ y ^ p^k
  image : ∀ x, x ∈ X.U ↔ ∃ y, δ y = x

attribute [local instance] Row.ring

variable {p : ℕ} {X Y Z : Row.{u} p}

/-- A compatible change of terms before and after a differential. -/
public structure Link (X Y : Row.{u} p) where
  h : Change X.X Y.X
  l : X.B →+* Y.B
  param : l X.b = Y.b
  natural : ∀ x, Y.δ (l x) = h.g (X.δ x)

/-- Parameter in the target term. -/
@[expose] public def Row.a (X : Row.{u} p) : X.X.A := algebraMap X.X.R X.X.A X.X.d

/-- Parameter compatibility in the target term. -/
public theorem Link.map_a (u : Link X Y) : u.h.g X.a = Y.a := by
  rw [Row.a, u.h.scalar, u.h.param]
  rfl

/-- Linearity with respect to every parameter power. -/
public theorem Row.linear_pow (X : Row.{u} p) (n : ℕ) (v : X.B) :
    X.δ (X.b^n*v) = X.a^n*X.δ v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_assoc, X.linear, ih, pow_succ', mul_assoc]
    rfl

/-- A chosen primitive at a specified scale and loss. -/
@[expose] public def Solves (X : Row.{u} p) (z : X.X.A) (t q : ℕ) (x : X.B) : Prop :=
  X.a ^ (3*q) ∣ X.δ x - X.a ^ t * z ^ q

/-- Recover a primitive from the submodule congruence. -/
public theorem Row.witness (X : Row.{u} p) {z : X.X.A} {t q : ℕ}
    (h : X.a ^ t * z ^ q ∈ residual X.X.d X.X.U (3*q)) :
    ∃ x, Solves X z t q x := by
  obtain ⟨y, hy, h⟩ := mem_residual.mp h
  obtain ⟨x, rfl⟩ := (X.image _).mp hy
  exact ⟨x, h⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
