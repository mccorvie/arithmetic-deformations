module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurRow

/-! Complete II.3.8.4.1. One induction step for the Amitsur
approximation, conditional only on overlap correction. -/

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

/-- The overlap condition for the given differential, at every
positive power, on the actual cubes of covers. -/
@[expose] public def Degree.Ready : Prop :=
  ∀ {X Y Z W : Cover.{u} p} {i : Arrow X Y} {j : Arrow X Z} {l : Arrow Y W} {r : Arrow Z W}
    {a b : X.R}, Cube i j l r a b → ∀ (q : ℕ) (hq : 0 < q),
      Lower (D.link l q hq) (D.link r q hq)

/-- The class consists of all changes of coefficients and precision
in the same degree. -/
@[expose] public def Degree.InClass (V : Row.{u} p) : Prop :=
  ∃ (X : Cover.{u} p) (q : ℕ) (hq : 0 < q), D.row X q hq = V

/-- The generated squares and the overlap correction suffice for
the binary patching hypothesis. -/
public theorem Degree.admits (h : D.Ready) : Admits D.InClass := by
  rintro _ ⟨X, q, hq, rfl⟩ a b
  obtain ⟨Y, Z, W, i, j, l, r, hi, hj, c⟩ := cube X b a
  refine ⟨_, _, _, D.link i q hq, D.link j q hq, D.link l q hq, D.link r q hq,
    ⟨Y, q, hq, rfl⟩, ⟨Z, q, hq, rfl⟩, hi, hj, ?_⟩
  exact ⟨D.T.charts c, (D.T.next.charts c).joint, RingHom.congr_fun (D.T.next.overlap c),
    h c q hq⟩

/-- Every cochain closed modulo the prescribed power is approximated
by boundaries at arbitrary Frobenius precision. -/
@[expose] public def Degree.Estimate : Prop :=
  ∀ (X : Cover.{u} p) (q : ℕ), 0 < q → ∀ z : D.T.B X ⊗[X.R] X.S,
    algebraMap X.R ((D.T.B X ⊗[X.R] X.S) ⊗[X.R] X.S) X.d ^ (3*q) ∣ step (D.δ X) z →
      Approx p (X.d^q) (LinearMap.range (D.δ X)) z

/-- In the recursive differential the cocycle itself is the required
tensor witness. -/
public theorem Degree.estimate [Fact p.Prime] (h : D.Ready) : D.Estimate := by
  intro X q hq z hz
  let : Module (D.row X q hq).X.R (D.row X q hq).B :=
    inferInstanceAs (Module X.R (D.T.B X))
  refine (D.admits h).approx (X := D.row X q hq) (z := z) ⟨X, q, hq, rfl⟩
    (D.δ X) (fun _ ↦ rfl) ?_
  have e : (D.row X q hq).X.f.toAlgebra = X.action := Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [e]
  refine ⟨z, ?_⟩
  change algebraMap X.R ((D.T.B X ⊗[X.R] X.S) ⊗[X.R] X.S) (X.d^q) ^ 3 ∣ step (D.δ X) z
  rw [Nat.mul_comm 3 q, pow_mul] at hz
  rw [map_pow]
  exact hz

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
