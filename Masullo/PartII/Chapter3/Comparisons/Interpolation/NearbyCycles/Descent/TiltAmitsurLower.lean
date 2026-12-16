module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurStep

/-! Complete II.3.8.4.1. Overlap correction from the preceding
degree at a second positive power of the parameter. -/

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

private theorem order {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (d : R) (q k : ℕ) {x : S} (h : f (d^q) ^ (3*k) ∣ x) : f d ^ (3*(q*k)) ∣ x := by
  rwa [map_pow, ← pow_mul, Nat.mul_left_comm q 3 k] at h

/-- Uniform approximation by a specified system of boundaries and
splitting of those boundaries as differences of closed cochains
imply the overlap condition at all parameter powers. -/
public theorem Degree.ready [Fact p.Prime] (V : ∀ X, Submodule X.R (D.T.B X))
    (hs : ∀ {X Y Z W : Cover.{u} p} {i : Arrow X Y} {j : Arrow X Z}
      {l : Arrow Y W} {r : Arrow Z W} {a b : X.R}, Cube i j l r a b →
        ∀ c ∈ V W, ∃ u v, D.δ Y u = 0 ∧ D.δ Z v = 0 ∧ D.T.map l u - D.T.map r v = c)
    (he : ∀ (W : Cover.{u} p) (k : ℕ), 0 < k → ∀ e,
      algebraMap W.R (D.T.B W ⊗[W.R] W.S) W.d ^ (3*k) ∣ D.δ W e →
        Approx p (W.d^k) (V W) e) : D.Ready := by
  intro X Y Z W i j l r a b c q hq
  let : Algebra W.R (D.row W q hq).B := D.T.action W
  refine lower_of_approx (a := D.link l q hq) (b := D.link r q hq)
    (R := W.R) (d := W.d^q) (V := V W) rfl ?_ ?_
  · exact hs c
  intro k hk e h
  have hh := order (algebraMap W.R (D.T.B W ⊗[W.R] W.S)) W.d q k (x := D.δ W e) h
  have he' := he W _ (Nat.mul_pos hq hk) e hh
  rw [pow_mul] at he'
  exact he'

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
