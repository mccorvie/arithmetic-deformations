module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTerms

/-! Complete II.3.8.4.1. The chart theorem in every tensor
degree, including the overlap at a positive power of the parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

variable {i : Arrow X Y} {j : Arrow X Z} {l : Arrow Y W} {r : Arrow Z W} {a b : X.R}

/-- All coefficient maps commute on the overlap. -/
public theorem Terms.overlap (T : Terms.{u} p) (c : Cube i j l r a b) :
    (T.map l).comp (T.map i) = (T.map r).comp (T.map j) := by
  rw [T.comp, T.comp, c.trans]

/-- Each tensor term carries the full additive chart exactness.
The three squares are generated changes of coefficients. -/
public theorem Terms.charts (T : Terms.{u} p) (c : Cube i j l r a b) :
    Charts (T.map i) (T.map j) (T.map l) (T.map r) := by
  obtain ⟨x, y, m⟩ := c.model
  have h := T.base (i.trans l) c.overlap
  rw [← T.comp] at h
  exact (m.base (T.base i c.left) (T.base j c.right) h (T.overlap c)
    (T.scalar l) (T.scalar r)).charts

/-- The characteristic relation holds even for a degenerate term. -/
public theorem Terms.char (T : Terms.{u} p) (X : Cover.{u} p) : (p : T.B X) = 0 := by
  rw [← map_natCast (algebraMap X.R (T.B X)), X.char, map_zero]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
