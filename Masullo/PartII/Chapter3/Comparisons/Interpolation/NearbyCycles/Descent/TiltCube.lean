module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltUniversalCharts

/-! Complete II.3.8.4.1. Punctured arc covers and diagrams of two
ratio charts. The construction works before perfecting. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open TiltSpread

/-- A ring map with the required valuative lifting at the parameter. -/
public structure Cover (p : ℕ) where
  R : Type u
  S : Type u
  [baseRing : CommRing R]
  [coverRing : CommRing S]
  [action : Algebra R S]
  d : R
  char : (p : R) = 0
  lift : ArcUntilt.Covers d (algebraMap R S)

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

/-- Maps of punctured covers with a fixed parameter. -/
public structure Arrow (X Y : Cover.{u} p) where
  i : X.R →+* Y.R
  m : X.S →+* Y.S
  param : i X.d = Y.d
  comm : m.comp (algebraMap X.R X.S) = (algebraMap Y.R Y.S).comp i

/-- The three base change squares above the charts and their overlap.
The overlap square is specified using the left composite. -/
public structure Cube (i : Arrow X Y) (j : Arrow X Z) (l : Arrow Y W) (r : Arrow Z W)
    (a b : X.R) : Prop where
  model : ∃ x y, Model i.i j.i l.i r.i a b x y
  left : SpanSquare (algebraMap X.R X.S) i.i (algebraMap Y.R Y.S) i.m
  right : SpanSquare (algebraMap X.R X.S) j.i (algebraMap Z.R Z.S) j.m
  overlap : SpanSquare (algebraMap X.R X.S) (l.i.comp i.i) (algebraMap W.R W.S) (l.m.comp i.m)
  comm : l.m.comp i.m = r.m.comp j.m

variable {i : Arrow X Y} {j : Arrow X Z} {l : Arrow Y W} {r : Arrow Z W} {a b : X.R}

/-- Every cube gives exact charts on the cover rings. -/
public theorem Cube.top (c : Cube i j l r a b) : Charts i.m j.m l.m r.m := by
  obtain ⟨x, y, h⟩ := c.model
  exact (h.base c.left c.right c.overlap c.comm l.comm r.comm).charts

/-- A positive power gives exactly the same punctured valuations. -/
public theorem Cover.power (X : Cover.{u} p) {q : ℕ} (hq : 0 < q) :
    ArcUntilt.Covers (X.d^q) (algebraMap X.R X.S) := by
  intro V _ _ _ _ ρ hn hu
  rw [map_pow] at hn hu
  exact X.lift V ρ (fun h ↦ hn (by rw [h, zero_pow hq.ne'])) (fun h ↦ hu (h.pow _))

/-- Change of the parameter by a positive power. -/
@[expose] public def Cover.rescale (X : Cover.{u} p) (q : ℕ) (hq : 0 < q) : Cover.{u} p :=
  { X with d := X.d^q, lift := X.power hq }

/-- The residue characteristic on the upper ring. -/
public theorem Cover.charS (X : Cover.{u} p) : (p : X.S) = 0 := by
  rw [← map_natCast (algebraMap X.R X.S), X.char, map_zero]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
