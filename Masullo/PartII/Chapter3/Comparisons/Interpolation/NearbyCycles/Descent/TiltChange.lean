module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCube

/-! Complete II.3.8.4.1. Existence of simultaneous changes along
both charts and their overlap. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

private def changed (X : Cover.{u} p) {A T : Type u} [CommRing A] [CommRing T]
    {i : X.R →+* A} {g : A →+* T} {m : X.S →+* T}
    (s : SpanSquare (algebraMap X.R X.S) i g m) : Cover.{u} p where
  R := A
  S := T
  action := g.toAlgebra
  d := i X.d
  char := by rw [← map_natCast i, X.char, map_zero]
  lift := s.cover X.lift

private theorem into_overlap {R S A T D W : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing T] [CommRing D] [CommRing W]
    {f : R →+* S} {i : R →+* A} {g : A →+* T} {m : S →+* T}
    {l : A →+* D} {k : D →+* W} {n : S →+* W} {q : R →+* D}
    (s : SpanSquare f i g m) (t : SpanSquare f q k n) (e : q = l.comp i) :
    ∃ a : T →+* W, a.comp g = k.comp l ∧ a.comp m = n := by
  apply s.extend
  rw [t.comm, e]
  rfl

/-- Above any two coefficients, choose the polynomial ratio charts
and take the ordinary tensor change of the cover on each of the three
rings. The maps into the overlap are determined on both factors. -/
public theorem cube (X : Cover.{u} p) (a b : X.R) :
    ∃ (Y Z W : Cover.{u} p) (i : Arrow X Y) (j : Arrow X Z) (l : Arrow Y W) (r : Arrow Z W),
      i.i b ∣ i.i a ∧ j.i a ∣ j.i b ∧ Cube i j l r a b := by
  obtain ⟨A, B, D, _, _, _, i, j, l, r, x, y, c⟩ := model a b
  obtain ⟨T, _, g, m, s⟩ := spanSquare (algebraMap X.R X.S) i
  obtain ⟨U, _, h, n, t⟩ := spanSquare (algebraMap X.R X.S) j
  obtain ⟨V, _, k, o, w⟩ := spanSquare (algebraMap X.R X.S) (l.comp i)
  obtain ⟨L, hL, hm⟩ := into_overlap (l := l) s w rfl
  obtain ⟨M, hM, hn⟩ := into_overlap t w c.comm
  let Y := changed X s
  let Z := changed X t
  let W := changed X w
  let I : Arrow X Y := ⟨i, m, rfl, s.comm⟩
  let J : Arrow X Z := ⟨j, n, rfl, t.comm⟩
  let P : Arrow Y W := ⟨l, L, rfl, hL⟩
  let Q : Arrow Z W := ⟨r, M, (RingHom.congr_fun c.comm X.d).symm, hM⟩
  have wo : SpanSquare (algebraMap X.R X.S) (l.comp i) k (L.comp m) := by rwa [hm]
  exact ⟨Y, Z, W, I, J, P, Q, ⟨x, c.left.eq⟩, ⟨y, c.right.eq⟩,
    ⟨⟨x, y, c⟩, s, t, wo, hm.trans hn.symm⟩⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
