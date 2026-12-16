module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTransfer

/-! Complete II.3.8.4.1. Data for eliminating linear relations
while allowing simultaneous change of all three rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


/-- One stage of the approximation problem. The base R and its cover
S control the coefficients. The numerator lives in A and the desired
submodule U is typically the image of the preceding differential. -/
public structure Stage (p : ℕ) where
  R : Type u
  S : Type u
  A : Type u
  [baseRing : CommRing R]
  [coverRing : CommRing S]
  [termRing : CommRing A]
  [action : Algebra R A]
  d : R
  f : R →+* S
  U : Submodule R A
  char : (p : R) = 0
  cover : ArcUntilt.Covers d f
  stable : Stable p U

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

variable {p : ℕ} {X Y Z : Stage.{u} p}

/-- A specialization keeps the parameter, the square of covering
algebras, scalar multiplication, and the image of the differential. -/
public structure Change (X Y : Stage.{u} p) where
  i : X.R →+* Y.R
  l : X.S →+* Y.S
  g : X.A →+* Y.A
  param : i X.d = Y.d
  comm : ∀ a, l (X.f a) = Y.f (i a)
  scalar : ∀ a, g (algebraMap X.R X.A a) = algebraMap Y.R Y.A (i a)
  image : ∀ x ∈ X.U, g x ∈ Y.U

/-- The term algebra also has p = 0, including a possible zero ring. -/
public theorem Stage.charA (X : Stage.{u} p) : (p : X.A) = 0 := by
  rw [← map_natCast (algebraMap X.R X.A), X.char, map_zero]

/-- Identity change of data. -/
@[expose] public def Change.refl (X : Stage.{u} p) : Change X X where
  i := RingHom.id _
  l := RingHom.id _
  g := RingHom.id _
  param := rfl
  comm _ := rfl
  scalar _ := rfl
  image _ hx := hx

/-- Composition of changes of data. -/
@[expose] public def Change.trans (h : Change X Y) (k : Change Y Z) : Change X Z where
  i := k.i.comp h.i
  l := k.l.comp h.l
  g := k.g.comp h.g
  param := by rw [RingHom.comp_apply, h.param, k.param]
  comm a := by rw [RingHom.comp_apply, h.comm, k.comm]; rfl
  scalar a := by rw [RingHom.comp_apply, h.scalar, k.scalar]; rfl
  image _ hx := k.image _ (h.image _ hx)

/-- The unscaled finite congruence persists across a change. -/
public theorem Change.map (h : Change X Y) {n : ℕ} {x : X.A}
    (hx : x ∈ residual X.d X.U n) : h.g x ∈ residual Y.d Y.U n := by
  obtain ⟨y, hy, hv⟩ := mem_residual.mp hx
  have hw := map_dvd h.g hv
  rw [map_pow, h.scalar, h.param, map_sub] at hw
  exact mem_residual.mpr ⟨_, h.image _ hy, hw⟩

/-- Failure can be detected on a specialization where either of two
chosen elements divides the other. This is the only gluing condition
needed for elimination. -/
@[expose] public def Detects (P : Stage.{u} p → Prop) : Prop :=
  ∀ (X : Stage.{u} p), P X → ∀ z : X.A, ¬ Approx p X.d X.U z → ∀ a b : X.R,
    ∃ (Y : Stage.{u} p) (h : Change X Y), P Y ∧ ¬ Approx p Y.d Y.U (h.g z) ∧
      (h.i a ∣ h.i b ∨ h.i b ∣ h.i a)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
