module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltChange

/-! Complete II.3.8.4.1. The augmentation of the Amitsur complex
as a patchable family of rows. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open TiltSpread
attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

/-- The differential from the base to the first tensor factor. -/
@[expose] public def Cover.aug (X : Cover.{u} p) : Row.{u} p where
  X := {
    R := X.R
    S := X.S
    A := X.S
    d := X.d
    f := algebraMap X.R X.S
    U := LinearMap.range (Algebra.linearMap X.R X.S)
    char := X.char
    cover := X.lift
    stable := by
      rintro _ ⟨z, rfl⟩ k
      exact ⟨z^p^k, map_pow (algebraMap X.R X.S) _ _⟩ }
  B := X.R
  b := X.d
  δ := (algebraMap X.R X.S).toAddMonoidHom
  charB := X.char
  linear := fun z ↦ map_mul (algebraMap X.R X.S) _ z
  power := fun z k ↦ map_pow (algebraMap X.R X.S) z (p^k)
  image := fun _ ↦ Iff.rfl

/-- The pair of maps in a square acts on the augmentation. -/
@[expose] public def Arrow.aug (i : Arrow X Y) : Link X.aug Y.aug where
  h := {
    i := i.i
    l := i.m
    g := i.m
    param := i.param
    comm := RingHom.congr_fun i.comm
    scalar := RingHom.congr_fun i.comm
    image := by
      rintro _ ⟨z, rfl⟩
      exact ⟨i.i z, (RingHom.congr_fun i.comm z).symm⟩ }
  l := i.i
  param := i.param
  natural := fun z ↦ (RingHom.congr_fun i.comm z).symm

variable [hp : Fact p.Prime]

include hp in
/-- No lower cochain degree is required to glue the augmentation. -/
public theorem Cube.aug {i : Arrow X Y} {j : Arrow X Z} {l : Arrow Y W} {r : Arrow Z W}
    {a b : X.R} (h : Cube i j l r a b) : Patch i.aug j.aug l.aug r.aug := by
  obtain ⟨x, y, c⟩ := h.model
  exact ⟨c.charts, h.top.joint, RingHom.congr_fun h.comm,
    lower_of_cover (algebraMap W.R W.S) W.lift rfl (fun _ ↦ rfl)⟩

include hp in
/-- The class of all augmentations admits the patches used in
elimination, uniformly in the cover and the chosen coefficients. -/
public theorem admits_aug : Admits (fun T : Row.{u} p ↦ ∃ X : Cover.{u} p, X.aug = T) := by
  rintro _ ⟨X, rfl⟩ a b
  obtain ⟨Y, Z, W, i, j, l, r, hi, hj, c⟩ := cube X b a
  exact ⟨_, _, _, i.aug, j.aug, l.aug, r.aug, ⟨Y, rfl⟩, ⟨Z, rfl⟩, hi, hj, c.aug⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
