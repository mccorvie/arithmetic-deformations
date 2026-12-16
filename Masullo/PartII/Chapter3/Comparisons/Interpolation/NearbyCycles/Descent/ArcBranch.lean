module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSystem

/-! Complete II.3.8.4.1. Arbitrary-characteristic local approximation.
The numerator is kept separate from the residual linear system,
since only the original numerator need encode a clopen. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
universe u



/-- A distinguished numerator and its scale on a pair of rings. -/
public structure Problem where
  R : Type u
  S : Type u
  [base : CommRing R]
  [target : CommRing S]
  f : R →+* S
  d : R
  z : S

attribute [local instance] Problem.base Problem.target

/-- A change of rings preserving the distinguished data. -/
public structure Step (X Y : Problem.{u}) where
  i : X.R →+* Y.R
  l : X.S →+* Y.S
  comm : l.comp X.f = Y.f.comp i
  scale : i X.d = Y.d
  value : l X.z = Y.z

variable {X Y Z : Problem.{u}}

/-- Compose two changes of rings. -/
@[expose] public def Step.comp (a : Step X Y) (b : Step Y Z) : Step X Z where
  i := b.i.comp a.i
  l := b.l.comp a.l
  comm := by
    rw [RingHom.comp_assoc, a.comm, ← RingHom.comp_assoc, b.comm, RingHom.comp_assoc]
  scale := by rw [RingHom.comp_apply, a.scale, b.scale]
  value := by rw [RingHom.comp_apply, a.value, b.value]

/-- Every comparison of a pair of coefficients can be decided
while staying in the given class of problems. -/
@[expose] public def Refines (P : Problem.{u} → Prop) : Prop :=
  ∀ X, P X → ∀ a b : X.R, ∃ (Y : Problem.{u}) (e : Step X Y),
    P Y ∧ (e.i a ∣ e.i b ∨ e.i b ∣ e.i a)

/-- One common denominator suffices for all column operations. -/
@[expose] public def Close (X : Problem.{u}) (y : X.S) : Prop :=
  ∃ x, X.f X.d ^ 6 ∣ X.f x - X.f X.d ^ 3 * y

/-- The same error bound survives passage to a chart. -/
public theorem Close.map {y : X.S} (h : Close X y) (e : Step X Y) :
    Close Y (e.l y) := by
  obtain ⟨x, hx⟩ := h
  have he (c : X.R) : e.l (X.f c) = Y.f (e.i c) := RingHom.congr_fun e.comm c
  have hu := map_dvd e.l hx
  rw [map_pow, map_sub, map_mul, map_pow, he, he, e.scale] at hu
  exact ⟨_, hu⟩

/-- At a fixed denominator one may add approximations. -/
public theorem Close.add {y w : X.S} (hy : Close X y) (hw : Close X w) :
    Close X (y + w) := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨b, hb⟩ := hw
  refine ⟨x+b, ?_⟩
  rw [map_add, mul_add, add_sub_add_comm]
  exact dvd_add hx hb


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
