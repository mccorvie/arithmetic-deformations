module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltDegree

/-! Complete II.3.8.4.1. Rows of the actual Amitsur differential
at every positive power of the parameter. -/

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

/-- The image of the differential gives the submodule of boundaries.
The exponent is kept outside the tensor products so no transport of
the terms is needed when we change precision. -/
@[expose] public def Degree.row (X : Cover.{u} p) (q : ℕ) (hq : 0 < q) : Row.{u} p where
  X := {
    R := X.R
    S := X.S
    A := D.T.B X ⊗[X.R] X.S
    d := X.d^q
    f := algebraMap X.R X.S
    U := LinearMap.range (D.δ X)
    char := X.char
    cover := X.power hq
    stable := by
      rintro _ ⟨z, rfl⟩ k
      exact ⟨z^p^k, D.power X z k⟩ }
  B := D.T.B X
  b := algebraMap X.R (D.T.B X) (X.d^q)
  δ := (D.δ X).toAddMonoidHom
  charB := D.T.char X
  linear := by
    intro y
    exact (congrArg (D.δ X) (Algebra.smul_def (X.d^q) y).symm).trans
      ((map_smul (D.δ X) _ _).trans (Algebra.smul_def (X.d^q) (D.δ X y)))
  power := D.power X
  image := fun _ ↦ Iff.rfl

/-- Every arrow induces a change of the row and its boundary module. -/
@[expose] public def Degree.link (i : Arrow X Y) (q : ℕ) (hq : 0 < q) :
    Link (D.row X q hq) (D.row Y q hq) where
  h := {
    i := i.i
    l := i.m
    g := D.T.next.map i
    param := show i.i (X.d^q) = Y.d^q by rw [map_pow, i.param]
    comm := RingHom.congr_fun i.comm
    scalar := RingHom.congr_fun (D.T.next.scalar i)
    image := by
      rintro _ ⟨z, rfl⟩
      exact ⟨D.T.map i z, D.natural i z⟩ }
  l := D.T.map i
  param := by
    have e := RingHom.congr_fun (D.T.scalar i) (X.d^q)
    rw [RingHom.comp_apply, RingHom.comp_apply, map_pow i.i, i.param] at e
    exact e
  natural := D.natural i

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
