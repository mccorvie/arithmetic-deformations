module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltFaceSum

/-! Complete II.3.8.4.1. The algebraic differential is the alternating
sum of the maps omitting each of the ordered slots. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open scoped TensorProduct
open Algebra.TensorProduct

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action Terms.ring Terms.action

variable {p : ℕ} [Fact p.Prime] (X : Cover.{u} p)

/-- The cofaces of the tensor powers, beginning with the two inclusions. -/
@[expose] public def amitsurFace : (n : ℕ) → Fin (n+2) →
    (amitsur p n).T.B X →ₐ[X.R] ((amitsur p n).T.B X ⊗[X.R] X.S)
  | 0 => Fin.cons (α := fun _ ↦ X.S →ₐ[X.R] (X.S ⊗[X.R] X.S))
      includeLeft (fun _ ↦ includeRight)
  | n+1 => consFace (amitsurFace n)

/-- Characterization of each insertion on every factor. -/
public theorem amitsur_ordered (n : ℕ) :
    OrderedFaces (amitsurLeg X n) (amitsurFace X n) := by
  induction n with
  | zero =>
    intro i j
    obtain rfl : j = 0 := Fin.eq_zero j
    cases i using Fin.cases with
    | zero =>
      rw [Fin.zero_succAbove, consLeg, Fin.cons_succ]
      rfl
    | succ i =>
      rw [Fin.succ_succAbove_zero, amitsurFace, Fin.cons_succ]
      rfl
  | succ n ih => exact ih.cons

/-- Identification including the signs of all the cofaces. -/
public theorem amitsur_sum (n : ℕ) :
    faceSum (amitsurFace X n) = (amitsur p n).δ X := by
  induction n with
  | zero =>
    rw [faceSum, Fin.sum_univ_succ, Fin.sum_univ_one, Fin.val_zero, Fin.val_succ,
      Fin.val_zero, pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg]
    rfl
  | succ n ih =>
    exact (faceSum_cons (amitsurFace X n)).trans (congrArg step ih)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
