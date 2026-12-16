module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMarkedAmitsur

/-! Complete II.3.8.4.1. Insertion maps for tensor powers with
right-to-left ordering of the tensor factors. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    {n : ℕ}

local notation "B" => A ⊗[R] S

/-- Each face skips exactly the indicated leg. -/
@[expose] public def OrderedFaces (l : Fin n → S →+* A)
    (H : Fin (n+1) → A →ₐ[R] B) : Prop :=
  ∀ i j, (H i).toRingHom.comp (l j) = consLeg R l (i.succAbove j)

/-- Inserting at the right end has index zero. All other insertions
act on the earlier tensor factors and fix the last factor. -/
@[expose] public def consFace (H : Fin n → A →ₐ[R] B) :
    Fin (n+1) → B →ₐ[R] (B ⊗[R] S) :=
  Fin.cons (α := fun _ ↦ B →ₐ[R] (B ⊗[R] S)) includeLeft
    (fun j ↦ Algebra.TensorProduct.map (H j) (AlgHom.id R S))

/-- Adding a factor respects the convention on face indices. -/
public theorem OrderedFaces.cons {l : Fin n → S →+* A} {H : Fin (n+1) → A →ₐ[R] B}
    (h : OrderedFaces l H) : OrderedFaces (consLeg R l) (consFace H) := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    rw [Fin.zero_succAbove, consFace, Fin.cons_zero]
    simp only [consLeg, Fin.cons_succ]
    rfl
  | succ i =>
    rw [consFace, Fin.cons_succ]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.succ_succAbove_zero]
      refine RingHom.ext fun y ↦ ?_
      change Algebra.TensorProduct.map (H i) (AlgHom.id R S) ((1 : A) ⊗ₜ[R] y) = _
      rw [map_tmul, map_one]
      rfl
    | succ j =>
      rw [Fin.succ_succAbove_succ]
      have hj : consLeg R l j.succ =
          (includeLeftRingHom : A →+* B).comp (l j) := by rw [consLeg, Fin.cons_succ]
      have hk : consLeg R (consLeg R l) (i.succAbove j).succ =
          (includeLeftRingHom : B →+* B ⊗[R] S).comp (consLeg R l (i.succAbove j)) := by
        rw [consLeg, Fin.cons_succ]
      rw [hj, hk, ← h i j]
      refine RingHom.ext fun y ↦ ?_
      change Algebra.TensorProduct.map (H i) (AlgHom.id R S) ((l j y) ⊗ₜ[R] (1 : S)) = _
      rw [map_tmul]
      rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
