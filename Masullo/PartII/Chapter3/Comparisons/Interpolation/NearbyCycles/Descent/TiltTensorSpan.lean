module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltEqualizer
public import Mathlib.RingTheory.TensorProduct.Maps

/-! Complete II.3.8.4.1. Changing both factors in an ordinary
tensor product along the same change of scalars. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct

variable {R A B R' A' B' : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing R'] [CommRing A'] [CommRing B'] [Algebra R A] [Algebra R B]
    [Algebra R' A'] [Algebra R' B']
    {i : R →+* R'} {m : A →+* A'} {n : B →+* B'}
    (s : SpanSquare (algebraMap R A) i (algebraMap R' A') m)
    (t : SpanSquare (algebraMap R B) i (algebraMap R' B') n)

local notation "F" => mapRingHom i m n s.comm t.comm

/-- Tensoring two generated squares gives a map over the same
homomorphism of base rings. -/
public theorem SpanSquare.tensor_comm :
    (F).comp (algebraMap R (A ⊗[R] B)) = (algebraMap R' (A' ⊗[R'] B')).comp i := by
  refine RingHom.ext fun r ↦ ?_
  change F ((algebraMap R A r) ⊗ₜ[R] (1 : B)) = (algebraMap R' A' (i r)) ⊗ₜ[R'] (1 : B')
  rw [mapRingHom_tmul, map_one, show m (algebraMap R A r) = algebraMap R' A' (i r)
    from RingHom.congr_fun s.comm r]

/-- Generation of the tensor term uses only generation for the
individual factors, and works without flatness. -/
public theorem SpanSquare.tensor_span (P : A' ⊗[R'] B' → Prop)
    (hm : ∀ z r, P (F z * algebraMap R' (A' ⊗[R'] B') r))
    (ha : ∀ z w, P z → P w → P (z+w)) (x : A' ⊗[R'] B') : P x := by
  induction x using TensorProduct.inductionOn with
  | add z w hz hw => exact ha _ _ hz hw
  | tmul a' b' =>
    refine s.span (fun a ↦ P (a ⊗ₜ[R'] b')) ?_ ?_ a'
    · intro a r
      refine t.span (fun b ↦ P ((m a * algebraMap R' A' r) ⊗ₜ[R'] b)) ?_ ?_ b'
      · intro b q
        have h := hm (a ⊗ₜ[R] b) (r*q)
        rw [mapRingHom_tmul, mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def,
          mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def, Algebra.smul_def, mul_comm _ (m a), mul_comm _ (n b)] at h
        exact h
      · intro u v hu hv
        rw [TensorProduct.tmul_add]
        exact ha _ _ hu hv
    · intro u v hu hv
      rw [TensorProduct.add_tmul]
      exact ha _ _ hu hv

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
