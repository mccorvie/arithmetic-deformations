module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTensorSpan

/-! Complete II.3.8.4.1. The pushout property of every tensor
term under an arbitrary change of the ground ring. -/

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

private theorem extend {D : Type u} [CommRing D] (a : R' →+* D) (b : A ⊗[R] B →+* D)
    (h : b.comp (algebraMap R (A ⊗[R] B)) = a.comp i) :
    ∃ w : A' ⊗[R'] B' →+* D, w.comp (algebraMap R' (A' ⊗[R'] B')) = a ∧ w.comp F = b := by
  let u : A →+* A ⊗[R] B := includeLeftRingHom
  let v : B →+* A ⊗[R] B := includeRight.toRingHom
  obtain ⟨l, hl, hl'⟩ := s.extend D a (b.comp u) h
  have hv : v.comp (algebraMap R B) = algebraMap R (A ⊗[R] B) :=
    includeLeftRingHom_comp_algebraMap.symm
  obtain ⟨r, hr, hr'⟩ := t.extend D a (b.comp v) (by
    change b.comp (v.comp (algebraMap R B)) = _
    rw [hv, h])
  let := a.toAlgebra
  let L : A' →ₐ[R'] D := { l with commutes' := RingHom.congr_fun hl }
  let M : B' →ₐ[R'] D := { r with commutes' := RingHom.congr_fun hr }
  let w := productMap L M
  refine ⟨w.toRingHom, RingHom.ext fun x ↦ w.commutes x, ringHom_ext ?_ ?_⟩
  · refine RingHom.ext fun x ↦ ?_
    change w (F (x ⊗ₜ[R] (1 : B))) = _
    rw [mapRingHom_tmul, map_one, productMap_left_apply]
    exact RingHom.congr_fun hl' x
  · refine RingHom.ext fun y ↦ ?_
    change w (F ((1 : A) ⊗ₜ[R] y)) = _
    rw [mapRingHom_tmul, map_one, productMap_right_apply]
    exact RingHom.congr_fun hr' y

/-- Extending the scalars of a tensor term is again a generated
square. The gluing theorem can therefore be applied in all degrees. -/
public theorem SpanSquare.tensor :
    SpanSquare (algebraMap R (A ⊗[R] B)) i (algebraMap R' (A' ⊗[R'] B')) F :=
  ⟨⟨s.tensor_comm t, fun _ _ a b h ↦ extend s t a b h⟩, s.tensor_span t⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
