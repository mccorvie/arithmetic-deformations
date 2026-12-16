module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltNumerators
public import TauCeti.RingTheory.AdicCompletion.Extended

/-! Complete II.3.8.4.1. Coordinates on reductions of marked powers
via completion at the extended ideal. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open AdicCompletion

variable {R A B D E : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra R B] {I : Ideal R}

local notation "C(" X ")" => AdicCompletion (Ideal.map (algebraMap R X) I) X
local notation "j(" X ")" => algebraMap X C(X)

/-- Read the module completion as the reduction ring of the power. -/
@[expose] public def coordinates (i : D ≃+* C(A)) : AdicCompletion I A ≃+ D :=
  (mapAlgebraMapLinearEquiv I A A).toAddEquiv.trans i.symm.toAddEquiv

/-- Multiplication by an element of the base is respected under the
chosen identification of the two completions. -/
public theorem coordinates_smul (i : D ≃+* C(A)) (d : R) (r : D)
    (hr : i r = j(A) (algebraMap R A d)) (n : ℕ) (m : AdicCompletion I A) :
    coordinates i (d^n • m) = r^n * coordinates i m := by
  apply i.injective
  have hx (z : AdicCompletion I A) :
      i (coordinates i z) = mapAlgebraMapLinearEquiv I A A z := i.apply_symm_apply _
  rw [hx, map_smul, map_mul, map_pow, hr, hx, Algebra.smul_def, map_pow,
    IsScalarTower.algebraMap_apply R A C(A) d]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
