module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftEvaluation
public import Mathlib.FieldTheory.Finite.Basic

/-! Complete II.3.8.4.1. Residue coefficients and their local values on
an arbitrary characteristic-p ring, including the zero ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

variable {B : Type u} [CommRing B] {p : ℕ}

private def reductionScalar (hz : (p : B) = 0) : ZMod p →+ B :=
  ZMod.lift p ⟨Int.castAddHom B, by simpa using hz⟩

private theorem reductionScalar_int (hz : (p : B) = 0) (n : ℤ) :
    reductionScalar hz (n : ZMod p) = (n : B) :=
  ZMod.lift_coe _ _ n

/-- The coefficient homomorphism, with no nontriviality assumption. -/
public def modScalar (hz : (p : B) = 0) : ULift.{u+1} (ZMod p) →+* B :=
  RingHom.comp (f := ULift.ringEquiv.toRingHom) {
    __ := reductionScalar hz
    map_one' := by
      change reductionScalar hz 1 = 1
      simpa only [Int.cast_one] using reductionScalar_int hz 1
    map_mul' := by
      intro x y
      obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
      change reductionScalar hz _ = reductionScalar hz _ * reductionScalar hz _
      rw [← Int.cast_mul, reductionScalar_int, reductionScalar_int, reductionScalar_int, Int.cast_mul]
  }

/-- The identity quotient has the lifting property. -/
public theorem id_lifting (B : Type*) [CommRing B] : Lifting (RingHom.id B) where
  surj := Function.surjective_id
  radical := fun x h ↦ by
    rw [show x = 0 from RingHom.mem_ker.mp h]
    exact Ideal.zero_mem _
  exists_lift x h := ⟨x, h, rfl⟩

variable [Fact p.Prime]

/-- Uniqueness of a prime-field value at a prime of B. -/
public theorem scalar_unique (hz : (p : B) = 0) (x : PrimeSpectrum B) {b s t : B}
    {i j : ULift.{u+1} (ZMod p)} (hs : s ∉ x.asIdeal) (ht : t ∉ x.asIdeal)
    (hi : s * b = s * modScalar hz i) (hj : t * b = t * modScalar hz j) : i = j := by
  by_contra h
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map (modScalar hz)
  have he : (s * t) * modScalar hz (i - j) = 0 := by
    rw [map_sub, mul_sub, mul_comm s t, mul_assoc, ← hi, ← mul_assoc, mul_comm t s,
      mul_assoc s t b, hj, mul_assoc, sub_self]
  have hst : s * t = 0 := hu.mul_right_cancel (he.trans (zero_mul _).symm)
  exact x.isPrime.mul_notMem hs ht (hst.symm ▸ x.asIdeal.zero_mem)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
