module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCongruence
public import Mathlib.RingTheory.TensorProduct.Maps

/-! Complete II.3.8.4.1. Replacing all test pairs by the two maps
into the ordinary algebraic tensor square. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
universe u

open TiltPair
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {y : S}

open scoped TensorProduct

/-- The two images of z agree to arbitrary precision in the *ordinary*
tensor square. No completed tensor product or perfectness of it is needed. -/
@[expose] public def TensorMatch {R S : Type u} [CommRing R] [CommRing S]
    (d : R) (f : R →+* S) (z : S) : Prop :=
  letI := f.toAlgebra
  ∀ n : ℕ, algebraMap R (S ⊗[R] S) d ^ n ∣ z ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] z

/-- The tensor-square test implies agreement at arbitrary finite
precision after every change of ring. -/
public theorem tensor_powers (h : TensorMatch d f y) {D : Type u} [CommRing D]
    (a b : S →+* D) (he : a.comp f = b.comp f) (n : ℕ) :
    a (f d) ^ n ∣ a y - b y := by
  let := f.toAlgebra
  let := (a.comp f).toAlgebra
  let l : S →ₐ[R] D := { a with commutes' := fun _ ↦ rfl }
  let r : S →ₐ[R] D := { b with commutes' := fun x ↦ RingHom.congr_fun he.symm x }
  let j := Algebra.TensorProduct.productMap l r
  have hm := map_dvd j (h n)
  rw [map_pow, AlgHom.commutes, map_sub] at hm
  simp only [j, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul] at hm
  exact hm

/-- The infinitesimal criterion is exactly the tensor criterion for
the parameter times the numerator. -/
public theorem tensor_iff : Infinitesimal d f y ↔ TensorMatch d f (f d * y) := by
  constructor
  · intro h
    let := f.toAlgebra
    let l : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
    let r : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
    have he : l.toRingHom.comp f = r.toRingHom.comp f :=
      RingHom.ext fun x ↦ (l.commutes x).trans (r.commutes x).symm
    intro n
    have hm := powers h l.toRingHom r.toRingHom he n
    rw [show l.toRingHom (f d) = algebraMap R (S ⊗[R] S) d from l.commutes d] at hm
    exact hm
  · intro h D _ a b he hd
    obtain ⟨n, hn⟩ := hd
    have hm := tensor_powers h a b he n
    rw [hn, zero_dvd_iff, sub_eq_zero] at hm
    exact hm

/-- In characteristic p the agreement of a Laurent numerator reduces to
a single tensor difference lying in the intersection of all powers. -/
public theorem match_tensor [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p] :
    Matches p d f y ↔ TensorMatch d f (f d * y) :=
  matches_iff.trans tensor_iff


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
