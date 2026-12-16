module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltDifferential

/-! Complete II.3.8.4.1. Powers of Frobenius commute with the
alternating differential, including in degenerate tensor terms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open LinearMap
open Algebra.TensorProduct (includeLeft includeRight tmul_pow)

variable {R B S : Type u} [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S]

variable {p : ℕ} [hp : Fact p.Prime]

private theorem char_tensor (h : (p : R) = 0) : (p : B ⊗[R] S) = 0 := by
  rw [← map_natCast (algebraMap R (B ⊗[R] S)), h, map_zero]

include hp in
private theorem pow_sub {A : Type u} [CommRing A] (h : (p : A) = 0) (a b : A) (k : ℕ) :
    (a-b)^p^k = a^p^k - b^p^k := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  let : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
  exact sub_pow_char_pow _ _ _

include hp in
private theorem pow_additive {A : Type u} [CommRing A] (h : (p : A) = 0) (a b : A) (k : ℕ) :
    (a+b)^p^k = a^p^k + b^p^k := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  let : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
  exact add_pow_char_pow _ _ _ _

include hp in
/-- Power identity at the start of the recursion. -/
public theorem first_power (h : (p : R) = 0) (z : S) (k : ℕ) :
    first R S (z ^ p^k) = first R S z ^ p^k := by
  rw [first_apply, first_apply, pow_sub (char_tensor h), tmul_pow, tmul_pow,
    one_pow]

include hp in
private theorem rTensor_power (h : (p : R) = 0) (δ : B →ₗ[R] B ⊗[R] S)
    (hδ : ∀ x (k : ℕ), δ (x ^ p^k) = δ x ^ p^k) (z : B ⊗[R] S) (k : ℕ) :
    rTensor S δ (z ^ p^k) = rTensor S δ z ^ p^k := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [tmul_pow, rTensor_tmul, rTensor_tmul, tmul_pow, hδ]
  | add x y hx hy =>
    rw [pow_additive (char_tensor h), map_add, map_add, pow_additive (char_tensor h), hx, hy]

include hp in
/-- Power identity in the next term. -/
public theorem step_power (h : (p : R) = 0) (δ : B →ₗ[R] B ⊗[R] S)
    (hδ : ∀ x (k : ℕ), δ (x ^ p^k) = δ x ^ p^k) (z : B ⊗[R] S) (k : ℕ) :
    step δ (z ^ p^k) = step δ z ^ p^k := by
  rw [step_apply, step_apply, pow_sub (char_tensor h), tmul_pow, one_pow, rTensor_power h δ hδ]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
