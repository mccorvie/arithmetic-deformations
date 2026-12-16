module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MvPolynomial.Eval

/-! Complete I.3.5.7, p. 112. Change of coefficients of an averaging
functional on a polynomial presentation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {A B ι : Type} [CommRing A] [CommRing B] (a : A →+* B)
local notation "P(" L ")" => MvPolynomial ι L

theorem extend_functional (l : P(A) →ₗ[A] A) :
    ∃ L : P(B) →ₗ[B] B, ∀ x, L (MvPolynomial.map a x) = a (l x) := by
  let b := basisMonomials ι B
  let f (s : ι →₀ ℕ) := a (l (monomial s 1))
  let L := b.constr B f
  have hL (s : ι →₀ ℕ) : L (monomial s 1) = f s := by
    have h := b.constr_basis B f s
    rw [show b s = monomial s 1 from congrFun (coe_basisMonomials ι B) s] at h
    exact h
  refine ⟨L,fun x => ?_⟩
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | monomial s r =>
    rw [show monomial s r = r • monomial s 1 by rw [smul_monomial,smul_eq_mul,mul_one],
      map_smul l,smul_eq_mul,map_mul a]
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_C,map_monomial,map_one]
    rw [← MvPolynomial.algebraMap_eq,← Algebra.smul_def,map_smul,hL,smul_eq_mul]

theorem kills_extended (K : Ideal P(A)) (l : P(A) →ₗ[A] A) (L : P(B) →ₗ[B] B)
    (hL : ∀ x, L (MvPolynomial.map a x) = a (l x))
    (hk : ∀ x ∈ K, l x = 0) (y : P(B)) (hy : y ∈ K.map (MvPolynomial.map a)) :
    L y = 0 := by
  change y ∈ Ideal.span (MvPolynomial.map a '' (K : Set P(A))) at hy
  have aux (y) (hy : y ∈ Ideal.span (MvPolynomial.map a '' (K : Set P(A)))) (z : P(B)) :
      L (z*y) = 0 := by
    induction hy using Submodule.span_induction generalizing z with
    | zero => rw [mul_zero,map_zero]
    | add x y _ _ h k => rw [mul_add,map_add,h,k,add_zero]
    | smul r x _ h => rw [smul_eq_mul, ← mul_assoc]; exact h _
    | mem x hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      induction z using MvPolynomial.induction_on' with
      | add y z h k => rw [add_mul,map_add,h,k,add_zero]
      | monomial s r =>
        have he : monomial s r = r • MvPolynomial.map a (monomial s 1) := by
          rw [map_monomial,map_one,smul_monomial,smul_eq_mul,mul_one]
        rw [he,smul_mul_assoc,← map_mul,map_smul,hL,hk _ (K.mul_mem_left _ hx),map_zero,smul_zero]
  simpa only [one_mul] using aux y hy 1

end Masullo.ADII.Scholze.TaylorCrystal.Relative
