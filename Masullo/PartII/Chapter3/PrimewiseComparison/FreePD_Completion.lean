module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Masullo.PartII.Chapter3.PrimewiseComparison.FreePD_Imports

/-! Coefficientwise tests at finite precision for the polynomial comparison in
Theorem II.3.7.1.2, pp. 203–204. The coefficient ring can have a nonzero kernel
in its completion. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open MvPolynomial

universe u

section Completion

variable (p : ℕ) {A B W : Type u} [CommRing A] [CommRing B]

local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "k" R:arg => algebraMap R (hat R)
local notation:max "π" R:arg => Ideal.Quotient.mk (pI R)

private theorem completion_dvd_pow (n : ℕ) (x : A) :
    (p : hat A) ^ n ∣ k A x ↔ (p : A) ^ n ∣ x := by
  simpa only [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow,
    map_natCast, Ideal.mem_span_singleton] using
      (AdicCompletion.algebraMap_mem_map_pow_iff (I := pI A) (x := x) n)

/-- Cancellation on the completed coefficient ring gives a test in the original
ring, with a loss of one power of p. -/
private theorem completedPolynomial_cancel (e : A ≃+* MvPolynomial W B)
    (hr : IsLeftRegular (p : hat B)) (n : ℕ) (x : A)
    (h : (p : A) ^ (n + 1) ∣ p * x) : (p : A) ^ n ∣ x := by
  have he (m : ℕ) (z : A) :
      (p : A) ^ m ∣ z ↔ ∀ d, (p : B) ^ m ∣ (e z).coeff d := by
    rw [← map_dvd_iff e, map_pow, map_natCast, ← C_dvd_iff_dvd_coeff, map_pow, map_natCast]
  rw [he, map_mul, map_natCast, ← map_natCast (C : B →+* MvPolynomial W B)] at h
  refine (he n x).2 fun d => (completion_dvd_pow p n _).mp ?_
  have hd := (completion_dvd_pow p (n + 1) _).mpr (h d)
  rwa [coeff_C_mul, map_mul, map_natCast, pow_succ', hr.dvd_cancel_left] at hd

/-- Regularity transfers between the completions even if only the completed
coefficient ring is known to be p-torsion-free. -/
theorem completedPolynomial_regular (e : A ≃+* MvPolynomial W B)
    (hr : IsLeftRegular (p : hat B)) : IsLeftRegular (p : hat A) := by
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro x hx
  have hfg : (pI A).FG := Submodule.fg_span_singleton _
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg (n+1) x
  have hm : (p : A) * y ∈ (pI A) ^ (n+1) := by
    apply (AdicCompletion.algebraMap_mem_map_pow_iff _).mp
    have hh := Ideal.mul_mem_left _ (p : hat A) hy
    rw [mul_sub, hx, zero_sub, neg_mem_iff] at hh
    rwa [map_mul, map_natCast]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  have hd : y ∈ (pI A) ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact completedPolynomial_cancel p e hr n y hm
  rw [map_zero, ← RingHom.mem_ker, AdicCompletion.ker_evalₐ_eq_map_powTC hfg]
  exact (sub_add_cancel x (k A y)) ▸ add_mem
    (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ n)) hy)
    (Ideal.mem_map_of_mem _ hd)

/-- Every residue class modulo p of a p-adic completion has an uncompleted
representative, with no regularity or finiteness assumption on the ring. -/
theorem completion_modP_surjective :
    Function.Surjective ((π (hat A)).comp (k A)) := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (I := pI A) (Submodule.fg_span_singleton _) 1 x
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast] at hy
  exact ⟨y, (Ideal.Quotient.eq.mpr hy).symm⟩

private theorem completion_modP_ker :
    RingHom.ker ((π (hat A)).comp (k A)) = pI A := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  simpa only [pow_one] using completion_dvd_pow p 1 x

/-- An ordinary polynomial description before completion descends to the
residue rings of the two completions, with the original map on representatives. -/
theorem completedPolynomial_modP (e : A ≃+* MvPolynomial W B) :
    ∃ E : (hat A) ⧸ (pI (hat A)) ≃+* MvPolynomial W ((hat B) ⧸ (pI (hat B))),
      ∀ x : A, E (π (hat A) (k A x)) =
        MvPolynomial.map ((π (hat B)).comp (k B)) (e x) := by
  let b := (π (hat B)).comp (k B)
  let g := (MvPolynomial.map b).comp e.toRingHom
  have hs : Function.Surjective g :=
    (MvPolynomial.map_surjective b (completion_modP_surjective p)).comp e.surjective
  have hb (y : B) : b y = 0 ↔ (p : B) ∣ y := by
    rw [← RingHom.mem_ker, completion_modP_ker p, Ideal.mem_span_singleton]
  have hg : RingHom.ker g = pI A := by
    ext x
    change MvPolynomial.map b (e x) = 0 ↔ x ∈ (pI A)
    rw [← C_dvd_iff_map_hom_eq_zero b (p : B) hb, Ideal.mem_span_singleton,
      ← map_dvd_iff e, map_natCast, map_natCast]
  let a := (π (hat A)).comp (k A)
  let q := RingHom.quotientKerEquivOfSurjective (completion_modP_surjective (A := A) p)
  let l := (Ideal.quotEquivOfEq ((completion_modP_ker p).trans hg.symm)).trans
    (RingHom.quotientKerEquivOfSurjective hs)
  refine ⟨q.symm.trans l, fun x => ?_⟩
  exact congrArg l (q.symm_apply_apply (Ideal.Quotient.mk (RingHom.ker a) x))

end Completion

end Masullo.ADIV.PrimeComparison
