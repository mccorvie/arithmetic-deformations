module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Cutting the order of a polynomial presentation by one

Complete (2026-12-13), II.1.5.3.1, p. 154, `2:prop:new-h`.
We prove the integral kernel calculation by lifting the smooth quotient to a
finite neighbourhood modulo h. Interpolation between that lift and the original
variables separates high from low order terms. Artin–Rees lets us absorb the
error in the lift. This avoids choosing local lists of regular generators.
-/

public section
noncomputable section

namespace Masullo.ADIV.FactorialLimit

section
variable {B : Type*} [CommRing B]

/-- Choose the neighbourhood so that the error in it costs at most one
order in the calculation with the principal ideal. -/
private theorem choose_depth [IsNoetherianRing B] (K : Ideal B) (h : B)
    (hh : IsLeftRegular h) (r : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : B, h * x ∈ K ^ r * (Ideal.span {h} ⊔ K ^ m) → x ∈ K ^ r := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul K (Ideal.span {h})
  refine ⟨r + 1 + k, by omega, fun x hx => ?_⟩
  have he : K ^ (r + 1 + k) ⊓ Ideal.span {h} ≤ K ^ r * Ideal.span {h} := by
    have h := hk (r + 1 + k) (by omega)
    simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel] at h
    rw [h]
    exact Ideal.mul_mono (Ideal.pow_le_pow_right (Nat.le_succ r)) inf_le_right
  rw [Ideal.mul_sup, Submodule.mem_sup] at hx
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  have hmem : h * x ∈ K ^ r * Ideal.span {h} := by
    rw [← huv]
    refine add_mem hu (he ⟨Ideal.mul_le_right hv, ?_⟩)
    rw [show v = h * x - u by rw [← huv, add_sub_cancel_left]]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)) (Ideal.mul_le_right hu)
  rw [mul_comm (K ^ r), Ideal.mem_span_singleton_mul] at hmem
  obtain ⟨y, hy, e⟩ := hmem
  rwa [← hh e]

open Polynomial

/-- Each coefficient of a product of n equations involves n elements of K.
Below degree n at least one factor is a constant term, hence belongs to L. -/
private theorem low_coeff (K L : Ideal B) (t : B →+* B[X])
    (hK : ∀ x ∈ K, ∀ d, (t x).coeff d ∈ K)
    (hL : ∀ x ∈ K, (t x).coeff 0 ∈ L)
    (n : ℕ) (x : B) (hx : x ∈ K ^ n) (d : ℕ) (hd : d < n) :
    (t x).coeff d ∈ K ^ (n - 1) * L := by
  induction n generalizing x d with
  | zero => exact (Nat.not_lt_zero _ hd).elim
  | succ n ih =>
    rw [Nat.succ_sub_one]
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [map_mul, coeff_mul]
      refine Submodule.sum_mem _ fun ij hij => ?_
      have he := Finset.mem_antidiagonal.mp hij
      by_cases hj : ij.2 = 0
      · rw [hj]
        have hm : K.map t ≤ K.map C :=
          Ideal.map_le_iff_le_comap.mpr fun z hz => Ideal.mem_map_C_iff.mpr (hK z hz)
        have ht : t u ∈ (K ^ n).map C := by
          rw [Ideal.map_pow]
          apply Ideal.pow_right_mono hm
          rw [← Ideal.map_pow]
          exact Ideal.mem_map_of_mem _ hu
        exact Ideal.mul_mem_mul (Ideal.mem_map_C_iff.mp ht _) (hL v hv)
      · have hi : ij.1 < n := by omega
        have h := Ideal.mul_mem_mul (ih u hu ij.1 hi) (hK v hv ij.2)
        rwa [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    · intro u v hu hv
      rw [map_add, coeff_add]
      exact add_mem hu hv

end

section
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
  {I : Ideal A} [Algebra A B] [Algebra (A ⧸ I) R]

/-- A section over the special fibre into the chosen finite neighbourhood. -/
private theorem section_mod [Algebra.FormallySmooth (A ⧸ I) R]
    (e : B →+* R) (hs : Function.Surjective e)
    (he : ∀ a, e (algebraMap A B a) = algebraMap (A ⧸ I) R (Ideal.Quotient.mk I a))
    (L : Ideal B) (hL : L ≤ RingHom.ker e) (hm : ∃ m : ℕ, RingHom.ker e ^ m ≤ L)
    (hi : I.map (algebraMap A B) ≤ L) :
    ∃ s : R →+* B ⧸ L, (Ideal.Quotient.lift L e hL).comp s = RingHom.id _ ∧
      ∀ a : A, s (e (algebraMap A B a)) = Ideal.Quotient.mk L (algebraMap A B a) := by
  let q := Ideal.Quotient.mk L
  let b := Ideal.Quotient.lift I (q.comp (algebraMap A B)) fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.mem_map_of_mem _ ha))
  let := b.toAlgebra
  let g : (B ⧸ L) →ₐ[A ⧸ I] R :=
    { Ideal.Quotient.lift L e hL with
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact he a }
  have hg : Function.Surjective g := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨q x, rfl⟩
  have hn : IsNilpotent (RingHom.ker g) := by
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    change RingHom.ker (Ideal.Quotient.lift L e hL) ^ m = ⊥
    rw [Ideal.ker_quotient_lift, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hm
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (A ⧸ I) R) g hg hn
  refine ⟨s.toRingHom, RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply _ g hg hn), ?_⟩
  intro a
  rw [he]
  exact s.commutes _

end

section
open Polynomial
variable {A σ : Type*} [CommRing A]
local notation "P" => MvPolynomial σ A
local notation "V" => MvPolynomial.X (R := A) (σ := σ)

/-- Interpolate from the lifted values of the variables to their original values. -/
private def path (z : σ → P) : P →+* P[X] :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap A P)) (fun i => C (z i) + C (V i - z i) * X)

private theorem path_coeff (K : Ideal P) (z : σ → P) (hz : ∀ i, V i - z i ∈ K)
    (p : P) (d : ℕ) : (path z p).coeff d ∈ K ^ d := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [path, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, coeff_C]
    split
    · subst d
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · exact zero_mem _
  | add p q hp hq =>
    rw [map_add, coeff_add]
    exact add_mem (hp d) (hq d)
  | mul_X p i hp =>
    cases d with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ d =>
      have hv : path z (V i) = C (z i) + C (V i - z i) * X :=
        MvPolynomial.eval₂Hom_X' _ _ _
      rw [map_mul, hv, mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_C]
      refine add_mem (Ideal.mul_mem_right _ _ (hp _)) ?_
      rw [pow_succ]
      exact Ideal.mul_mem_mul (hp _) (hz i)

private theorem path_one (z : σ → P) : (evalRingHom 1).comp (path z) = RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, path, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      coe_evalRingHom, eval_C]
    rfl
  · intro i
    rw [RingHom.comp_apply, path, MvPolynomial.eval₂Hom_X', coe_evalRingHom, eval_add,
      eval_mul, eval_C, eval_X, eval_C, mul_one, add_sub_cancel]
    rfl

end

section
open Polynomial
variable {A R σ : Type*} [CommRing A] [CommRing R] {I : Ideal A}
  [Algebra (A ⧸ I) R] [Algebra.FormallySmooth (A ⧸ I) R]
local notation "P" => MvPolynomial σ A
local notation "V" => MvPolynomial.X (R := A) (σ := σ)

private theorem path_exists (e : P →+* R) (hs : Function.Surjective e)
    (he : ∀ a, e (algebraMap A P a) = algebraMap (A ⧸ I) R (Ideal.Quotient.mk I a))
    (L : Ideal P) (hL : L ≤ RingHom.ker e) (hm : ∃ m : ℕ, RingHom.ker e ^ m ≤ L)
    (hi : I.map (algebraMap A P) ≤ L) :
    ∃ z : σ → P, (∀ i, V i - z i ∈ RingHom.ker e) ∧
      ∀ p ∈ RingHom.ker e, (path z p).coeff 0 ∈ L := by
  obtain ⟨s, hs', hsA⟩ := section_mod e hs he L hL hm hi
  choose z hz using fun i => Ideal.Quotient.mk_surjective (s (e (V i)))
  have h0 : (Ideal.Quotient.mk L).comp ((evalRingHom 0).comp (path z)) = s.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, path, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply, coe_evalRingHom, eval_C]
      exact (hsA a).symm
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, path, MvPolynomial.eval₂Hom_X',
        coe_evalRingHom, eval_add, eval_mul, eval_X, mul_zero, add_zero, eval_C]
      exact hz i
  refine ⟨z, fun i => ?_, fun p hp => ?_⟩
  · have hzi : e (z i) = e (V i) := by
      change Ideal.Quotient.lift L e hL (Ideal.Quotient.mk L (z i)) = _
      rw [hz]
      exact RingHom.congr_fun hs' _
    rw [RingHom.mem_ker, map_sub, hzi, sub_self]
  · rw [coeff_zero_eq_eval_zero, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (RingHom.congr_fun h0 p).trans ((congrArg s (RingHom.mem_ker.mp hp)).trans (map_zero _))

/-- Paper: Complete Proposition II.1.5.3.1, p. 154. For a polynomial presentation of a
smooth algebra modulo a regular element, division by the element costs at most
one order in the kernel. This version works before rationalization. -/
theorem polynomial_colon [IsNoetherianRing A] [Finite σ]
    (e : P →+* R) (hs : Function.Surjective e)
    (he : ∀ a, e (algebraMap A P a) = algebraMap (A ⧸ I) R (Ideal.Quotient.mk I a))
    (h : A) (hh : IsLeftRegular h) (hi : I = Ideal.span {h})
    (r : ℕ) (x : P) (hx : algebraMap A P h * x ∈ RingHom.ker e ^ (r + 1)) :
    x ∈ RingHom.ker e ^ r := by
  let K := RingHom.ker e
  let c := algebraMap A P h
  have hc : IsLeftRegular c := by
    intro p q hpq
    ext d
    apply hh
    change MvPolynomial.C h * p = MvPolynomial.C h * q at hpq
    simpa only [MvPolynomial.coeff_C_mul] using congrArg (fun v : P => v.coeff d) hpq
  obtain ⟨m, hm, hcancel⟩ := choose_depth K c hc r
  let L := Ideal.span {c} ⊔ K ^ m
  have hL : L ≤ K := by
    refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) (Ideal.pow_le_self hm.ne')
    change e (algebraMap A P h) = 0
    rw [he,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hi.symm ▸ Ideal.subset_span rfl),
      map_zero]
  have hmap : I.map (algebraMap A P) ≤ L := by
    rw [hi, Ideal.map_span, Set.image_singleton]
    exact le_sup_left
  obtain ⟨z, hz, h0⟩ := path_exists e hs he L hL ⟨m, le_sup_right⟩ hmap
  have hK : ∀ p ∈ K, ∀ d, (path z p).coeff d ∈ K := by
    intro p hp d
    cases d with
    | zero => exact hL (h0 p hp)
    | succ d => exact Ideal.pow_le_self (Nat.succ_ne_zero _) (path_coeff K z hz p _)
  have hcoeff (d : ℕ) : (path z x).coeff d ∈ K ^ r := by
    by_cases hd : d < r + 1
    · have ht := low_coeff K L (path z) hK h0 (r + 1) (c * x) hx d hd
      have ht' : path z c = C c := MvPolynomial.eval₂Hom_C _ _ h
      rw [Nat.succ_sub_one, map_mul, ht', coeff_C_mul] at ht
      exact hcancel _ ht
    · exact Ideal.pow_le_pow_right (by omega : r ≤ d) (path_coeff K z hz x _)
  have hx1 : (path z x).eval 1 = x := RingHom.congr_fun (path_one z) x
  rw [← hx1, eval_eq_sum_range]
  exact Submodule.sum_mem _ fun d _ => Ideal.mul_mem_right _ _ (hcoeff d)

end

end Masullo.ADIV.FactorialLimit
