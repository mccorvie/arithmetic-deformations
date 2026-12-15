module

public import Masullo.PartIII.Chapter1.FormalModules.RelativeFrobenius
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Cotangent
import Masullo.PartIII.Chapter3.BorgerDeSmit.FormalKernel_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §§11.2.1–11.2.2, pp. 43–44 (TeX lines 4299–4420). The kernel in a
characteristic-zero germ (Lemma 11.28), the cyclotomic Chebyshev order of §11.2.2 and the
cotangent space at the cyclotomic identity (Example 11.2.1). The questions (Q1)–(Q7) of Borger and
de Smit, which the paper leaves open, are not formalized.

Standing hypotheses: `g : Ground F H` and `c : CoherentGenerators g` for the specializations of
Lemma 11.28 to `Φ_𝔞` and `[x]`; the remaining statements are over `ℤ` and `ℚ`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

/-! ### The kernel in a characteristic-zero germ -/

section Germ

/-- Paper: Complete Lemma III.3.2.2.7, p. 296. On the ordinary `T`-adic germ over a discrete algebra `A` over a
field `K` (in the paper `K = H`), an isogeny `φ = aT + O(T²)` with `a ≠ 0` has trivial kernel on
nilpotent points: if `t^N = 0` and `φ(t) = 0` (the value at a nilpotent point is the finite sum
of the terms of degree `< N`), then `t = 0`. -/
theorem nilpotent_isogeny_kernel_trivial {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : PowerSeries K) (h0 : φ.constantCoeff = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0) (t : A)
    (N : ℕ) (hN : t ^ N = 0) (h : (PowerSeries.trunc N φ).eval₂ (algebraMap K A) t = 0) :
    t = 0 := by
  obtain _ | _ | N := N
  · rw [pow_zero] at hN
    rw [← mul_one t, hN, mul_zero]
  · rwa [zero_add, pow_one] at hN
  · have hP0 : (PowerSeries.trunc (N + 1 + 1) φ).coeff 0 = 0 := by
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, ite_self]
    have hP1 : (PowerSeries.trunc (N + 1 + 1) φ).divX.coeff 0 = PowerSeries.coeff 1 φ := by
      rw [Polynomial.coeff_divX, PowerSeries.coeff_trunc]
      simp only [zero_add, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, ↓reduceIte]
    have e0 := Polynomial.divX_mul_X_add (PowerSeries.trunc (N + 1 + 1) φ)
    have e1 := Polynomial.divX_mul_X_add (PowerSeries.trunc (N + 1 + 1) φ).divX
    rw [hP0, map_zero, add_zero] at e0
    rw [hP1] at e1
    rw [← e0, ← e1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h
    have hnil : IsNilpotent
        ((PowerSeries.trunc (N + 1 + 1) φ).divX.divX.eval₂ (algebraMap K A) t * t) :=
      Commute.isNilpotent_mul_left (Commute.all _ _) ⟨N + 1 + 1, hN⟩
    have hu := hnil.isUnit_add_right_of_commute ((h1.isUnit).map (algebraMap K A))
      (Commute.all _ _)
    exact (hu.mul_right_eq_zero).mp h

end Germ

section GermHelpers

private theorem sec11f_substInv_subst {K : Type*} [Field K] {L P : PowerSeries K}
    (hL0 : L.constantCoeff = 0) (hL1 : PowerSeries.coeff 1 L = 1)
    (h : IsUnit (PowerSeries.coeff 1 L)) (hP : P.constantCoeff = 0) :
    PowerSeries.constantCoeff ((L.substInvOfIsUnit h).subst P) = 0 ∧
      PowerSeries.coeff 1 ((L.substInvOfIsUnit h).subst P) = PowerSeries.coeff 1 P := by
  have hc : PowerSeries.constantCoeff ((L.substInvOfIsUnit h).subst P) = 0 := by
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hP,
      PowerSeries.constantCoeff_substInvOfIsUnit, map_zero]
  refine ⟨hc, ?_⟩
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  have hlog : L.subst ((L.substInvOfIsUnit h).subst P) = P := by
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit _ _) hs,
      PowerSeries.subst_substInvOfIsUnit_right _ hL0, PowerSeries.subst_X hs]
  have h1 := congrArg (PowerSeries.coeff 1) hlog
  rwa [PowerSeries.coeff_one_subst hc, hL1, map_one, one_mul] at h1

end GermHelpers

section Germ

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H}

/-- Paper: Complete Lemma III.3.2.2.7, p. 296. The ideal isogeny `Φ_𝔞` of (ADIII 1.3.1), with linear coefficient the
principalizer `π_𝔞 ∈ H^×`, has trivial kernel on nilpotent points of a discrete `H`-algebra. -/
theorem isogenySeries_nilpotent_kernel (c : CoherentGenerators g) (a : (Ideal (𝓞 F))⁰)
    {A : Type*} [CommRing A] [Algebra H A] (t : A) (N : ℕ) (hN : t ^ N = 0)
    (h : (PowerSeries.trunc N (isogenySeries c a)).eval₂ (algebraMap H A) t = 0) : t = 0 := by
  have hP : (((idealPrincipalizer c a : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  have hL0 : ((idealLog c).map (g.sigma a).toRingHom).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff, map_zero]
  obtain ⟨h0, h1⟩ := sec11f_substInv_subst hL0 (idealLog_coeff_one c (g.sigma a))
    ((idealLog_coeff_one c (g.sigma a)) ▸ isUnit_one) hP
  refine nilpotent_isogeny_kernel_trivial (isogenySeries c a) h0 ?_ t N hN h
  have h1' : PowerSeries.coeff 1 (isogenySeries c a) =
      PowerSeries.coeff 1 (((idealPrincipalizer c a : 𝓞 H) : H) • idealLog c) := h1
  rw [h1', PowerSeries.coeff_smul, idealLog_linear, smul_eq_mul, mul_one]
  exact_mod_cast idealPrincipalizer_ne_zero c a

/-- Paper: Complete Lemma III.3.2.2.7, p. 296. The division isogeny `[x]` for `0 ≠ x ∈ A`, with linear
coefficient `x`, has trivial kernel on nilpotent points of a discrete `H`-algebra. -/
theorem scalarSeries_nilpotent_kernel (c : CoherentGenerators g) (x : 𝓞 F) (hx : x ≠ 0)
    {A : Type*} [CommRing A] [Algebra H A] (t : A) (N : ℕ) (hN : t ^ N = 0)
    (h : (PowerSeries.trunc N (scalarSeries c x)).eval₂ (algebraMap H A) t = 0) : t = 0 := by
  have hP : (algebraMap (𝓞 F) H x • idealLog c).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  obtain ⟨h0, h1⟩ := sec11f_substInv_subst (idealLog_constantCoeff c) (idealLog_linear c)
    ((idealLog_linear c) ▸ isUnit_one) hP
  refine nilpotent_isogeny_kernel_trivial (scalarSeries c x) h0 ?_ t N hN h
  have h1' : PowerSeries.coeff 1 (scalarSeries c x) =
      PowerSeries.coeff 1 (algebraMap (𝓞 F) H x • idealLog c) := h1
  rw [h1', PowerSeries.coeff_smul, idealLog_linear, smul_eq_mul, mul_one]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) H)).mpr hx

end Germ

/-! ### The cyclotomic example -/

section Cyclotomic

open Polynomial

/-- Paper: Complete §III.3.2.2.2. In `R_n = ℤ[z]/(z^n - 1)` the class `z` of `X` satisfies
`z^n = 1`. -/
theorem cyclotomic_root_pow_eq_one (n : ℕ) : AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ n = 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ n - 1 : ℤ[X])
  rwa [eval₂_sub, eval₂_X_pow, eval₂_one, sub_eq_zero] at h

/-- Paper: Complete §III.3.2.2.2. The involution `z ↦ z^{-1} = z^{n-1}` of `R_n = ℤ[z]/(z^n - 1)`.
Meaningful only for `n ≥ 1` (the paper's `R_n` has `n` positive, §A.5 Definition A.11): at `n = 0`
the natural subtraction gives `n - 1 = 0`, so `cyclotomicInvolution 0` sends `z ↦ 1` on
`R_0 = ℤ[z]` and is neither `z ↦ z^{-1}` nor an involution. Every theorem below about it assumes
`0 < n` or `Odd n`. -/
@[expose] def cyclotomicInvolution (n : ℕ) :
    AdjoinRoot (X ^ n - 1 : ℤ[X]) →+* AdjoinRoot (X ^ n - 1 : ℤ[X]) :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _ ^ (n - 1)) <| by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, sub_eq_zero, ← pow_mul, mul_comm, pow_mul,
      cyclotomic_root_pow_eq_one, one_pow]

/-- Paper: Complete §III.3.2.2.2. Characterizing lemma: the involution sends `z` to `z^{n-1}`. -/
theorem cyclotomicInvolution_root (n : ℕ) :
    cyclotomicInvolution n (AdjoinRoot.root _) = AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1) :=
  AdjoinRoot.lift_root _

end Cyclotomic

section ChebyshevHelpers

open Polynomial Finset

private theorem sec11f_cheb_mem {R : Type*} [CommRing R] (z w : R) (h : z * w = 1) (j : ℕ) :
    z ^ j + w ^ j ∈ Subring.closure {z + w} := by
  suffices hs : ∀ j, z ^ j + w ^ j ∈ Subring.closure {z + w} ∧
      z ^ (j + 1) + w ^ (j + 1) ∈ Subring.closure {z + w} from (hs j).1
  intro j
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero, pow_zero]
      exact Subring.add_mem _ (Subring.one_mem _) (Subring.one_mem _)
    · rw [zero_add, pow_one, pow_one]
      exact Subring.subset_closure rfl
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : z ^ (k + 1 + 1) + w ^ (k + 1 + 1) =
        (z + w) * (z ^ (k + 1) + w ^ (k + 1)) - (z ^ k + w ^ k) := by
      linear_combination (-(z ^ k + w ^ k)) * h
    rw [e]
    exact Subring.sub_mem _ (Subring.mul_mem _ (Subring.subset_closure rfl) ih.2) ih.1

private theorem sec11f_sum_split {R : Type*} [AddCommMonoid R] (G : ℕ → R) (m : ℕ) :
    ∑ i ∈ range (m + m + 1), G i =
      ∑ j ∈ range m, (G (j + 1) + G (m + (m - 1 - j) + 1)) + G 0 := by
  rw [sum_range_succ', sum_range_add, ← sum_range_reflect (fun i ↦ G (m + i + 1)) m,
    sum_add_distrib]

private theorem sec11f_winv (n : ℕ) (hn : 0 < n) :
    AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel hn, cyclotomic_root_pow_eq_one]

private theorem sec11f_w_pow (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :
    (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)) ^ i =
      AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - i) := by
  have h1 : AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - i) *
      AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi, cyclotomic_root_pow_eq_one]
  have h2 : (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)) ^ i *
      AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i = 1 := by
    rw [← mul_pow, sec11f_winv n hn, one_pow]
  linear_combination (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - i)) * h2 -
    ((AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)) ^ i) * h1

private theorem sec11f_mk_term (n : ℕ) (c : ℤ) (i : ℕ) :
    AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) (C c * X ^ i) =
      (c : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i := by
  rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, eq_intCast]

private theorem sec11f_exists_coeffs (n : ℕ) (hn : 0 < n) (x : AdjoinRoot (X ^ n - 1 : ℤ[X])) :
    ∃ a : ℕ → ℤ, x = ∑ i ∈ range n,
      (a i : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hmonic : (X ^ n - 1 : ℤ[X]).Monic := by
    simpa only [map_one] using monic_X_pow_sub_C (1 : ℤ) hn.ne'
  have hdeg : (X ^ n - 1 : ℤ[X]).natDegree = n := by
    simpa only [map_one] using natDegree_X_pow_sub_C (R := ℤ) (n := n) 1
  have hne : (X ^ n - 1 : ℤ[X]) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg
    omega
  have hlt : (p %ₘ (X ^ n - 1)).natDegree < n := by
    have h := natDegree_modByMonic_lt p hmonic hne
    rwa [hdeg] at h
  refine ⟨fun i ↦ (p %ₘ (X ^ n - 1)).coeff i, ?_⟩
  have h1 : AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) p = AdjoinRoot.mk _ (p %ₘ (X ^ n - 1)) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨p /ₘ (X ^ n - 1), sub_eq_of_eq_add' (modByMonic_add_div p (X ^ n - 1)).symm⟩
  rw [h1]
  conv_lhs => rw [as_sum_range' (p %ₘ (X ^ n - 1)) n hlt]
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, sec11f_mk_term]

private theorem sec11f_coeffs_unique (n : ℕ) (hn : 0 < n) (a b : ℕ → ℤ)
    (h : ∑ i ∈ range n,
        (a i : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i =
      ∑ i ∈ range n,
        (b i : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i) :
    ∀ i, i < n → a i = b i := by
  intro j hj
  obtain ⟨P, hP⟩ : ∃ P : ℤ[X], P = ∑ i ∈ range n, C (a i - b i) * X ^ i := ⟨_, rfl⟩
  have hcoeff : ∀ m, P.coeff m = if m ∈ range n then a m - b m else 0 := by
    intro m
    rw [hP, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    exact sum_ite_eq (range n) m _
  have hmk : AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) P = 0 := by
    rw [hP, map_sum]
    simp only [sec11f_mk_term, Int.cast_sub, sub_mul]
    rw [sum_sub_distrib, h, sub_self]
  rw [AdjoinRoot.mk_eq_zero] at hmk
  have hd : (X ^ n - 1 : ℤ[X]).degree = n := by
    simpa only [map_one] using degree_X_pow_sub_C hn (1 : ℤ)
  have hP0 : P = 0 := by
    refine eq_zero_of_dvd_of_degree_lt hmk ?_
    rw [hd, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hcoeff]
    simp only [mem_range, not_lt.mpr hm, ↓reduceIte]
  have h0 := hcoeff j
  rw [hP0, coeff_zero] at h0
  simp only [mem_range, hj, ↓reduceIte] at h0
  omega

private theorem sec11f_coeff_symm (n : ℕ) (hn : 0 < n) (a : ℕ → ℤ)
    (hx : cyclotomicInvolution n (∑ i ∈ range n,
        (a i : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i) =
      ∑ i ∈ range n,
        (a i : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i) :
    ∀ i, 0 < i → i < n → a (n - i) = a i := by
  have h1 : cyclotomicInvolution n (∑ i ∈ range n,
        (a i : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i) =
      ∑ i ∈ range n, ((if i = 0 then a 0 else a (n - i) : ℤ) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
        AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i := by
    rw [map_sum]
    refine sum_nbij' (fun i ↦ if i = 0 then 0 else n - i) (fun i ↦ if i = 0 then 0 else n - i)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi ⊢
      split_ifs <;> omega
    · intro i hi
      rw [mem_range] at hi ⊢
      split_ifs <;> omega
    · intro i hi
      rw [mem_range] at hi
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceIte]
      · have h1 : n - i ≠ 0 := by omega
        simp only [h0, h1, ↓reduceIte]
        omega
    · intro i hi
      rw [mem_range] at hi
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceIte]
      · have h1 : n - i ≠ 0 := by omega
        simp only [h0, h1, ↓reduceIte]
        omega
    · intro i hi
      rw [mem_range] at hi
      rw [map_mul, map_intCast, map_pow, cyclotomicInvolution_root, sec11f_w_pow n hn i hi.le]
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceIte, Nat.sub_zero, cyclotomic_root_pow_eq_one, pow_zero]
      · have h1 : n - i ≠ 0 := by omega
        have h2 : n - (n - i) = i := by omega
        simp only [h0, h1, h2, ↓reduceIte]
  have hu := sec11f_coeffs_unique n hn _ a (h1.symm.trans hx)
  intro i hi0 hin
  have h := hu i hin
  simpa only [hi0.ne', ↓reduceIte] using h

private theorem sec11f_mem_of_symm (m : ℕ) (a : ℕ → ℤ)
    (hsym : ∀ i, 0 < i → i < 2 * m + 1 → a (2 * m + 1 - i) = a i) :
    ∑ i ∈ range (2 * m + 1), (a i : AdjoinRoot (X ^ (2 * m + 1) - 1 : ℤ[X])) *
        AdjoinRoot.root (X ^ (2 * m + 1) - 1 : ℤ[X]) ^ i ∈
      Subring.closure {AdjoinRoot.root (X ^ (2 * m + 1) - 1 : ℤ[X]) +
        AdjoinRoot.root (X ^ (2 * m + 1) - 1 : ℤ[X]) ^ (2 * m + 1 - 1)} := by
  have hc := sec11f_cheb_mem (AdjoinRoot.root (X ^ (2 * m + 1) - 1 : ℤ[X]))
    (AdjoinRoot.root (X ^ (2 * m + 1) - 1 : ℤ[X]) ^ (2 * m + 1 - 1))
    ((mul_comm _ _).trans (sec11f_winv (2 * m + 1) (Nat.succ_pos _)))
  rw [show range (2 * m + 1) = range (m + m + 1) from by rw [two_mul], sec11f_sum_split]
  refine Subring.add_mem _ (Subring.sum_mem _ fun j hj ↦ ?_) ?_
  · have hj' := mem_range.mp hj
    have e1 : m + (m - 1 - j) + 1 = 2 * m + 1 - (j + 1) := by omega
    rw [e1, hsym (j + 1) (by omega) (by omega),
      ← sec11f_w_pow (2 * m + 1) (by omega) (j + 1) (by omega), ← mul_add]
    exact Subring.mul_mem _ (intCast_mem _ _) (hc (j + 1))
  · rw [pow_zero, mul_one]
    exact intCast_mem _ _

end ChebyshevHelpers

section EvenHelpers

open Polynomial Finset

private theorem sec11f_pow_mod {M : Type*} [Monoid M] (x : M) (n : ℕ) (h : x ^ n = 1) (j : ℕ) :
    x ^ j = x ^ (j % n) := by
  conv_lhs => rw [← Nat.div_add_mod j n, pow_add, pow_mul, h, one_pow, one_mul]

private theorem sec11f_closure_le_span {R : Type*} [CommRing R] (z w : R) (h : z * w = 1) (x : R)
    (hx : x ∈ Subring.closure {z + w}) :
    x ∈ AddSubgroup.closure (insert (1 : R) (Set.range fun j : ℕ ↦ z ^ j + w ^ j)) := by
  have hg : ∀ j : ℕ, z ^ j + w ^ j ∈
      AddSubgroup.closure (insert (1 : R) (Set.range fun j : ℕ ↦ z ^ j + w ^ j)) :=
    fun j ↦ AddSubgroup.subset_closure (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have h1 : (1 : R) ∈ AddSubgroup.closure (insert (1 : R) (Set.range fun j : ℕ ↦ z ^ j + w ^ j)) :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have hmul : ∀ y ∈ AddSubgroup.closure (insert (1 : R) (Set.range fun j : ℕ ↦ z ^ j + w ^ j)),
      (z + w) * y ∈
        AddSubgroup.closure (insert (1 : R) (Set.range fun j : ℕ ↦ z ^ j + w ^ j)) := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨j, rfl⟩
      · rw [mul_one]
        simpa only [pow_one] using hg 1
      · cases j with
        | zero =>
          have e : (z + w) * (z ^ 0 + w ^ 0) = (z ^ 1 + w ^ 1) + (z ^ 1 + w ^ 1) := by ring
          rw [e]
          exact add_mem (hg 1) (hg 1)
        | succ i =>
          have e : (z + w) * (z ^ (i + 1) + w ^ (i + 1)) =
              (z ^ (i + 2) + w ^ (i + 2)) + (z ^ i + w ^ i) := by
            linear_combination (z ^ i + w ^ i) * h
          rw [e]
          exact add_mem (hg _) (hg _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | neg a _ ha => rw [mul_neg]; exact neg_mem ha
  have hpow : ∀ k : ℕ, (z + w) ^ k ∈
      AddSubgroup.closure (insert (1 : R) (Set.range fun j : ℕ ↦ z ^ j + w ^ j)) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact h1
    | succ k ih => rw [pow_succ']; exact hmul _ ih
  rw [Subring.mem_closure_iff] at hx
  refine (AddSubgroup.closure_le _).mpr ?_ hx
  intro y hy
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
  exact hpow k

private theorem sec11f_sum_split_even {R : Type*} [AddCommMonoid R] (G : ℕ → R) (k : ℕ) :
    ∑ i ∈ range (k + 1 + (k + 1)), G i =
      ∑ j ∈ range k, (G (j + 1) + G (k + 1 + (k - 1 - j + 1))) + G 0 + G (k + 1) := by
  rw [sum_range_add, sum_range_succ' G k, sum_range_succ' (fun i ↦ G (k + 1 + i)) k,
    ← sum_range_reflect (fun i ↦ G (k + 1 + (i + 1))) k, sum_add_distrib, add_zero]
  abel

private theorem sec11f_single (n r : ℕ) (hr : r < n) :
    ∑ i ∈ range n, ((if i = r then 1 else 0 : ℤ) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
        AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i = AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ r := by
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)
    (fun b _ hb ↦ by simp only [hb, ↓reduceIte, Int.cast_zero, zero_mul])]
  simp only [↓reduceIte, Int.cast_one, one_mul]

private theorem sec11f_closure_le_fixed (n : ℕ) (hn : 0 < n) :
    Subring.closure {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root _ ^ (n - 1)} ≤
      RingHom.eqLocus (cyclotomicInvolution n) (RingHom.id _) := by
  rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_eqLocus,
    map_add, map_pow, cyclotomicInvolution_root, RingHom.id_apply,
    sec11f_w_pow n hn (n - 1) (Nat.sub_le n 1), Nat.sub_sub_self hn, pow_one, add_comm]

private theorem sec11f_even_coeff (n m : ℕ) (hm : 0 < m) (hnm : n = m + m)
    (x : AdjoinRoot (X ^ n - 1 : ℤ[X]))
    (hx : x ∈ Subring.closure
      {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)}) :
    ∃ a : ℕ → ℤ, x = ∑ i ∈ range n,
      (a i : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i ∧
        Even (a m) := by
  have hn : 0 < n := by omega
  have hA := sec11f_closure_le_span (AdjoinRoot.root (X ^ n - 1 : ℤ[X]))
    (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1))
    ((mul_comm _ _).trans (sec11f_winv n hn)) x hx
  clear hx
  have hw : (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, cyclotomic_root_pow_eq_one, one_pow]
  induction hA using AddSubgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨j, rfl⟩
    · refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_, ?_⟩
      · dsimp only
        rw [sec11f_single n 0 hn, pow_zero]
      · simp only [hm.ne', ↓reduceIte, Even.zero]
    · have hr := Nat.mod_lt j hn
      have e1 := sec11f_pow_mod (AdjoinRoot.root (X ^ n - 1 : ℤ[X])) n
        (cyclotomic_root_pow_eq_one n) j
      have e2 : ∃ r' < n, (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)) ^ j =
          AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ r' ∧ (m = r' ↔ m = j % n) := by
        have e := (sec11f_pow_mod _ n hw j).trans (sec11f_w_pow n hn (j % n) hr.le)
        by_cases h0 : j % n = 0
        · refine ⟨0, hn, ?_, by omega⟩
          rw [e, h0, Nat.sub_zero, cyclotomic_root_pow_eq_one, pow_zero]
        · exact ⟨n - j % n, by omega, e, by omega⟩
      obtain ⟨r', hr', e2, hrr⟩ := e2
      refine ⟨fun i ↦ (if i = j % n then 1 else 0) + (if i = r' then 1 else 0), ?_, ?_⟩
      · dsimp only
        simp only [Int.cast_add, add_mul, sum_add_distrib]
        rw [sec11f_single n _ hr, sec11f_single n _ hr', ← e2, ← e1]
      · dsimp only
        by_cases h : m = j % n
        · have h' : m = r' := hrr.mpr h
          rw [← h, ← h']
          simp only [↓reduceIte]
          exact ⟨1, rfl⟩
        · have h' : ¬ m = r' := fun h'' ↦ h (hrr.mp h'')
          simp only [h, h', ↓reduceIte]
          exact ⟨0, rfl⟩
  | zero => exact ⟨fun _ ↦ 0, by simp only [Int.cast_zero, zero_mul, sum_const_zero], Even.zero⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', rfl, ha'⟩ := ha
    obtain ⟨b', rfl, hb'⟩ := hb
    exact ⟨fun i ↦ a' i + b' i, by simp only [Int.cast_add, add_mul, sum_add_distrib],
      ha'.add hb'⟩
  | neg a _ ha =>
    obtain ⟨a', rfl, ha'⟩ := ha
    exact ⟨fun i ↦ -a' i, by simp only [Int.cast_neg, neg_mul, sum_neg_distrib], ha'.neg⟩

private theorem sec11f_half_not_mem (n m : ℕ) (hm : 0 < m) (hnm : n = m + m) :
    AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ m ∉ Subring.closure
      {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)} := by
  intro h
  obtain ⟨a, ha, hev⟩ := sec11f_even_coeff n m hm hnm _ h
  have hn : 0 < n := by omega
  rw [← sec11f_single n m (by omega)] at ha
  have h1 := sec11f_coeffs_unique n hn _ a ha m (by omega)
  simp only [↓reduceIte] at h1
  rw [← h1] at hev
  exact Int.not_even_one hev

private theorem sec11f_even_decomp (n k : ℕ) (hnk : n = k + 1 + (k + 1)) (a : ℕ → ℤ)
    (hsym : ∀ i, 0 < i → i < n → a (n - i) = a i) :
    ∃ s ∈ Subring.closure
      {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)},
      ∑ i ∈ range n, (a i : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
        AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ i =
      s + (a (k + 1) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
        AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) := by
  have hn : 0 < n := by omega
  have hc := sec11f_cheb_mem (AdjoinRoot.root (X ^ n - 1 : ℤ[X]))
    (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)) ((mul_comm _ _).trans (sec11f_winv n hn))
  rw [show range n = range (k + 1 + (k + 1)) from by rw [hnk], sec11f_sum_split_even]
  refine ⟨_, Subring.add_mem _ (Subring.sum_mem _ fun j hj ↦ ?_) ?_, rfl⟩
  · have hj' := mem_range.mp hj
    have e1 : k + 1 + (k - 1 - j + 1) = n - (j + 1) := by omega
    rw [e1, hsym (j + 1) (by omega) (by omega), ← sec11f_w_pow n hn (j + 1) (by omega),
      ← mul_add]
    exact Subring.mul_mem _ (intCast_mem _ _) (hc (j + 1))
  · rw [pow_zero, mul_one]
    exact intCast_mem _ _

end EvenHelpers

section Cyclotomic

open Polynomial

/-- Paper: Complete §III.3.2.2.2. For odd `n` the Chebyshev periodic order `ℤ[z + z^{-1}]` equals the
ring `R_n^{z ↦ z^{-1}}` of invariants of the involution. -/
theorem chebyshevOrder_eq_fixed_of_odd (n : ℕ) (hn : Odd n) :
    Subring.closure {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root _ ^ (n - 1)} =
      RingHom.eqLocus (cyclotomicInvolution n) (RingHom.id _) := by
  have hpos : 0 < n := hn.pos
  apply le_antisymm
  · rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_eqLocus,
      map_add, map_pow, cyclotomicInvolution_root, RingHom.id_apply,
      sec11f_w_pow n hpos (n - 1) (Nat.sub_le n 1), Nat.sub_sub_self hpos, pow_one, add_comm]
  · intro x hx
    rw [RingHom.mem_eqLocus, RingHom.id_apply] at hx
    obtain ⟨a, rfl⟩ := sec11f_exists_coeffs n hpos x
    have hsym := sec11f_coeff_symm n hpos a hx
    obtain ⟨m, rfl⟩ := hn
    exact sec11f_mem_of_symm m a hsym

/-- Paper: Complete §III.3.2.2.2 (and (A.5.7)). For even `n > 0` the Chebyshev order `ℤ[z + z^{-1}]`
lies in `R_n^{z ↦ z^{-1}}` with index two; `z^{n/2}` is an invariant not in the Chebyshev
order. -/
theorem chebyshevOrder_index_two_of_even (n : ℕ) (hn : 0 < n) (he : Even n) :
    let t := AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root _ ^ (n - 1)
    let fixed := RingHom.eqLocus (cyclotomicInvolution n) (RingHom.id _)
    Subring.closure {t} ≤ fixed ∧
      (Subring.closure {t}).toAddSubgroup.relIndex fixed.toAddSubgroup = 2 ∧
      AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n / 2) ∈ fixed ∧
      AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n / 2) ∉ Subring.closure {t} := by
  obtain ⟨m, hnm⟩ := he
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hhalf : n / 2 = k + 1 := by omega
  have hnot := sec11f_half_not_mem n (k + 1) (Nat.succ_pos k) hnm
  have hle := sec11f_closure_le_fixed n hn
  have hfix : AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) ∈
      RingHom.eqLocus (cyclotomicInvolution n) (RingHom.id _) := by
    rw [RingHom.mem_eqLocus, map_pow, cyclotomicInvolution_root, RingHom.id_apply,
      sec11f_w_pow n hn (k + 1) (by omega)]
    congr 1
    omega
  have h2 : (2 : AdjoinRoot (X ^ n - 1 : ℤ[X])) * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) ∈
      Subring.closure
        {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)} := by
    have h := sec11f_cheb_mem (AdjoinRoot.root (X ^ n - 1 : ℤ[X]))
      (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)) ((mul_comm _ _).trans (sec11f_winv n hn))
      (k + 1)
    rw [sec11f_w_pow n hn (k + 1) (by omega), show n - (k + 1) = k + 1 by omega, ← two_mul] at h
    exact h
  rw [hhalf]
  intro t fixed
  refine ⟨hle, ?_, hfix, hnot⟩
  rw [AddSubgroup.relIndex_eq_two_iff]
  refine ⟨AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1), hfix, fun b hb ↦ ?_⟩
  have hb' : cyclotomicInvolution n b = b := hb
  obtain ⟨a, rfl⟩ := sec11f_exists_coeffs n hn b
  have hsym := sec11f_coeff_symm n hn a hb'
  obtain ⟨s, hs, hdec⟩ := sec11f_even_decomp n k hnm a hsym
  rw [hdec]
  rcases Int.even_or_odd' (a (k + 1)) with ⟨c, hc | hc⟩
  · have hbS : s + (a (k + 1) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
        AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) ∈ Subring.closure
        {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)} := by
      have e : (a (k + 1) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
          AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) = (c : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
            (2 * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1)) := by
        rw [hc]; push_cast; ring
      rw [e]
      exact Subring.add_mem _ hs (Subring.mul_mem _ (intCast_mem _ _) h2)
    refine Or.inr ⟨hbS, fun h ↦ hnot ?_⟩
    have h3 := Subring.sub_mem _ h hbS
    rwa [add_sub_cancel_left] at h3
  · have hbS : s + (a (k + 1) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
        AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) +
          AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) ∈ Subring.closure
        {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1)} := by
      have e : s + (a (k + 1) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
          AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) +
            AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1) =
          s + ((c + 1 : ℤ) : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
            (2 * AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (k + 1)) := by
        rw [hc]; push_cast; ring
      rw [e]
      exact Subring.add_mem _ hs (Subring.mul_mem _ (intCast_mem _ _) h2)
    refine Or.inl ⟨hbS, fun h ↦ hnot ?_⟩
    have h3 := Subring.sub_mem _ hbS h
    rwa [add_sub_cancel_left] at h3

/-- Paper: Complete Example III.3.2.2.8, p. 297. The map to level one `R_n = ℤ[z]/(z^n - 1) → ℤ`, evaluation
at `z = 1`. -/
@[expose] def cyclotomicAugmentation (n : ℕ) : AdjoinRoot (X ^ n - 1 : ℤ[X]) →+* ℤ :=
  AdjoinRoot.lift (RingHom.id ℤ) 1 <| by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, one_pow, sub_self]

/-- Paper: Complete Example III.3.2.2.8, p. 297. Characterizing lemma: the augmentation sends `z` to `1`. -/
theorem cyclotomicAugmentation_root (n : ℕ) :
    cyclotomicAugmentation n (AdjoinRoot.root _) = 1 :=
  AdjoinRoot.lift_root _

/-- Paper: Complete Example III.3.2.2.8, p. 297. The augmentation ideal `J_n` is generated by `t = z - 1`. -/
theorem cyclotomicAugmentation_ker (n : ℕ) :
    RingHom.ker (cyclotomicAugmentation n) =
      Ideal.span {AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [cyclotomicAugmentation, AdjoinRoot.lift_mk, Polynomial.eval₂_id] at hx
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hx
    exact ⟨AdjoinRoot.mk _ q, by rw [map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one]⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_sub, cyclotomicAugmentation_root, map_one, sub_self, zero_mul]

end Cyclotomic

section CyclotomicHelpers

open Polynomial

private theorem sec11f_one_add_pow {R : Type*} [CommRing R] (s : R) (n : ℕ) :
    ∃ u, (1 + s) ^ n = 1 + n * s + s ^ 2 * u := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨k + u + s * u, by rw [pow_succ, hu]; push_cast; ring⟩

/-- The "derivative at `z = 1`" `R_n → ℤ/n`, read off from the ring map `z ↦ 1 + ε` to the dual
numbers over `ℤ/n`; on the augmentation ideal its kernel is `J_n²`. -/
private theorem sec11f_cotangent_data (n : ℕ) :
    ∃ D : AdjoinRoot (X ^ n - 1 : ℤ[X]) →+ ZMod n,
      (∀ k : ℤ, D ((k : AdjoinRoot (X ^ n - 1 : ℤ[X])) *
        (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1)) = k) ∧
      ∀ x ∈ RingHom.ker (cyclotomicAugmentation n),
        D x = 0 ↔ x ∈ RingHom.ker (cyclotomicAugmentation n) ^ 2 := by
  have heps : (1 + DualNumber.eps : DualNumber (ZMod n)) ^ n = 1 := by
    obtain ⟨u, hu⟩ := sec11f_one_add_pow (DualNumber.eps : DualNumber (ZMod n)) n
    have hn0 : ((n : ℕ) : DualNumber (ZMod n)) = 0 := by
      rw [← map_natCast (TrivSqZeroExt.inlHom (ZMod n) (ZMod n)) n, ZMod.natCast_self, map_zero]
    rw [hu, hn0, zero_mul, pow_two, DualNumber.eps_mul_eps, zero_mul, add_zero, add_zero]
  let ψ : AdjoinRoot (X ^ n - 1 : ℤ[X]) →+* DualNumber (ZMod n) :=
    AdjoinRoot.lift (Int.castRingHom _) (1 + DualNumber.eps) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_one, heps, sub_self])
  have hψs : ψ (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1) = DualNumber.eps := by
    rw [map_sub, map_one, AdjoinRoot.lift_root, add_sub_cancel_left]
  have hfst : ∀ y, (ψ y).fst = ((cyclotomicAugmentation n y : ℤ) : ZMod n) := by
    intro y
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [cyclotomicAugmentation, AdjoinRoot.lift_mk, AdjoinRoot.lift_mk]
    have h1 := Polynomial.hom_eval₂ p (Int.castRingHom (DualNumber (ZMod n)))
      ((TrivSqZeroExt.fstHom (ZMod n) (ZMod n) (ZMod n) : DualNumber (ZMod n) →ₐ[ZMod n] ZMod n) :
        DualNumber (ZMod n) →+* ZMod n) (1 + DualNumber.eps)
    have h2 := Polynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom (ZMod n)) 1
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    rw [RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero, map_one]
  let D : AdjoinRoot (X ^ n - 1 : ℤ[X]) →+ ZMod n :=
    (TrivSqZeroExt.sndHom (ZMod n) (ZMod n)).toAddMonoidHom.comp ψ.toAddMonoidHom
  have hD : ∀ x, D x = (ψ x).snd := fun _ ↦ rfl
  refine ⟨D, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hD, map_mul, map_intCast, hψs, DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps,
      mul_zero, add_zero, mul_one, TrivSqZeroExt.fst_intCast]
  · rw [cyclotomicAugmentation_ker, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [cyclotomicAugmentation_ker, Ideal.mem_span_singleton] at hx
    constructor
    · intro h0
      obtain ⟨y, rfl⟩ := hx
      rw [hD, map_mul, hψs, DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps,
        zero_mul, zero_add, one_mul, hfst, CharP.intCast_eq_zero_iff (ZMod n) n] at h0
      obtain ⟨k, hk⟩ := h0
      have hmem : y - (((n : ℤ) * k : ℤ) : AdjoinRoot (X ^ n - 1 : ℤ[X])) ∈
          RingHom.ker (cyclotomicAugmentation n) := by
        rw [RingHom.mem_ker, map_sub, map_intCast, hk, Int.cast_id, sub_self]
      rw [cyclotomicAugmentation_ker, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      obtain ⟨u, hu⟩ := sec11f_one_add_pow (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1) n
      rw [add_sub_cancel, cyclotomic_root_pow_eq_one] at hu
      refine ⟨w - k * u, ?_⟩
      push_cast at hw
      linear_combination (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1) * hw - (k : AdjoinRoot (X ^ n - 1 : ℤ[X])) * hu
    · rintro ⟨w, rfl⟩
      rw [hD, map_mul, map_pow, hψs, pow_two, DualNumber.eps_mul_eps, zero_mul,
        TrivSqZeroExt.snd_zero]

private theorem sec11f_finrank_tensor {M : Type*} [AddCommGroup M] (n : ℕ) (e : M ≃+ ZMod n)
    (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (ZMod p ⊗[ℤ] M) = if p ∣ n then 1 else 0 := by
  have hgen : ∀ m : M, ∃ k : ℤ, m = k • e.symm 1 := by
    intro m
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (e m)
    refine ⟨k, e.injective ?_⟩
    rw [map_zsmul, e.apply_symm_apply, ← hk, zsmul_one]
  have hcyc : ∀ w : ZMod p ⊗[ℤ] M, ∃ a : ZMod p, a • ((1 : ZMod p) ⊗ₜ[ℤ] e.symm 1) = w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a m =>
      obtain ⟨k, rfl⟩ := hgen m
      refine ⟨k • a, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, add_smul _ _ _⟩
  split_ifs with hp
  · have hne : ((1 : ZMod p) ⊗ₜ[ℤ] e.symm 1) ≠ 0 := by
      let cL : M →ₗ[ℤ] ZMod p :=
        ((ZMod.castHom hp (ZMod p)).toAddMonoidHom.comp e.toAddMonoidHom).toIntLinearMap
      intro h0
      have h1 := congrArg
        ((LinearMap.mul' ℤ (ZMod p)).comp (TensorProduct.map LinearMap.id cL)) h0
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.id_apply, one_mul, map_zero] at h1
      change (ZMod.castHom hp (ZMod p)) (e (e.symm 1)) = 0 at h1
      rw [e.apply_symm_apply, map_one] at h1
      exact one_ne_zero h1
    exact (finrank_eq_one_iff_of_ne_zero' _ hne).mpr hcyc
  · have : Subsingleton (ZMod p ⊗[ℤ] M) := by
      suffices h : ∀ w : ZMod p ⊗[ℤ] M, w = 0 from ⟨fun x y ↦ by rw [h x, h y]⟩
      intro w
      obtain ⟨a, rfl⟩ := hcyc w
      have hunit : (n : ZMod p) ≠ 0 := by
        rwa [Ne, CharP.cast_eq_zero_iff (ZMod p) p n]
      have hng : (n : ℤ) • e.symm 1 = 0 := by
        apply e.injective
        rw [map_zsmul, e.apply_symm_apply, map_zero, zsmul_one, Int.cast_natCast,
          ZMod.natCast_self]
      have h1 : (1 : ZMod p) ⊗ₜ[ℤ] e.symm 1 = 0 := by
        calc (1 : ZMod p) ⊗ₜ[ℤ] e.symm 1
            = ((n : ℤ) • (n : ZMod p)⁻¹) ⊗ₜ[ℤ] e.symm 1 := by
              rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hunit]
          _ = (n : ZMod p)⁻¹ ⊗ₜ[ℤ] ((n : ℤ) • e.symm 1) := TensorProduct.smul_tmul _ _ _
          _ = 0 := by rw [hng, TensorProduct.tmul_zero]
      rw [h1, smul_zero]
    exact Module.finrank_zero_of_subsingleton

end CyclotomicHelpers

section Cyclotomic

open Polynomial

/-- Paper: Complete Example III.3.2.2.8, p. 297, (III.3.2.2.8). `J_n / J_n² ≃ ℤ/nℤ`. -/
theorem cyclotomicCotangent_equiv (n : ℕ) (hn : 0 < n) :
    Nonempty ((RingHom.ker (cyclotomicAugmentation n)).Cotangent ≃+ ZMod n) := by
  have _ := hn
  obtain ⟨D, hD1, hD2⟩ := sec11f_cotangent_data n
  let f : RingHom.ker (cyclotomicAugmentation n) →+ ZMod n :=
    D.comp (RingHom.ker (cyclotomicAugmentation n)).subtype.toAddMonoidHom
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    have hmem : (k : AdjoinRoot (X ^ n - 1 : ℤ[X])) * (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) - 1) ∈
        RingHom.ker (cyclotomicAugmentation n) := by
      rw [cyclotomicAugmentation_ker]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact ⟨⟨_, hmem⟩, hD1 k⟩
  have hker : ((RingHom.ker (cyclotomicAugmentation n)).toCotangent.toAddMonoidHom).ker =
      f.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    exact (Ideal.toCotangent_eq_zero _ x).trans (hD2 x x.2).symm
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective _
    (RingHom.ker (cyclotomicAugmentation n)).toCotangent_surjective).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f hf))⟩

/-- Paper: Complete Example III.3.2.2.8, p. 297, (III.3.2.2.8). `dim_{𝔽_p}(𝔽_p ⊗ J_n/J_n²)` is `1` if `p ∣ n` and
`0` otherwise. -/
theorem cyclotomicCotangent_finrank (n : ℕ) (hn : 0 < n) (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (ZMod p ⊗[ℤ] (RingHom.ker (cyclotomicAugmentation n)).Cotangent) =
      if p ∣ n then 1 else 0 := by
  obtain ⟨e⟩ := cyclotomicCotangent_equiv n hn
  exact sec11f_finrank_tensor n e p

/-- Paper: Complete Example III.3.2.2.8, p. 297. At every level divisible by `p` the cotangent dimension equals
the number of archimedean places of `ℚ`. -/
theorem cyclotomicCotangent_finrank_eq_card_infinitePlace (n : ℕ) (hn : 0 < n) (p : ℕ)
    [Fact p.Prime] (hp : p ∣ n) :
    Module.finrank (ZMod p) (ZMod p ⊗[ℤ] (RingHom.ker (cyclotomicAugmentation n)).Cotangent) =
      Nat.card (InfinitePlace ℚ) := by
  have h := cyclotomicCotangent_finrank n hn p
  simp only [hp, ↓reduceIte] at h
  rw [h]
  exact (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩).symm

end Cyclotomic

end Masullo.ADIII
