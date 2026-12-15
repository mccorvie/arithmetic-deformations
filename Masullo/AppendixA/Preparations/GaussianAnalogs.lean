module

public import Masullo.PartI.Chapter1.Envelopes.PrimeAdjunction
public import Masullo.Foundations.DividedPowers.Factorial
public import Masullo.Foundations.Completion.Module
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.PowerSeries.Basic
import Masullo.AppendixA.Preparations.GaussianAnalogs_Imports

/-! Complete, Appendix A.

ADI v1, §2.1. We use the same integral polynomial base and asymmetric q-integers as ADII. -/

public section
noncomputable section
namespace Masullo.ADI

open Masullo.ADII Polynomial TauCeti
open scoped Pointwise
local notation "S" => Polynomial ℤ

/-- Paper: Complete Definition A.2.1.1, p. 458. The ideal defining the h-adic topology on an S-algebra. -/
@[expose] def hIdeal (A : Type*) [CommRing A] [Algebra S A] : Ideal A :=
  Ideal.span {algebraMap S A h}

/-- Paper: Complete Definition A.2.1.1, p. 458. The bar on a module element is its image modulo hN. -/
@[expose] def reduce {N : Type*} [AddCommGroup N] [Module S N] :
    N →ₗ[S] N ⧸ (hIdeal S • (⊤ : Submodule S N)) :=
  Submodule.mkQ _

/-- Paper: Complete Definition A.2.1.1, p. 458. The kernel of reduction is hN. -/
theorem reduce_ker (N : Type*) [AddCommGroup N] [Module S N] :
    LinearMap.ker (reduce (N := N)) = hIdeal S • (⊤ : Submodule S N) :=
  Submodule.ker_mkQ _

/-- Paper: Complete Definition A.2.1.1, p. 458. For every S-module, the completion is the
module of compatible residues at all positive precisions. The equivalence
identifies each projection with reduction modulo the indicated power of h. -/
theorem completion_sections (N : Type*) [AddCommGroup N] [Module S N] :
    let F : System S :=
      ⟨fun m ↦ hIdeal S ^ (m + 1), fun _ _ hij ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hij)⟩
    ∃ e : AdicCompletion (hIdeal S) N ≃ₗ[S] F.moduleLimit N,
      ∀ z m, (e z).val m = AdicCompletion.eval (hIdeal S) N (m + 1) z := by
  dsimp only
  let extend (z : (⟨fun m ↦ hIdeal S ^ (m + 1),
      fun _ _ hij ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hij)⟩ : System S).moduleLimit N
      ) (n : ℕ) : N ⧸ ((hIdeal S) ^ n • (⊤ : Submodule S N)) :=
    match n with
    | 0 => 0
    | m + 1 => z.val m
  have trivialLevel : Subsingleton (N ⧸ (hIdeal S ^ 0 • (⊤ : Submodule S N))) := by
    rw [pow_zero, one_smul]
    infer_instance
  refine ⟨{
    toFun := fun z ↦ ⟨fun m ↦ z.val (m + 1),
      fun m ↦ AdicCompletion.transitionMap_comp_eval_apply (hIdeal S) N (Nat.le_succ (m + 1)) z⟩
    invFun := fun z ↦ ⟨extend z, fun {m n} hmn ↦ ?_⟩
    left_inv := ?_
    right_inv := fun z ↦ Subtype.ext (funext fun _ ↦ rfl)
    map_add' := fun x y ↦ Subtype.ext (funext fun _ ↦ rfl)
    map_smul' := fun r x ↦ Subtype.ext (funext fun _ ↦ rfl) }, fun _ _ ↦ rfl⟩
  · symm
    exact Submodule.eq_factor_of_eq_factor_succ
      (fun _ _ ↦ Submodule.pow_smul_top_le (hIdeal S) N) (extend z)
      (fun k ↦ match k with
        | 0 => Subsingleton.elim _ _
        | k + 1 => (z.property k).symm) hmn
  · intro z
    exact AdicCompletion.ext fun n ↦ match n with
      | 0 => Subsingleton.elim _ _
      | _ + 1 => rfl

section

private theorem hIdeal_base : hIdeal S = Ideal.span {h} := by
  rw [hIdeal, Algebra.algebraMap_self_apply]

private def baseTranslate : S ≃+* S := (taylorEquiv (1 : ℤ)).toRingEquiv

private theorem baseTranslate_h : baseTranslate h = X := by
  calc
    baseTranslate h = taylor 1 h := DFunLike.congr_fun (coe_taylorEquiv (1 : ℤ)) h
    _ = X := by simpa only [h, map_one] using taylor_X_sub_C (1 : ℤ)

private theorem baseQuotient_mk_eq_iff (n : ℕ) (p q : S) :
    Ideal.Quotient.mk (hIdeal S ^ n) p = Ideal.Quotient.mk (hIdeal S ^ n) q ↔
    ∀ k < n, (baseTranslate p).coeff k = (baseTranslate q).coeff k := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, hIdeal_base, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← map_dvd_iff baseTranslate, map_pow, baseTranslate_h,
    map_sub, X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

private def baseResidue (n : ℕ) : PowerSeries ℤ →+* S ⧸ (hIdeal S ^ n) where
  toFun f := Ideal.Quotient.mk _ (baseTranslate.symm (PowerSeries.trunc n f))
  map_zero' := by simp only [map_zero]
  map_add' f g := by simp only [map_add]
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (hIdeal S ^ n)), baseQuotient_mk_eq_iff]
    intro k hk
    rw [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left hk,
      map_one baseTranslate, ← Polynomial.coe_one, Polynomial.coeff_coe]
  map_mul' f g := by
    rw [← map_mul, ← map_mul, baseQuotient_mk_eq_iff]
    intro k hk
    simp only [RingEquiv.apply_symm_apply]
    have hc := congrArg (fun p : S ↦ p.coeff k)
      (PowerSeries.trunc_trunc_mul_trunc (n := n) f g)
    simpa only [← Polynomial.coe_mul, PowerSeries.coeff_trunc,
      ite_eq_left hk, Polynomial.coeff_coe] using hc.symm

private theorem baseResidue_apply (n : ℕ) (f : PowerSeries ℤ) :
    baseResidue n f = Ideal.Quotient.mk _ (baseTranslate.symm (PowerSeries.trunc n f)) :=
  rfl

private theorem baseResidue_eq_mk_iff (n : ℕ) (f : PowerSeries ℤ) (p : S) :
    baseResidue n f = Ideal.Quotient.mk (hIdeal S ^ n) p ↔
    ∀ k < n, PowerSeries.coeff k f = (baseTranslate p).coeff k := by
  rw [baseResidue_apply, baseQuotient_mk_eq_iff]
  simp +contextual only [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left]

private theorem baseResidue_compatible {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (hIdeal S) hmn).comp (baseResidue n) = baseResidue m := by
  apply RingHom.ext
  intro f
  rw [RingHom.comp_apply, baseResidue_apply n, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, eq_comm, baseResidue_eq_mk_iff]
  intro k hk
  rw [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left (hk.trans_le hmn)]

private theorem baseEval_compatible (z : AdicCompletion (hIdeal S) S)
    {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.factorPow (hIdeal S) hmn (AdicCompletion.evalₐ (hIdeal S) n z) =
      AdicCompletion.evalₐ (hIdeal S) m z := by
  induction z using AdicCompletion.induction_on with
  | h x =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk (hIdeal S) hmn x

private theorem baseLift_bijective :
    Function.Bijective (AdicCompletion.liftRingHom (hIdeal S) baseResidue baseResidue_compatible) := by
  constructor
  · intro f g hfg
    apply PowerSeries.ext
    intro k
    have hk := congrArg (AdicCompletion.evalₐ (hIdeal S) (k + 1)) hfg
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_liftRingHom,
      baseResidue_apply (k + 1) g, baseResidue_eq_mk_iff] at hk
    simpa only [RingEquiv.apply_symm_apply, PowerSeries.coeff_trunc, ite_eq_left k.lt_succ_self]
      using hk k k.lt_succ_self
  · intro z
    choose p hp using fun n : ℕ ↦
      Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal S) n z)
    refine ⟨PowerSeries.mk (fun k ↦ (baseTranslate (p (k + 1))).coeff k), ?_⟩
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, ← hp n, baseResidue_eq_mk_iff]
    intro k hk
    rw [PowerSeries.coeff_mk]
    have hkn : k + 1 ≤ n := hk
    have hres := baseEval_compatible z hkn
    rw [← hp n, ← hp (k + 1), Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
      baseQuotient_mk_eq_iff] at hres
    exact (hres k k.lt_succ_self).symm

end

/-- Paper: Complete Definition A.2.1.1, p. 458. The completion of the base identifies h with the
power series variable in ℤ⟦h⟧. -/
theorem completion_base :
    ∃ e : AdicCompletion (hIdeal S) S ≃+* PowerSeries ℤ,
      e (algebraMap S _ h) = PowerSeries.X := by
  let lift := AdicCompletion.liftRingHom (hIdeal S) baseResidue baseResidue_compatible
  let e := RingEquiv.ofBijective lift baseLift_bijective
  refine ⟨e.symm, e.injective ?_⟩
  rw [RingEquiv.apply_symm_apply]
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of]
  dsimp only [e, RingEquiv.ofBijective_apply, lift]
  rw [AdicCompletion.evalₐ_liftRingHom]
  symm
  rw [baseResidue_eq_mk_iff, baseTranslate_h]
  rw [← Polynomial.coe_X]
  exact fun k _ ↦ Polynomial.coeff_coe (X : S) k

/-- Paper: Complete Definition A.2.1.1, p. 458. Regularity and reduction on the free rank-one module. -/
theorem regular_base_witness :
    IsSMulRegular S h ∧ (reduce (N := S)) h = 0 ∧ (reduce (N := S)) 1 ≠ 0 := by
  have hh : h = X - C (1 : ℤ) := by rw [h, map_one]
  have hker : LinearMap.ker (reduce (N := S)) = hIdeal S :=
    (reduce_ker S).trans (Ideal.mul_top _)
  refine ⟨IsSMulRegular.of_ne_zero (hh ▸ X_sub_C_ne_zero _), ?_, ?_⟩
  · rw [← LinearMap.mem_ker, hker, hIdeal_base]
    exact Ideal.subset_span (Set.mem_singleton h)
  · intro hzero
    have hone := LinearMap.mem_ker.mpr hzero
    rw [hker, hIdeal_base, Ideal.mem_span_singleton, hh, dvd_iff_isRoot, IsRoot, eval_one] at hone
    exact one_ne_zero hone

/-- Paper: Complete Definition A.2.1.1, p. 458. The classical PD completion uses the
factorial multiple of the divided-power filtration at every level. -/
theorem pd_neighborhood {A : Type*} [CommRing A] {J : Ideal A}
    (γ : DividedPowers J) (n : ℕ) :
    (pdSystem γ).level n = (n.factorial : A) • γ.pdFiltration n :=
  rfl

/-- Paper: Complete Definition A.2.1.2, p. 459. Exact monic polynomial division gives the printed
factorial quotient in ℤ[q]. Coefficients outside the triangle are zero. -/
def gaussian (n j : ℕ) : S :=
  if j ≤ n then (d n).divByMonic (d j * d (n - j)) else 0

section

private theorem qInt_add (j k : ℕ) : qInt (j + k) = qInt j + X ^ j * qInt k := by
  simp only [qInt_eq_sum, Finset.sum_range_add, Finset.mul_sum, pow_add]

private theorem d_succ (n : ℕ) : d (n + 1) = d n * qInt (n + 1) := by
  simp only [d_eq_prod, Finset.prod_range_succ]

private theorem d_monic (n : ℕ) : (d n).Monic := by
  rw [d_eq_prod]
  exact monic_prod_of_monic _ _ fun i _ ↦ by
    rw [qInt_eq_sum]
    exact monic_geom_sum_X i.succ_ne_zero

private theorem gaussian_eq_of_clears {n j : ℕ} {c : S} (hj : j ≤ n)
    (hc : c * (d j * d (n - j)) = d n) : gaussian n j = c := by
  rw [gaussian, ite_eq_left hj, ← hc, mul_comm c,
    mul_divByMonic_cancel_left _ ((d_monic j).mul (d_monic (n - j)))]

private theorem gaussian_zero_right (n : ℕ) : gaussian n 0 = 1 :=
  gaussian_eq_of_clears (Nat.zero_le n) (by rw [d_zero, Nat.sub_zero, one_mul, one_mul])

private theorem gaussian_self (n : ℕ) : gaussian n n = 1 :=
  gaussian_eq_of_clears le_rfl (by rw [Nat.sub_self, d_zero, mul_one, one_mul])

private theorem gaussian_pascal_clears {n j : ℕ} {a b : S} (hj : j < n)
    (ha : a * (d j * d (n - j)) = d n)
    (hb : b * (d (j + 1) * d (n - (j + 1))) = d n) :
    (a + X ^ (j + 1) * b) * (d (j + 1) * d (n - j)) = d (n + 1) := by
  have hsplit : n - (j + 1) + 1 = n - j := by omega
  have hfactor : d (n - j) = d (n - (j + 1)) * qInt (n - j) := by
    simpa only [hsplit] using d_succ (n - (j + 1))
  calc
    _ = a * (d (j + 1) * d (n - j)) + X ^ (j + 1) * b * (d (j + 1) * d (n - j)) := by
      rw [add_mul]
    _ = (a * (d j * d (n - j))) * qInt (j + 1) +
          X ^ (j + 1) * (b * (d (j + 1) * d (n - (j + 1)))) * qInt (n - j) := by
      congr 1
      · rw [d_succ j]
        ring
      · rw [hfactor]
        ring
    _ = d n * qInt (j + 1 + (n - j)) := by rw [ha, hb, qInt_add (j + 1) (n - j)]; ring
    _ = d (n + 1) := by rw [show j + 1 + (n - j) = n + 1 by omega, d_succ n]

end

/-- Paper: Complete Definition A.2.1.2, p. 459. The denominator clears exactly, including at the endpoints. -/
theorem gaussian_mul_factorials {n j : ℕ} (hj : j ≤ n) :
    gaussian n j * (d j * d (n - j)) = d n := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp only [gaussian_self, Nat.sub_zero, d_zero, mul_one]
  | succ n ih =>
    cases j with
    | zero => simp only [gaussian_zero_right, d_zero, Nat.sub_zero, one_mul]
    | succ j =>
      by_cases hjn : j < n
      · have hclear := gaussian_pascal_clears hjn (ih hjn.le) (ih hjn)
        have hquot := gaussian_eq_of_clears hj (by
          simpa only [Nat.succ_sub_succ_eq_sub] using hclear)
        rw [hquot, Nat.succ_sub_succ_eq_sub]
        exact hclear
      · have htop : j = n := by omega
        subst j
        simp only [gaussian_self, Nat.sub_self, d_zero, one_mul, mul_one]

/-- Paper: Complete Definition A.2.1.2, p. 459. A nonconstant Gaussian coefficient. -/
theorem gaussian_two_one : gaussian 2 1 = 1 + X := by
  apply gaussian_eq_of_clears (by decide)
  have hd : d 1 = 1 := by
    rw [d_succ 0, d_zero, one_mul, qInt_eq_sum, Finset.sum_range_one, pow_zero]
  rw [show 2 - 1 = 1 by decide, d_succ 1, hd, mul_one, one_mul, qInt_eq_sum,
    Finset.sum_range_succ _ 1, Finset.sum_range_one, pow_zero, pow_one, mul_one]

/-- Paper: Complete Lemma A.2.1.3, p. 459. The q-integer specializes at one. -/
theorem qInt_eval_one (n : ℕ) : (qInt n).eval 1 = n := by
  rw [qInt_eq_sum]
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

/-- Paper: Complete Lemma A.2.1.3, p. 459. The q-factorial specializes at one. -/
theorem factorial_eval_one (n : ℕ) : (d n).eval 1 = n.factorial := by
  induction n with
  | zero => rw [d_zero, eval_one, Nat.factorial_zero, Nat.cast_one]
  | succ n ih =>
    rw [d_succ n, eval_mul, ih, qInt_eval_one, Nat.factorial_succ, Nat.cast_mul, mul_comm]

section

private theorem gaussian_of_lt {n j : ℕ} (h : n < j) : gaussian n j = 0 := by
  rw [gaussian, ite_eq_right (Nat.not_le_of_lt h)]

end

/-- Paper: Complete Lemma A.2.1.3, p. 459. The Gaussian coefficient specializes at one. -/
theorem gaussian_eval_one (n j : ℕ) : (gaussian n j).eval 1 = n.choose j := by
  by_cases hj : j ≤ n
  · have hprod := congrArg (eval (1 : ℤ)) (gaussian_mul_factorials hj)
    simp only [eval_mul, factorial_eval_one] at hprod
    have hchoose : (n.choose j : ℤ) * ((j.factorial : ℤ) * ((n - j).factorial : ℤ)) =
        n.factorial := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    exact mul_right_cancel₀
      (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero)) (hprod.trans hchoose.symm)
  · have hlt := Nat.lt_of_not_ge hj
    rw [gaussian_of_lt hlt, eval_zero, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

section

private theorem gaussian_pascal {n j : ℕ} (hj : j < n) :
    gaussian (n + 1) (j + 1) = gaussian n j + X ^ (j + 1) * gaussian n (j + 1) := by
  apply gaussian_eq_of_clears (Nat.succ_le_succ hj.le)
  rw [Nat.succ_sub_succ_eq_sub]
  exact gaussian_pascal_clears hj (gaussian_mul_factorials hj.le) (gaussian_mul_factorials hj)

private theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]

private def gaussianSummand {A : Type*} [CommRing A] [Algebra S A] (x y : A) (n j : ℕ) : A :=
  algebraMap S A X ^ ((n - j).choose 2) * algebraMap S A (gaussian n j) * x ^ j * y ^ (n - j)

private theorem gaussianSummand_zero_succ {A : Type*} [CommRing A] [Algebra S A]
    (x y : A) (n : ℕ) : gaussianSummand x y (n + 1) 0 =
    gaussianSummand x y n 0 * (algebraMap S A X ^ n * y) := by
  simp only [gaussianSummand, Nat.sub_zero, gaussian_zero_right, map_one, mul_one,
    pow_zero, choose_two_succ, pow_add, pow_succ y]
  ring

private theorem gaussianSummand_succ {A : Type*} [CommRing A] [Algebra S A]
    (x y : A) {n j : ℕ} (hj : j ≤ n) :
    gaussianSummand x y (n + 1) (j + 1) =
      gaussianSummand x y n j * x +
      gaussianSummand x y n (j + 1) * (algebraMap S A X ^ n * y) := by
  rcases hj.eq_or_lt with heq | hlt
  · subst j
    simp only [gaussianSummand, gaussian_self, gaussian_of_lt n.lt_succ_self, Nat.sub_self,
      Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, map_one, map_zero, one_mul,
      mul_one, mul_zero, zero_mul, add_zero, pow_succ x]
  · simp only [gaussianSummand, Nat.succ_sub_succ_eq_sub, gaussian_pascal hlt,
      map_add, map_mul, map_pow]
    set q : A := algebraMap S A X
    have hsub : n - j = n - (j + 1) + 1 := by omega
    have hexp : (n - j).choose 2 + (j + 1) = (n - (j + 1)).choose 2 + n := by
      rw [hsub, choose_two_succ]
      omega
    have hq : q ^ (n - j).choose 2 * q ^ (j + 1) = q ^ (n - (j + 1)).choose 2 * q ^ n := by
      rw [← pow_add, ← pow_add, hexp]
    have hy : y ^ (n - j) = y ^ (n - (j + 1)) * y := by rw [hsub, pow_succ]
    calc
      _ = q ^ (n - j).choose 2 * algebraMap S A (gaussian n j) * x ^ (j + 1) * y ^ (n - j) +
          (q ^ (n - j).choose 2 * q ^ (j + 1)) * algebraMap S A (gaussian n (j + 1)) *
            x ^ (j + 1) * y ^ (n - j) := by ring
      _ = _ := by rw [hq, hy, pow_succ x]; ring

end

/-- Paper: Complete Lemma A.2.1.3, p. 459. In the coefficient of xʲyⁿ⁻ʲ, the
extra power of q has exponent (n−j choose 2). -/
theorem gaussian_product {A : Type*} [CommRing A] [Algebra S A] (x y : A) (n : ℕ) :
    ∏ i ∈ Finset.range n, (x + algebraMap S A X ^ i * y) =
      ∑ j ∈ Finset.range (n + 1),
        algebraMap S A (X ^ ((n - j).choose 2) * gaussian n j) * x ^ j * y ^ (n - j) := by
  simp only [map_mul, map_pow]
  change _ = ∑ j ∈ Finset.range (n + 1), gaussianSummand x y n j
  induction n with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.zero_add, Finset.sum_range_one, gaussianSummand, Nat.sub_self,
      gaussian_self, Nat.choose_eq_zero_of_lt (by decide : 0 < 2), map_one, pow_zero, one_mul]
  | succ n ih =>
    let z := algebraMap S A X ^ n * y
    have outside : gaussianSummand x y n (n + 1) = 0 := by
      simp only [gaussianSummand, gaussian_of_lt n.lt_succ_self, map_zero, mul_zero, zero_mul]
    have shift : (∑ j ∈ Finset.range (n + 1), gaussianSummand x y n j * z) =
        (∑ j ∈ Finset.range (n + 1), gaussianSummand x y n (j + 1) * z) +
          gaussianSummand x y n 0 * z := by
      rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n, outside, zero_mul, add_zero]
    rw [Finset.prod_range_succ, ih]
    change (∑ j ∈ Finset.range (n + 1), gaussianSummand x y n j) * (x + z) = _
    rw [mul_add, Finset.sum_mul, Finset.sum_mul, shift, ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' _ (n + 1), gaussianSummand_zero_succ]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ (gaussianSummand_succ x y
      (Finset.mem_range_succ_iff.mp hj)).symm

end Masullo.ADI
