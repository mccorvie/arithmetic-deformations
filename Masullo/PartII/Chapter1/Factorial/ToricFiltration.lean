module

public import Masullo.PartII.Chapter3.PrimeBase.UniversalEnvelope
public import Masullo.Bridges.Stacks.Envelope
public import Masullo.Foundations.Completion.Colon
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartII.Chapter1.Factorial.ToricFiltration_Imports

/-! Complete, Part II, Chapter 1.

ADIV v1, §2.2. The factorial ideal and the levelwise toric comparison. -/

public section
noncomputable section
namespace Masullo.ADIV

open TauCeti CategoryTheory Crystalline
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)

/-- Paper: ADIV Definition 2.2.1, p. 12. Index (p,j) represents the positive
prime power p^(j+1) at most n. The set is empty at n = 0 and n = 1. -/
@[expose] def factorialIndices (n : ℕ) : Finset (Nat.Primes × ℕ) :=
  ((Finset.subtype Nat.Prime (Finset.range (n+1))).product (Finset.range n)).filter
    fun i => i.1.val ^ (i.2 + 1) ≤ n

/-- Paper: ADIV Definition 2.2.1, p. 12. The orientation-independent factorial
ideal. The Adams operation at p^j is the j-fold iterate of φₚ. -/
@[expose] def factorialIdeal (G : GlobalPrism A) (n : ℕ) : Ideal A :=
  ∏ i ∈ factorialIndices n,
    ((G.J i.1).map (G.special.adamsRingHom (pow_ne_zero i.2 i.1.property.ne_zero))) ^
      (n / i.1.val ^ (i.2 + 1))

/-- Paper: ADIV Definition 2.2.1, p. 12. The oriented generator bₙ uses the
same multiplicities as the ideal product. -/
@[expose] def Normalization.factorialGenerator (n : ℕ) : A :=
  ∏ i ∈ factorialIndices n, N.denom i.1 i.2 ^ (n / i.1.val ^ (i.2 + 1))

section

private theorem adams_pow_eq_iterate {A : Type u} [CommRing A] (G : GlobalPrism A)
    (p : Nat.Primes) (j : ℕ) (x : A) :
    G.special.adamsRingHom (pow_ne_zero j p.property.ne_zero) x = (G.phi p)^[j] x := by
  induction j with
  | zero =>
    rw [G.special.coe_adamsRingHom, pow_zero, PreLambdaStructure.adams_one,
      AddMonoidHom.id_apply, Function.iterate_zero_apply]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, G.special.coe_adamsRingHom, GlobalPrism.phi,
      G.special.coe_adamsRingHom, G.special.coe_adamsRingHom, G.special.adams_adams, pow_succ']

private theorem map_J_adams_pow {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (j : ℕ) :
    (G.J p).map (G.special.adamsRingHom (pow_ne_zero j p.property.ne_zero)) =
      Ideal.span {N.denom p j} := by
  rw [← N.generates p, Ideal.map_span, Set.image_singleton, adams_pow_eq_iterate,
    Normalization.denom]

private theorem isLeftRegular_of_mk_regular {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) {a : A}
    (ha : IsLeftRegular (Ideal.Quotient.mk G.I a)) : IsLeftRegular a := by
  have hzero : ∀ x : A, a * x = 0 → x = 0 := by
    intro x hx
    rcases N.principal with hbot | ⟨h, hh, hI⟩
    · have hmk : Ideal.Quotient.mk G.I a * Ideal.Quotient.mk G.I x =
          Ideal.Quotient.mk G.I a * 0 := by
        rw [← map_mul, hx, map_zero, mul_zero]
      have hmem : x ∈ G.I := Ideal.Quotient.eq_zero_iff_mem.mp (ha hmk)
      rwa [hbot, Ideal.mem_bot] at hmem
    · have hpow : ∀ k : ℕ, x ∈ G.I ^ k := by
        intro k
        induction k with
        | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ k ih =>
          rw [hI, Ideal.span_singleton_pow] at ih ⊢
          obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ih
          have hay : a * y = 0 := by
            apply (hh.pow k).eq_iff.mp
            calc
              h ^ k * (a * y) = a * (h ^ k * y) := by ring
              _ = a * x := by rw [← hy]
              _ = 0 := hx
              _ = h ^ k * 0 := (mul_zero _).symm
          have hmk : Ideal.Quotient.mk G.I a * Ideal.Quotient.mk G.I y =
              Ideal.Quotient.mk G.I a * 0 := by
            rw [← map_mul, hay, map_zero, mul_zero]
          have hymem : y ∈ Ideal.span {h} := hI ▸ Ideal.Quotient.eq_zero_iff_mem.mp (ha hmk)
          obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hymem
          exact Ideal.mem_span_singleton.mpr ⟨z, by rw [hy, pow_succ, mul_assoc]⟩
      have hH := N.complete.toIsHausdorff
      refine hH.haus' x fun k => ?_
      rw [SModEq.zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
        Ideal.map_id]
      exact hpow k
  intro x y hxy
  dsimp only at hxy
  exact sub_eq_zero.mp (hzero (x - y) (by rw [mul_sub, hxy, sub_self]))

private theorem isLeftRegular_natCast_quot {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) {m : ℕ} (hm : m ≠ 0) :
    IsLeftRegular (m : A ⧸ G.I) := by
  intro x y hxy
  dsimp only at hxy
  have hsmul : m • x = m • y := by simpa only [nsmul_eq_mul] using hxy
  exact N.torsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hm (AddCommute.all x y) hsmul

private theorem mk_denom {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (N.denom p j) = (p.val : A ⧸ G.I) := by
  induction j with
  | zero => exact N.residue p
  | succ j ih =>
    rw [Normalization.denom, Function.iterate_succ_apply']
    have hsub : N.denom p j - (p.val : A) ∈ G.I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, ih, map_natCast, sub_self]
    have hphi : G.phi p (N.denom p j - (p.val : A)) ∈ G.I :=
      N.adams_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ hsub)
    have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hphi
    rw [map_sub, map_natCast, map_sub, map_natCast, sub_eq_zero] at hzero
    exact hzero

private theorem denom_isLeftRegular {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (j : ℕ) : IsLeftRegular (N.denom p j) := by
  apply isLeftRegular_of_mk_regular N
  rw [mk_denom]
  exact isLeftRegular_natCast_quot N p.property.ne_zero

private theorem factorialGenerator_isLeftRegular {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (n : ℕ) : IsLeftRegular (N.factorialGenerator n) := by
  rw [Normalization.factorialGenerator]
  refine Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb => ha.mul hb) isRegular_one.left ?_
  intro i _
  exact (denom_isLeftRegular N i.1 i.2).pow _

private theorem mem_factorialIndices {n : ℕ} {i : Nat.Primes × ℕ} :
    i ∈ factorialIndices n ↔ i.1.val < n + 1 ∧ i.2 < n ∧ i.1.val ^ (i.2 + 1) ≤ n := by
  let S : Finset Nat.Primes := Finset.subtype Nat.Prime (Finset.range (n + 1))
  have hfi : factorialIndices n =
      (S ×ˢ Finset.range n).filter (fun i : Nat.Primes × ℕ => i.1.val ^ (i.2 + 1) ≤ n) := rfl
  rw [hfi, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have hS : i.1 ∈ S ↔ i.1.val < n + 1 :=
    (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (n + 1))
      (a := (⟨i.1.val, i.1.property⟩ : Subtype Nat.Prime))).trans Finset.mem_range
  rw [hS]
  tauto

private theorem factorialIndices_mono : Monotone factorialIndices := by
  intro m n hmn i hi
  rw [mem_factorialIndices] at hi ⊢
  exact ⟨by omega, by omega, hi.2.2.trans hmn⟩

private theorem prod_factorialIndices_nat (n : ℕ) :
    ∏ i ∈ factorialIndices n, i.1.val ^ (n / i.1.val ^ (i.2 + 1)) = n.factorial := by
  let S : Finset Nat.Primes := Finset.subtype Nat.Prime (Finset.range (n + 1))
  have h1 : ∀ p : Nat.Primes, p.val < n + 1 →
      (∏ j ∈ (Finset.range n).filter (fun j => p.val ^ (j + 1) ≤ n),
        p.val ^ (n / p.val ^ (j + 1))) = p.val ^ (n.factorial.factorization p.val) := by
    intro p _
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hlog : Nat.log p.val n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p.val n)
    have hfac : n.factorial.factorization p.val =
        ∑ j ∈ Finset.Ico 1 (n + 1), n / p.val ^ j := by
      rw [← Nat.multiplicity_eq_factorization p.property]
      exact multiplicity_eq_of_emultiplicity_eq_some
        (Nat.Prime.emultiplicity_factorial p.property hlog)
    rw [hfac, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j => p.val ^ (j + 1) ≤ n)]
    have hzero : ∑ j ∈ (Finset.range n).filter (fun j => ¬ p.val ^ (j + 1) ≤ n),
        n / p.val ^ (j + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact Nat.div_eq_of_lt (not_le.mp (Finset.mem_filter.mp hj).2)
    rw [hzero, add_zero]
  have hprod : ∏ i ∈ factorialIndices n, i.1.val ^ (n / i.1.val ^ (i.2 + 1)) =
      ∏ p ∈ S,
        ∏ j ∈ (Finset.range n).filter (fun j => p.val ^ (j + 1) ≤ n),
          p.val ^ (n / p.val ^ (j + 1)) := by
    have hfi : factorialIndices n =
        (S ×ˢ Finset.range n).filter (fun i : Nat.Primes × ℕ => i.1.val ^ (i.2 + 1) ≤ n) := rfl
    rw [hfi]
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (S ×ˢ Finset.range n)
      (fun i : Nat.Primes × ℕ => i.1.val ^ (i.2 + 1) ≤ n)
      (fun i : Nat.Primes × ℕ => i.1.val ^ (n / i.1.val ^ (i.2 + 1)))
    have hrest : ∏ i ∈ (S ×ˢ Finset.range n).filter
        (fun i : Nat.Primes × ℕ => ¬ i.1.val ^ (i.2 + 1) ≤ n),
        i.1.val ^ (n / i.1.val ^ (i.2 + 1)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Nat.div_eq_of_lt (not_le.mp (Finset.mem_filter.mp hi).2), pow_zero]
    rw [hrest, mul_one] at hsplit
    rw [hsplit, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro p _
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun j => p.val ^ (j + 1) ≤ n)]
    have hrest' : ∏ j ∈ (Finset.range n).filter (fun j => ¬ p.val ^ (j + 1) ≤ n),
        p.val ^ (n / p.val ^ (j + 1)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [Nat.div_eq_of_lt (not_le.mp (Finset.mem_filter.mp hj).2), pow_zero]
    rw [hrest', mul_one]
  rw [hprod]
  trans (∏ p ∈ S, p.val ^ (n.factorial.factorization p.val))
  · apply Finset.prod_congr rfl
    intro p hp
    exact h1 p (Finset.mem_range.mp (Finset.mem_subtype.mp hp))
  · have hsub : ∏ p ∈ S, p.val ^ (n.factorial.factorization p.val) =
        ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (n.factorial.factorization p) := by
      refine Finset.prod_bij (fun p _ => p.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp, p.property⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext h
      · intro p hp
        obtain ⟨hr, hp'⟩ := Finset.mem_filter.mp hp
        exact ⟨⟨p, hp'⟩, Finset.mem_subtype.mpr hr, rfl⟩
    rw [hsub]
    have hsupp : n.factorial.factorization.support ⊆
        (Finset.range (n + 1)).filter Nat.Prime := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      have hpr : Nat.Prime p := hp.1
      have hle : p ≤ n := by
        have hdvd : p ∣ n.factorial := hp.2.1
        clear hp hsub hprod h1 S
        induction n with
        | zero => exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (not_le_of_gt hpr.one_lt)
        | succ m ih =>
          rw [Nat.factorial_succ] at hdvd
          rcases hpr.dvd_mul.mp hdvd with h1 | h2
          · exact Nat.le_of_dvd (Nat.succ_pos m) h1
          · exact (ih h2).trans (Nat.le_succ m)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩
    rw [← Finset.prod_subset hsupp (fun p _ hp => by
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
    exact Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)

private theorem mk_factorialGenerator {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (n : ℕ) :
    Ideal.Quotient.mk G.I (N.factorialGenerator n) = (n.factorial : A ⧸ G.I) := by
  rw [Normalization.factorialGenerator, map_prod]
  have hcast : ∏ i ∈ factorialIndices n,
      Ideal.Quotient.mk G.I (N.denom i.1 i.2 ^ (n / i.1.val ^ (i.2 + 1))) =
      ((∏ i ∈ factorialIndices n, i.1.val ^ (n / i.1.val ^ (i.2 + 1)) : ℕ) : A ⧸ G.I) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, mk_denom, Nat.cast_pow]
  rw [hcast, prod_factorialIndices_nat]

end

/-- Paper: Complete Lemma II.1.4.1.2, p. 147. The chosen product generates the factorial ideal. -/
theorem factorialIdeal_eq_span (n : ℕ) :
    factorialIdeal G n = Ideal.span {N.factorialGenerator n} := by
  rw [factorialIdeal, Normalization.factorialGenerator, ← Ideal.prod_span_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_J_adams_pow N i.1 i.2, Ideal.span_singleton_pow]

/-- Paper: Complete Lemma II.1.4.1.2, p. 147. Each factorial ideal defines an effective Cartier divisor. -/
theorem factorialIdeal_cartier (_N : Normalization G) (n : ℕ) :
    Module.Invertible A (factorialIdeal G n) := by
  rw [factorialIdeal_eq_span _N n]
  let f := LinearMap.toSpanSingleton A A (_N.factorialGenerator n)
  have hf : Function.Injective f := by
    intro x y hxy
    have hmul : _N.factorialGenerator n * x = _N.factorialGenerator n * y := by
      simpa only [f, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using hxy
    exact factorialGenerator_isLeftRegular _N n hmul
  have hr : LinearMap.range f = Ideal.span {_N.factorialGenerator n} :=
    LinearMap.range_toSpanSingleton _
  exact Module.Invertible.congr (LinearEquiv.ofInjective f hf ≪≫ₗ LinearEquiv.ofEq _ _ hr)

/-- Paper: Complete Lemma II.1.4.1.2, p. 147. The weighted ideals decrease with the order. -/
theorem factorialIdeal_antitone (_N : Normalization G) : Antitone (factorialIdeal G) := by
  intro m n hmn
  rw [factorialIdeal_eq_span _N m, factorialIdeal_eq_span _N n,
    Ideal.span_singleton_le_span_singleton]
  rw [Normalization.factorialGenerator, Normalization.factorialGenerator]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
    pow_dvd_pow _ (Nat.div_le_div_right hmn)).trans ?_
  exact Finset.prod_dvd_prod_of_subset _ _ _ (factorialIndices_mono hmn)

/-- Paper: Complete Lemma II.1.4.1.2, p. 147. On the integral special fibre the factorial
ideal becomes the principal ideal of the ordinary factorial, including order zero. -/
theorem factorialIdeal_specialFibre (_N : Normalization G) (n : ℕ) :
    (factorialIdeal G n).map (Ideal.Quotient.mk G.I) = Ideal.span {(n.factorial : A ⧸ G.I)} := by
  rw [factorialIdeal_eq_span _N n, Ideal.map_span, Set.image_singleton, mk_factorialGenerator]

section

private theorem cyclotomic_phi_q (G : GlobalPrism (PowerSeries ℤ))
    (hφ : ∀ (p : Nat.Primes) (f : PowerSeries ℤ),
      G.phi p f = PowerSeries.subst ((1 + PowerSeries.X) ^ p.val - 1) f)
    (p : Nat.Primes) :
    G.phi p (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ p.val := by
  have hs : PowerSeries.HasSubst ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      show PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) = 0
      simp only [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero,
        one_pow, sub_self])
  rw [hφ p, PowerSeries.subst_add hs, PowerSeries.subst_X hs]
  have h1 : PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) (1 : PowerSeries ℤ) = 1 := by
    rw [← map_one (PowerSeries.C (R := ℤ)), PowerSeries.subst_C]
    exact map_one _
  rw [h1, add_sub_cancel]

private theorem cyclotomic_phi_iterate_q (G : GlobalPrism (PowerSeries ℤ))
    (hφ : ∀ (p : Nat.Primes) (f : PowerSeries ℤ),
      G.phi p f = PowerSeries.subst ((1 + PowerSeries.X) ^ p.val - 1) f)
    (p : Nat.Primes) (j : ℕ) :
    (G.phi p)^[j] (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ (p.val ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, cyclotomic_phi_q G hφ p, ← pow_mul, pow_succ']

private theorem cyclotomic_phi_iterate_qInteger (G : GlobalPrism (PowerSeries ℤ))
    (hφ : ∀ (p : Nat.Primes) (f : PowerSeries ℤ),
      G.phi p f = PowerSeries.subst ((1 + PowerSeries.X) ^ p.val - 1) f)
    (p : Nat.Primes) (j : ℕ) :
    (G.phi p)^[j] (QCrys.qInteger (1 + PowerSeries.X) p.val) =
      Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ)
        (Polynomial.cyclotomic (p.val ^ (j + 1)) ℤ) := by
  rw [← adams_pow_eq_iterate G p j, QCrys.map_qInteger, adams_pow_eq_iterate G p j,
    cyclotomic_phi_iterate_q G hφ p j,
    Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum, QCrys.qInteger_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_pow, Polynomial.aeval_X]

private theorem constantCoeff_aeval_one_add_X (f : Polynomial ℤ) :
    PowerSeries.constantCoeff (Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ) f) =
      Polynomial.eval 1 f := by
  have h : (PowerSeries.constantCoeff (R := ℤ)).comp
      (Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ)).toRingHom =
      Polynomial.evalRingHom (1 : ℤ) := by
    apply Polynomial.ringHom_ext
    · intro z; simp
    · simp
  exact RingHom.congr_fun h f

private theorem qFactorial_eq_prod_cyclotomic (n : ℕ) :
    qFactorial (1 + PowerSeries.X : PowerSeries ℤ) n =
      ∏ d ∈ Finset.Icc 2 n,
        (Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ) (Polynomial.cyclotomic d ℤ)) ^ (n / d) := by
  let f : ℕ → PowerSeries ℤ := fun d =>
    Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ) (Polynomial.cyclotomic d ℤ)
  rw [QCrys.qFactorial_eq_prod_range_qInteger]
  have hq : ∀ m ∈ Finset.range n,
      QCrys.qInteger (1 + PowerSeries.X : PowerSeries ℤ) (m + 1) =
        ∏ d ∈ (m + 1).divisors.erase 1, f d := by
    intro m _
    have hpoly := congrArg (Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ))
      (Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos m) ℤ)
    rw [map_prod, map_sum] at hpoly
    rw [QCrys.qInteger_eq_sum]
    change ∑ i ∈ Finset.range (m + 1), (1 + PowerSeries.X : PowerSeries ℤ) ^ i =
      ∏ d ∈ (m + 1).divisors.erase 1,
        Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ) (Polynomial.cyclotomic d ℤ)
    rw [hpoly]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_pow, Polynomial.aeval_X]
  rw [Finset.prod_congr rfl hq]
  have hswap : ∏ m ∈ Finset.range n, ∏ d ∈ (m + 1).divisors.erase 1, f d =
      ∏ d ∈ Finset.Icc 2 n, ∏ m ∈ (Finset.range n).filter (fun m => d ∣ m + 1), f d := by
    trans (∏ m ∈ Finset.range n, ∏ d ∈ (Finset.Icc 2 n).filter (fun d => d ∣ m + 1), f d)
    · apply Finset.prod_congr rfl
      intro m hm
      congr 1
      ext d
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range] at hm ⊢
      constructor
      · rintro ⟨hd1, hdvd, _⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos m)
        have hdle : d ≤ n := (Nat.le_of_dvd (Nat.succ_pos m) hdvd).trans (Nat.succ_le_of_lt hm)
        exact ⟨⟨by omega, hdle⟩, hdvd⟩
      · rintro ⟨⟨hd2, _⟩, hdvd⟩
        exact ⟨by omega, hdvd, Nat.succ_ne_zero m⟩
    · rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨m, d⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx ⊢
        exact ⟨hx.2.1, hx.1, hx.2.2⟩
      · rintro ⟨m₁, d₁⟩ _ ⟨m₂, d₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · rintro ⟨d, m⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_filter] at hy
        exact ⟨⟨m, d⟩, Finset.mem_sigma.mpr ⟨hy.2.1, Finset.mem_filter.mpr ⟨hy.1, hy.2.2⟩⟩, rfl⟩
  rw [hswap]
  apply Finset.prod_congr rfl
  intro d hd
  rw [Finset.prod_const]
  congr 1
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd0 : 0 < d := by omega
  have hcard : ((Finset.range n).filter (fun m => d ∣ m + 1)).card = (Finset.range (n / d)).card := by
    refine Finset.card_bij (fun m _ => (m + 1) / d - 1) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      have hpos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hm.2) hd0
      have hle : (m + 1) / d ≤ n / d := Nat.div_le_div_right (Nat.succ_le_of_lt hm.1)
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      have hpos₁ : 0 < (m₁ + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m₁) hm₁.2) hd0
      have hpos₂ : 0 < (m₂ + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m₂) hm₂.2) hd0
      have hdiv : (m₁ + 1) / d = (m₂ + 1) / d := by omega
      have heq : m₁ + 1 = m₂ + 1 := by
        rw [← Nat.mul_div_cancel' hm₁.2, hdiv, Nat.mul_div_cancel' hm₂.2]
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨d * (k + 1) - 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hpos : 0 < d * (k + 1) := Nat.mul_pos hd0 (Nat.succ_pos k)
        have hle : d * (k + 1) ≤ n :=
          (Nat.mul_le_mul_left d (Nat.succ_le_of_lt hk)).trans (Nat.mul_div_le n d)
        exact ⟨by omega, by rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right d (k + 1)⟩
      · have hpos : 0 < d * (k + 1) := Nat.mul_pos hd0 (Nat.succ_pos k)
        rw [Nat.sub_add_cancel hpos, Nat.mul_div_right _ hd0, Nat.add_sub_cancel]
  rw [hcard, Finset.card_range]

end

/-- Paper: Complete Lemma II.1.4.1.2, p. 147. On the cyclotomic prism each factorial ideal
equals the ideal of the Gaussian factorial. -/
theorem factorialIdeal_cyclotomic (G : GlobalPrism (PowerSeries ℤ)) (_N : Normalization G)
    (hI : G.I = Ideal.span {PowerSeries.X})
    (hJ : ∀ p : Nat.Primes, G.J p = Ideal.span {QCrys.qInteger (1 + PowerSeries.X) p.val})
    (hφ : ∀ (p : Nat.Primes) (f : PowerSeries ℤ),
      G.phi p f = PowerSeries.subst ((1 + PowerSeries.X) ^ p.val - 1) f) (n : ℕ) :
    factorialIdeal G n = Ideal.span {qFactorial (1 + PowerSeries.X) n} := by
  let _ := hI
  let f : ℕ → PowerSeries ℤ := fun d =>
    Polynomial.aeval (1 + PowerSeries.X : PowerSeries ℤ) (Polynomial.cyclotomic d ℤ)
  have hfac : factorialIdeal G n =
      Ideal.span {∏ i ∈ factorialIndices n, f (i.1.val ^ (i.2 + 1)) ^ (n / i.1.val ^ (i.2 + 1))} := by
    rw [factorialIdeal, ← Ideal.prod_span_singleton]
    apply Finset.prod_congr rfl
    intro i _
    rw [hJ i.1, Ideal.map_span, Set.image_singleton, adams_pow_eq_iterate,
      cyclotomic_phi_iterate_qInteger G hφ i.1 i.2, Ideal.span_singleton_pow]
  rw [hfac, qFactorial_eq_prod_cyclotomic n]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 n) IsPrimePow]
  have hunit : IsUnit (∏ d ∈ (Finset.Icc 2 n).filter (fun d => ¬ IsPrimePow d), f d ^ (n / d)) := by
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun d hd => ?_
    obtain ⟨hdIcc, hnot⟩ := Finset.mem_filter.mp hd
    have hd1 : d ≠ 1 := by have := (Finset.mem_Icc.mp hdIcc).1; omega
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr ?_).pow _
    rw [constantCoeff_aeval_one_add_X, Polynomial.eval_one_cyclotomic_of_not_isPrimePow hd1 hnot]
    exact isUnit_one
  have hbij : ∏ i ∈ factorialIndices n, f (i.1.val ^ (i.2 + 1)) ^ (n / i.1.val ^ (i.2 + 1)) =
      ∏ d ∈ (Finset.Icc 2 n).filter IsPrimePow, f d ^ (n / d) := by
    refine Finset.prod_bij (fun i _ => i.1.val ^ (i.2 + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [mem_factorialIndices] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hi.2.2⟩,
        i.1.property.isPrimePow.pow (Nat.succ_ne_zero i.2)⟩
      exact le_trans i.1.property.two_le (Nat.le_self_pow (Nat.succ_ne_zero i.2) i.1.val)
    · intro i₁ _ i₂ _ h
      have hp : i₁.1.val = i₂.1.val := by
        have hdvd : i₁.1.val ∣ i₂.1.val ^ (i₂.2 + 1) :=
          h ▸ dvd_pow_self _ (Nat.succ_ne_zero i₁.2)
        exact (Nat.prime_dvd_prime_iff_eq i₁.1.property i₂.1.property).mp
          (i₁.1.property.dvd_of_dvd_pow hdvd)
      have hp' : i₁.1 = i₂.1 := Subtype.ext hp
      have hj : i₁.2 + 1 = i₂.2 + 1 :=
        Nat.pow_right_injective i₁.1.property.two_le (hp ▸ h)
      exact Prod.ext hp' (Nat.succ.inj hj)
    · intro d hd
      obtain ⟨hdIcc, hpp⟩ := Finset.mem_filter.mp hd
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hdn : p ^ (j + 1) ≤ n := (Finset.mem_Icc.mp hdIcc).2
      have hpn : p < n + 1 :=
        Nat.lt_succ_of_le ((Nat.le_self_pow (Nat.succ_ne_zero j) p).trans hdn)
      have hjn : j < n := by
        have h1 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (j + 1) ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp.two_le (j + 1)
        omega
      refine ⟨(⟨p, hp⟩, j), ?_, rfl⟩
      rw [mem_factorialIndices]
      exact ⟨hpn, hjn, hdn⟩
  rw [hbij, mul_comm, Ideal.span_singleton_mul_left_unit hunit]

namespace Toric

variable (r : ℕ+)
local notation "P" => MvPolynomial (Fin r.val) A
local notation "A₀" => A ⧸ G.I
local notation "P₀" => MvPolynomial (Fin r.val) A₀

section

private theorem isAddTorsionFree_base {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) : IsAddTorsionFree A where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b _ hab := by
    have hreg : IsLeftRegular (n : A) :=
      isLeftRegular_of_mk_regular N (by
        rw [map_natCast]
        exact isLeftRegular_natCast_quot N hn)
    exact hreg (by simpa only [nsmul_eq_mul] using hab)

private theorem isAddTorsionFree_mvPolynomial {A : Type u} [CommRing A] (hA : IsAddTorsionFree A)
    (σ : Type*) : IsAddTorsionFree (MvPolynomial σ A) where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn f g _ hfg := by
    ext α
    have hcoeff := congrArg (fun p : MvPolynomial σ A => p.coeff α) hfg
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply] at hcoeff
    exact hA.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hcoeff

private theorem aeval_lambdaAdamsPoly_inj {R : Type*} [CommRing R] (hR : IsAddTorsionFree R)
    {v w : ℕ → R}
    (h : ∀ k : ℕ, k ≠ 0 →
      MvPolynomial.aeval v (lambdaAdamsPoly k) = MvPolynomial.aeval w (lambdaAdamsPoly k)) :
    v = w := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hstep := h (n + 1) (Nat.succ_ne_zero n)
    rw [lambdaAdamsPoly_eq_sum (n + 1), map_add, map_add, map_sum, map_sum] at hstep
    have hsum :
        ∑ i ∈ Finset.Ico 1 (n + 1),
          MvPolynomial.aeval v ((-1 : MvPolynomial ℕ ℤ) ^ (i + 1) *
            MvPolynomial.X (i - 1) * lambdaAdamsPoly (n + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (n + 1),
          MvPolynomial.aeval w ((-1 : MvPolynomial ℕ ℤ) ^ (i + 1) *
            MvPolynomial.X (i - 1) * lambdaAdamsPoly (n + 1 - i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
      simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X]
      rw [ih (i - 1) (by omega), h (n + 1 - i) (by omega)]
    rw [hsum] at hstep
    have hlast := add_left_cancel hstep
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, MvPolynomial.aeval_X,
      Nat.add_sub_cancel] at hlast
    have hsign : ((-1 : R) ^ (n + 2)) * ((-1 : R) ^ (n + 2)) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hmul : ((n + 1 : ℕ) : R) * v n = ((n + 1 : ℕ) : R) * w n := by
      have := congrArg (((-1 : R) ^ (n + 2)) * ·) hlast
      simp only [← mul_assoc, hsign, one_mul] at this
      exact this
    exact hR.eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero n) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hmul)

private theorem multiset_esymm_singleton_one {S : Type*} [CommRing S] (n : ℕ) (hn : 2 ≤ n) :
    ({(1 : S)} : Multiset S).esymm n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change ((1 : S) ::ₘ 0).esymm (k + 2) = 0
  rw [Multiset.esymm_cons]
  simp [Multiset.esymm, Multiset.powersetCard_zero_right]

private theorem lambdaIterationPoly_zero_right (n : ℕ) :
    lambdaIterationPoly n 0 = if n ≤ 1 then 1 else 0 := by
  refine eq_of_forall_aeval_multiset_esymm fun S _ s => ?_
  rw [aeval_lambdaIterationPoly, Multiset.powersetCard_zero_left, Multiset.map_singleton,
    Multiset.prod_zero]
  rcases n with _ | _ | n
  · simp
  · simp [Multiset.esymm_one]
  · have hle : ¬ n + 2 ≤ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hle), map_zero,
      multiset_esymm_singleton_one (n + 2) (by omega)]

private theorem isSpecial_of_adams {R : Type*} [CommRing R] (hR : IsAddTorsionFree R)
    (Λ : PreLambdaStructure R)
    (hone : ∀ n : ℕ, n ≠ 0 → Λ.adams n 1 = 1)
    (hmul : ∀ n : ℕ, ∀ x y : R, Λ.adams n (x * y) = Λ.adams n x * Λ.adams n y)
    (hcomp : ∀ n m : ℕ, ∀ x : R, Λ.adams n (Λ.adams m x) = Λ.adams (n * m) x) :
    Λ.IsSpecial := by
  have hline : Λ.IsLine 1 := by
    have hv : (fun r => Λ.lambda (r + 1) 1) = fun r => ({(1 : R)} : Multiset R).esymm (r + 1) := by
      apply aeval_lambdaAdamsPoly_inj hR
      intro k hk
      rw [← Λ.adams_eq_aeval_lambdaAdamsPoly, hone k hk, aeval_lambdaAdamsPoly hk]
      simp
    rw [PreLambdaStructure.isLine_iff]
    intro n hn
    have h1 := congrFun hv (n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
    rw [h1, multiset_esymm_singleton_one n hn]
  refine ⟨hline, ?_, ?_⟩
  · intro n x y
    rcases n with _ | n
    · simp
    · have hv : (fun r => Λ.lambda (r + 1) (x * y)) = fun r =>
          MvPolynomial.aeval
            (Sum.elim (fun s => Λ.lambda (s + 1) x) (fun s => Λ.lambda (s + 1) y))
            (lambdaProductPoly (r + 1)) := by
        apply aeval_lambdaAdamsPoly_inj hR
        intro k hk
        rw [← Λ.adams_eq_aeval_lambdaAdamsPoly, hmul k x y,
          ← MvPolynomial.comp_aeval_apply, aeval_lambdaProductPoly_lambdaAdamsPoly]
        simp only [map_mul, MvPolynomial.aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
          ← Λ.adams_eq_aeval_lambdaAdamsPoly]
      exact congrFun hv n
  · intro n m x
    rcases n with _ | n
    · simp
    · rcases m with _ | m
      · rw [Λ.lambda_zero, lambdaIterationPoly_zero_right]
        rcases n with _ | n
        · simp
        · rw [ite_eq_right_iff.mpr (by omega), map_zero, hline.lambda_eq_zero (by omega)]
      · have hw : ∀ j : ℕ, j ≠ 0 →
            (fun r => Λ.adams j (Λ.lambda (r + 1) x)) = fun r =>
              MvPolynomial.aeval (fun s => Λ.lambda (s + 1) x)
                (MvPolynomial.aeval (fun k => lambdaIterationPoly (k + 1) (r + 1))
                  (lambdaAdamsPoly j)) := by
          intro j hj
          let adHom : R →+* R :=
            { __ := Λ.adams j
              map_one' := hone j hj
              map_mul' := hmul j }
          apply aeval_lambdaAdamsPoly_inj hR
          intro l hl
          have hmap : MvPolynomial.aeval (fun r => Λ.adams j (Λ.lambda (r + 1) x))
              (lambdaAdamsPoly l) =
              adHom (MvPolynomial.aeval (fun r => Λ.lambda (r + 1) x) (lambdaAdamsPoly l)) := by
            rw [← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
            rfl
          rw [hmap, ← Λ.adams_eq_aeval_lambdaAdamsPoly]
          change Λ.adams j (Λ.adams l x) = _
          rw [hcomp j l x, Λ.adams_eq_aeval_lambdaAdamsPoly, ← MvPolynomial.comp_aeval_apply,
            aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly]
        have hv : (fun k => Λ.lambda (k + 1) (Λ.lambda (m + 1) x)) = fun k =>
            MvPolynomial.aeval (fun s => Λ.lambda (s + 1) x)
              (lambdaIterationPoly (k + 1) (m + 1)) := by
          apply aeval_lambdaAdamsPoly_inj hR
          intro j hj
          rw [← Λ.adams_eq_aeval_lambdaAdamsPoly, congrFun (hw j hj) m,
            ← MvPolynomial.comp_aeval_apply]
        exact congrFun hv n

private def toricTotalHom {A : Type u} [CommRing A] (G : GlobalPrism A) (r : ℕ+) :
    Multiplicative (MvPolynomial (Fin r.val) A) →* PowerSeries (MvPolynomial (Fin r.val) A) where
  toFun f := f.toAdd.coeff.prod fun α a =>
    PowerSeries.rescale (MvPolynomial.monomial α (1 : A))
      ((G.lambda.totalSeries a).map MvPolynomial.C)
  map_one' := by
    simp only [toAdd_one, AddMonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]
  map_mul' f g := by
    simp only [toAdd_mul, AddMonoidAlgebra.coeff_add]
    refine Finsupp.prod_add_index' (fun α => ?_) (fun α a b => ?_)
    · rw [G.lambda.totalSeries_zero, map_one (PowerSeries.map MvPolynomial.C),
        map_one (PowerSeries.rescale _)]
    · rw [G.lambda.totalSeries_add, map_mul, map_mul]

private theorem toricTotalHom_monomial {A : Type u} [CommRing A] (G : GlobalPrism A) (r : ℕ+)
    (α : Fin r.val →₀ ℕ) (a : A) :
    toricTotalHom G r (Multiplicative.ofAdd (MvPolynomial.monomial α a)) =
      PowerSeries.rescale (MvPolynomial.monomial α (1 : A))
        ((G.lambda.totalSeries a).map MvPolynomial.C) := by
  simp only [toricTotalHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, MvPolynomial.monomial]
  exact Finsupp.prod_single_index (by
    rw [G.lambda.totalSeries_zero, map_one (PowerSeries.map MvPolynomial.C),
      map_one (PowerSeries.rescale _)])

private theorem constantCoeff_toricTotalHom {A : Type u} [CommRing A] (G : GlobalPrism A) (r : ℕ+)
    (f : Multiplicative (MvPolynomial (Fin r.val) A)) :
    PowerSeries.constantCoeff (toricTotalHom G r f) = 1 := by
  induction f using Multiplicative.rec with
  | ofAdd p =>
    induction p using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [toricTotalHom_monomial, PowerSeries.constantCoeff_rescale,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, G.lambda.constantCoeff_totalSeries, map_one]
    | add p q hp hq =>
      rw [ofAdd_add, map_mul, map_mul, hp, hq, mul_one]

private theorem coeff_one_toricTotalHom {A : Type u} [CommRing A] (G : GlobalPrism A) (r : ℕ+)
    (f : Multiplicative (MvPolynomial (Fin r.val) A)) :
    PowerSeries.coeff 1 (toricTotalHom G r f) = f.toAdd := by
  induction f using Multiplicative.rec with
  | ofAdd p =>
    induction p using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [toricTotalHom_monomial, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
        G.lambda.coeff_one_totalSeries, pow_one, toAdd_ofAdd, mul_comm,
        MvPolynomial.C_mul_monomial, mul_one]
    | add p q hp hq =>
      rw [ofAdd_add, map_mul, PowerSeries.coeff_one_mul, constantCoeff_toricTotalHom,
        constantCoeff_toricTotalHom, hp, hq, mul_one, mul_one, toAdd_ofAdd, toAdd_ofAdd,
        toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]

private def toricPreLambda {A : Type u} [CommRing A] (G : GlobalPrism A) (r : ℕ+) :
    PreLambdaStructure (MvPolynomial (Fin r.val) A) :=
  PreLambdaStructure.ofTotalHom (toricTotalHom G r)
    (constantCoeff_toricTotalHom G r) (coeff_one_toricTotalHom G r)

private theorem toricPreLambda_adamsSeries_monomial {A : Type u} [CommRing A]
    (G : GlobalPrism A) (r : ℕ+) (α : Fin r.val →₀ ℕ) (a : A) :
    (toricPreLambda G r).adamsSeries (MvPolynomial.monomial α a) =
      PowerSeries.rescale (MvPolynomial.monomial α (1 : A))
        ((G.lambda.adamsSeries a).map MvPolynomial.C) := by
  let M : MvPolynomial (Fin r.val) A := MvPolynomial.monomial α 1
  have htot : (toricPreLambda G r).totalSeries (MvPolynomial.monomial α a) =
      PowerSeries.rescale M ((G.lambda.totalSeries a).map MvPolynomial.C) := by
    ext k : 1
    simp only [PreLambdaStructure.coeff_totalSeries, toricPreLambda,
      PreLambdaStructure.ofTotalHom_lambda, toricTotalHom_monomial, M]
  have hcomm : PowerSeries.rescale (-1 : MvPolynomial (Fin r.val) A)
      (PowerSeries.rescale M ((G.lambda.totalSeries a).map MvPolynomial.C)) =
      PowerSeries.rescale M
        ((PowerSeries.rescale (-1 : A) (G.lambda.totalSeries a)).map MvPolynomial.C) := by
    ext k : 1
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      map_mul, map_pow, map_neg, map_one]
    ring
  symm
  rw [PreLambdaStructure.eq_adamsSeries_iff, htot, hcomm, ← map_mul, ← map_mul,
    G.lambda.rescale_totalSeries_mul_adamsSeries a, map_neg, map_mul, PowerSeries.map_X,
    ← PowerSeries.derivative_map, map_neg, PowerSeries.rescale_X_mul_derivative]

private theorem toricPreLambda_adams_eq {A : Type u} [CommRing A] (G : GlobalPrism A) (r : ℕ+)
    {m : ℕ} (hm : m ≠ 0) (f : MvPolynomial (Fin r.val) A) :
    (toricPreLambda G r).adams m f =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.special.adamsRingHom hm))
        (fun i : Fin r.val => MvPolynomial.X i ^ m) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [PreLambdaStructure.adams_apply, toricPreLambda_adamsSeries_monomial,
      PowerSeries.coeff_rescale, PowerSeries.coeff_map, PreLambdaStructure.coeff_adamsSeries,
      MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, G.special.coe_adamsRingHom,
      MvPolynomial.monomial_pow, one_pow, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    have hsupp : (m • α).support = α.support := by
      ext i
      simp only [Finsupp.mem_support_iff, Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul,
        mul_ne_zero_iff]
      exact and_iff_right hm
    rw [hsupp]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul, pow_mul]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]

private theorem toricPreLambda_isSpecial {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) : (toricPreLambda G r).IsSpecial := by
  apply isSpecial_of_adams (isAddTorsionFree_mvPolynomial (isAddTorsionFree_base N) _)
  · intro n hn
    rw [toricPreLambda_adams_eq G r hn, map_one]
  · intro n x y
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [toricPreLambda_adams_eq G r hn, toricPreLambda_adams_eq G r hn,
        toricPreLambda_adams_eq G r hn, map_mul]
  · intro n m x
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [toricPreLambda_adams_eq G r hn, toricPreLambda_adams_eq G r hm,
          toricPreLambda_adams_eq G r (mul_ne_zero hn hm)]
        change (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.special.adamsRingHom hn))
          (fun i => MvPolynomial.X i ^ n)).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.special.adamsRingHom hm))
            (fun i => MvPolynomial.X i ^ m)) x = _
        refine RingHom.congr_fun ?_ x
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, G.special.coe_adamsRingHom,
            G.special.adams_adams]
        · intro i
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_pow, ← pow_mul]

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The toric exterior powers extend those on A
and every positive Adams operation sends each coordinate to its corresponding power. -/
theorem lambdaAlgebra_exists (_N : Normalization G) :
    ∃! L : LambdaAlgebra G P, ∀ (m : ℕ) (_ : m ≠ 0) (i : Fin r.val),
      L.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  let L₀ : LambdaAlgebra G P :=
    { lambda := toricPreLambda G r
      special := toricPreLambda_isSpecial _N r
      map_lambda := fun n a => by
        rw [MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_zero', toricPreLambda,
          PreLambdaStructure.ofTotalHom_lambda, toricTotalHom_monomial,
          MvPolynomial.monomial_zero', map_one, PowerSeries.rescale_one, RingHom.id_apply,
          PowerSeries.coeff_map, PreLambdaStructure.coeff_totalSeries] }
  refine ⟨L₀, ?_, ?_⟩
  · intro m hm i
    rw [toricPreLambda_adams_eq G r hm, MvPolynomial.eval₂Hom_X']
  · intro L hL
    have hadams : ∀ (m : ℕ) (hm : m ≠ 0) (f : P),
        L.lambda.adams m f = L₀.lambda.adams m f := by
      intro m hm f
      rw [← L.special.coe_adamsRingHom hm, ← L₀.special.coe_adamsRingHom hm]
      refine RingHom.congr_fun ?_ f
      apply MvPolynomial.ringHom_ext
      · intro a
        let hhom : PreLambdaHom G.lambda L.lambda :=
          { __ := (MvPolynomial.C : A →+* P)
            map_lambda' := fun n b => (L.map_lambda n b).symm }
        let hhom₀ : PreLambdaHom G.lambda L₀.lambda :=
          { __ := (MvPolynomial.C : A →+* P)
            map_lambda' := fun n b => (L₀.map_lambda n b).symm }
        rw [L.special.coe_adamsRingHom hm, L₀.special.coe_adamsRingHom hm]
        have h1 : L.lambda.adams m (MvPolynomial.C a) = MvPolynomial.C (G.lambda.adams m a) :=
          (hhom.map_adams m a).symm
        have h2 : L₀.lambda.adams m (MvPolynomial.C a) = MvPolynomial.C (G.lambda.adams m a) :=
          (hhom₀.map_adams m a).symm
        rw [h1, h2]
      · intro i
        rw [L.special.coe_adamsRingHom hm, L₀.special.coe_adamsRingHom hm,
          hL m hm i, toricPreLambda_adams_eq G r hm, MvPolynomial.eval₂Hom_X']
    have hlam : L.lambda = L₀.lambda := by
      apply PreLambdaStructure.ext
      funext n x
      rcases n with _ | n
      · rw [L.lambda.lambda_zero, L₀.lambda.lambda_zero]
      · have hv : (fun s => L.lambda.lambda (s + 1) x) =
            fun s => L₀.lambda.lambda (s + 1) x := by
          apply aeval_lambdaAdamsPoly_inj (isAddTorsionFree_mvPolynomial (isAddTorsionFree_base _N) _)
          intro k hk
          rw [← L.lambda.adams_eq_aeval_lambdaAdamsPoly, ← L₀.lambda.adams_eq_aeval_lambdaAdamsPoly]
          exact hadams k hk x
        exact congrFun hv n
    cases L
    dsimp only at hlam
    subst hlam
    rfl

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The λ-structure of the toric presentation. -/
@[expose] def lambdaAlgebra : LambdaAlgebra G P := (lambdaAlgebra_exists r N).exists.choose

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The toric augmentation sends all the
coordinates to zero after reducing the coefficients modulo I. -/
@[expose] def augmentation (G : GlobalPrism A) : P →+* A ⧸ G.I :=
  MvPolynomial.eval₂Hom (Ideal.Quotient.mk G.I) (fun _ => 0)

local notation "K" => RingHom.ker (augmentation r G)
local notation "L" => lambdaAlgebra N r
local notation "F" => N.fractions L K
local notation "E" => N.envelope L K
local notation "S⁻¹P" => Localization (N.allDenoms P)
local notation "cE" => RingHom.comp (algebraMap P E) (algebraMap A P)

section

private theorem mvPolynomial_X_isWeaklyRegular {k : Type*} [CommRing k] (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) k)
      (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)) := by
  classical
  refine ⟨fun j hj => ?_⟩
  have hj' : j < n := by simpa only [List.length_ofFn] using hj
  let s : Set (Fin n) := Set.range (fun l : Fin j => Fin.castLE hj'.le l)
  have hmem : ∀ y : MvPolynomial (Fin n) k,
      y ∈ Ideal.span ((MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) '' s) ↔
        ∀ d ∈ y.support, ∃ i ∈ s, 1 ≤ d i := by
    intro y
    have h := @MvPolynomial.mem_ideal_span_monomial_image (Fin n) k _ y
      ((fun i => Finsupp.single i 1) '' s)
    rw [Set.image_image] at h
    simpa only [Function.comp_def, ← MvPolynomial.X_pow_eq_monomial, pow_one,
      Set.exists_mem_image, Finsupp.single_le_iff] using h
  have he : Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)).take j) =
      Ideal.span ((MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) '' s) := by
    rw [Ideal.ofList]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn,
      Set.mem_image, Set.mem_range, s]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hmj : m < j := lt_min_iff.mp hm |>.1
      exact ⟨⟨m, by omega⟩, ⟨⟨m, hmj⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨l.val, lt_min l.isLt (l.isLt.trans hj'), rfl⟩
  rw [he, List.getElem_ofFn, Ideal.smul_eq_mul, Ideal.mul_top,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro y hy
  rw [hmem] at hy ⊢
  intro d hd
  let i : Fin n := ⟨j, hj'⟩
  have hsupp : Finsupp.single i 1 + d ∈ (MvPolynomial.X i * y).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp hd
  obtain ⟨l, hl, hle⟩ := hy _ hsupp
  refine ⟨l, hl, ?_⟩
  have hne : l ≠ i := by
    obtain ⟨z, rfl⟩ := hl
    exact fun h => z.isLt.ne (congrArg Fin.val h)
  simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add] using hle

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The ordered toric variables jointly satisfy
the hypotheses on the presentation in Definition 2.1.1. -/
theorem presentation_exists :
    ∃ U : AdamsPresentation L A₀, U.ε.toRingHom = augmentation r G ∧
      U.equations = List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A)) := by
  let ε : P →ₐ[A] A₀ := MvPolynomial.aeval (fun _ : Fin r.val => (0 : A₀))
  have hε : ε.toRingHom = augmentation r G := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [ε, augmentation]
    · intro i; simp [ε, augmentation]
  have honto : Function.Surjective ε := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨MvPolynomial.C a, by simp [ε]⟩
  have hker : RingHom.ker ε.toRingHom =
      G.I.map (algebraMap A P) ⊔
        Ideal.span {x : P | x ∈ List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A))} := by
    have hset : {x : P | x ∈ List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A))} =
        Set.range (MvPolynomial.X (σ := Fin r.val) (R := A)) := by
      ext x
      simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
    rw [hset, hε]
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker, augmentation, MvPolynomial.eval₂Hom_zero'] at hf
      have hc : MvPolynomial.constantCoeff f ∈ G.I := Ideal.Quotient.eq_zero_iff_mem.mp hf
      have hdecomp : f = MvPolynomial.C (MvPolynomial.constantCoeff f) +
          (f - MvPolynomial.C (MvPolynomial.constantCoeff f)) := (add_sub_cancel _ _).symm
      rw [hdecomp]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc))
        (Ideal.mem_sup_right ?_)
      rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
      intro d hd
      have hd0 : d ≠ 0 := by
        intro h0
        subst h0
        rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          MvPolynomial.coeff_zero_C, ← MvPolynomial.constantCoeff_eq, sub_self] at hd
        exact hd rfl
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
      exact ⟨i, Set.mem_univ i, hi⟩
    · refine sup_le ?_ (Ideal.span_le.mpr ?_)
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change augmentation r G (MvPolynomial.C a) = 0
        rw [augmentation, MvPolynomial.eval₂Hom_C]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      · rintro _ ⟨i, rfl⟩
        change augmentation r G (MvPolynomial.X i) = 0
        rw [augmentation, MvPolynomial.eval₂Hom_X']
  have hreg : FibreRegular P G (List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A))) := by
    dsimp only [FibreRegular]
    intro p a _ _ z hz
    let k := a.asIdeal.ResidueField
    let fibre := a.asIdeal.Fiber P
    let e : MvPolynomial (Fin r.val) k ≃ₐ[k] fibre :=
      (MvPolynomial.algebraTensorAlgEquiv (R := A) (A := k) (σ := Fin r.val)).symm
    let inc : P →+* fibre := (Algebra.TensorProduct.includeRight (R := A) (A := k) (B := P)).toRingHom
    have hX : ∀ i : Fin r.val,
        e (MvPolynomial.X i) = inc (MvPolynomial.X i) := by
      intro i
      rw [AlgEquiv.symm_apply_eq]
      change MvPolynomial.X i =
        MvPolynomial.algebraTensorAlgEquiv (R := A) (A := k) (σ := Fin r.val)
          ((1 : k) ⊗ₜ[A] MvPolynomial.X i)
      simp
    have hwr : RingTheory.Sequence.IsWeaklyRegular fibre
        ((List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A))).map inc) := by
      have hlist : (List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A))).map inc =
          (List.ofFn (MvPolynomial.X : Fin r.val → MvPolynomial (Fin r.val) k)).map
            e.toRingHom := by
        rw [List.map_ofFn, List.map_ofFn]
        congr 1
        funext i
        exact (hX i).symm
      rw [hlist]
      let : Algebra (MvPolynomial (Fin r.val) k) fibre := e.toRingHom.toAlgebra
      let eLin : MvPolynomial (Fin r.val) k ≃ₗ[MvPolynomial (Fin r.val) k] fibre :=
        { e.toRingEquiv with map_smul' := fun r x => map_mul e.toRingEquiv r x }
      have : Module.Flat (MvPolynomial (Fin r.val) k) fibre :=
        Module.Flat.of_linearEquiv eLin.symm
      exact (mvPolynomial_X_isWeaklyRegular (k := k) r.val).of_flat (S := fibre)
    have hmem : ∀ y ∈ (List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A))).map inc,
        y ∈ z.asIdeal := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hz x hx
    simpa only [List.map_map, Function.comp_def] using
      hwr.isRegular_of_isLocalization_of_mem (Localization.AtPrime z.asIdeal) z.asIdeal hmem
  exact ⟨{ flat := inferInstance
           finiteType := inferInstance
           ε := ε
           onto := honto
           equations := List.ofFn (MvPolynomial.X (σ := Fin r.val) (R := A))
           kernel := hker
           regular := hreg }, hε, rfl⟩

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Intersect F with the nth power of the
coordinate ideal inside the simultaneous localization. -/
@[expose] def fractionOrder (n : ℕ) : Ideal F :=
  let vars : Ideal P := Ideal.span (Set.range MvPolynomial.X)
  ((vars.map (algebraMap P S⁻¹P)) ^ n).comap (Subalgebra.val F).toRingHom

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The closure of the image of F≥n consists of
the families whose residue at each I-adic precision lies in the image there. -/
@[expose] def completedOrder (n : ℕ) : Ideal E :=
  let J := N.fractionIdeal L K
  ⨅ b : ℕ, ((fractionOrder N r n).map (Ideal.Quotient.mk (J ^ b))).comap
    (AdicCompletion.evalₐ J b).toRingHom

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Multiply the completed degree ideal by the
extended factorial ideal. This defines the individual ideals of (2.2.2). -/
@[expose] def factorialLevel (n : ℕ) : Ideal E :=
  (factorialIdeal G n).map cE * completedOrder N r n

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The zeroth factorial ideal is the whole envelope. -/
theorem factorialLevel_zero : factorialLevel N r 0 = ⊤ := by
  have hfac0 : factorialIdeal G 0 = ⊤ := by
    rw [factorialIdeal, show factorialIndices 0 = ∅ from by
      ext i
      simp only [mem_factorialIndices, Nat.not_lt_zero, Finset.notMem_empty, false_and, and_false],
      Finset.prod_empty, Ideal.one_eq_top]
  have hfo0 : fractionOrder N r 0 = ⊤ := by
    simp only [fractionOrder, pow_zero, Ideal.one_eq_top, Ideal.comap_top]
  have hco0 : completedOrder N r 0 = ⊤ := by
    rw [completedOrder, eq_top_iff]
    intro x _
    rw [Ideal.mem_iInf]
    intro b
    rw [hfo0, Ideal.map_top]
    trivial
  rw [factorialLevel, hfac0, hco0, Ideal.map_top, Ideal.mul_top]

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The toric factorial ideals form a decreasing sequence. -/
theorem factorialLevel_antitone : Antitone (factorialLevel N r) := by
  intro m n hmn
  apply Ideal.mul_mono (Ideal.map_mono (factorialIdeal_antitone N hmn))
  apply iInf_mono
  intro b
  apply Ideal.comap_mono
  apply Ideal.map_mono
  apply Ideal.comap_mono
  exact Ideal.pow_le_pow_right hmn

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The decreasing system of toric factorial ideals. -/
@[expose] def factorialFiltration : Masullo.System E :=
  ⟨factorialLevel N r, factorialLevel_antitone N r⟩

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem isUnit_of_mk_eq_one {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) {u : A} (hu : Ideal.Quotient.mk G.I u = 1) : IsUnit u := by
  let t : A := 1 - u
  have ht : t ∈ G.I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, hu, sub_self]
  let s : ℕ → A := fun n => ∑ k ∈ Finset.range n, t ^ k
  have hmem_smod : ∀ (n : ℕ) (x : A), x ∈ G.I ^ n →
      x ≡ 0 [SMOD (G.I ^ n • (⊤ : Submodule A A))] := by
    intro n x hx
    rw [SModEq.zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
      Ideal.map_id]
    exact hx
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      s m ≡ s n [SMOD (G.I ^ m • (⊤ : Submodule A A))] := by
    intro m n hmn
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
      Algebra.algebraMap_self, Ideal.map_id]
    have hdiff : s n - s m = ∑ k ∈ Finset.Ico m n, t ^ k := by
      dsimp only [s]
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [← neg_mem_iff, neg_sub, hdiff]
    refine Ideal.sum_mem _ fun k hk => ?_
    have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht m)
  obtain ⟨v, hv⟩ := N.complete.toIsPrecomplete.prec' s hcauchy
  have huv : u * v - 1 = 0 := by
    refine N.complete.toIsHausdorff.haus' (u * v - 1) fun n => ?_
    apply hmem_smod n
    have hvn : s n - v ∈ G.I ^ n := by
      have h1 := (SModEq.sub_mem (U := (G.I ^ n • (⊤ : Submodule A A)))).mp (hv n)
      rwa [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
        Ideal.map_id] at h1
    have hgeom : u * s n = 1 - t ^ n := by
      have hu' : u = 1 - t := by simp only [t, sub_sub_cancel]
      rw [hu']
      exact mul_neg_geom_sum t n
    have hdecomp : u * v - 1 = -(u * (s n - v)) - t ^ n := by
      have h1 : u * v - 1 = (u * s n - (1 - t ^ n)) - u * (s n - v) - t ^ n := by ring
      rw [h1, hgeom, sub_self, zero_sub]
    rw [hdecomp]
    exact Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_left _ u hvn)) (Ideal.pow_mem_pow ht n)
  exact isUnit_iff_exists_inv.mpr ⟨v, sub_eq_zero.mp huv⟩

private theorem isCoprime_of_mk_natCast {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) {a b : A} {m n : ℕ}
    (ha : Ideal.Quotient.mk G.I a = (m : A ⧸ G.I))
    (hb : Ideal.Quotient.mk G.I b = (n : A ⧸ G.I))
    (hcop : Nat.Coprime m n) : IsCoprime a b := by
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  let u : A := (x : A) * a + (y : A) * b
  have hu : Ideal.Quotient.mk G.I u = 1 := by
    simp only [u, map_add, map_mul, map_intCast, ha, hb]
    have hcast := congrArg (Int.castRingHom (A ⧸ G.I)) hxy
    simpa only [map_add, map_mul, map_one, eq_intCast, Int.cast_natCast] using hcast
  obtain ⟨v, hv⟩ := isUnit_of_mk_eq_one N hu
  refine ⟨((v⁻¹ : Aˣ) : A) * (x : A), ((v⁻¹ : Aˣ) : A) * (y : A), ?_⟩
  have h1 : ((v⁻¹ : Aˣ) : A) * u = 1 := by rw [← hv, Units.inv_mul]
  simpa only [u, mul_add, ← mul_assoc] using h1

private def basePrimeDenoms {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : Submonoid A :=
  Submonoid.powers (p.val : A) ⊔ Submonoid.closure (Set.range (N.denom p))

private theorem mem_basePrimeDenoms_left {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : (p.val : A) ∈ basePrimeDenoms N p :=
  (le_sup_left : Submonoid.powers (p.val : A) ≤ basePrimeDenoms N p) (Submonoid.mem_powers _)

private theorem mem_basePrimeDenoms_denom {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (j : ℕ) : N.denom p j ∈ basePrimeDenoms N p :=
  (le_sup_right : Submonoid.closure (Set.range (N.denom p)) ≤ basePrimeDenoms N p)
    (Submonoid.subset_closure ⟨j, rfl⟩)

private theorem mem_basePrimeDenoms_d {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : N.d p ∈ basePrimeDenoms N p :=
  mem_basePrimeDenoms_denom N p 0

private theorem mul_mk'_eq {R : Type*} [CommRing R] {M : Submonoid R}
    (x y : R) (hy : y ∈ M) :
    algebraMap R (Localization M) y * IsLocalization.mk' (Localization M) x ⟨y, hy⟩ =
      algebraMap R (Localization M) x :=
  IsLocalization.mk'_spec' (Localization M) x ⟨y, hy⟩

private theorem factorialGenerator_mem_denoms {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (k : ℕ) : N.factorialGenerator k ∈ N.denoms := by
  rw [Normalization.factorialGenerator]
  exact Submonoid.prod_mem _ fun j _ => Submonoid.pow_mem _
    ((le_sup_right : Submonoid.closure _ ≤ N.denoms) (Submonoid.subset_closure ⟨j, rfl⟩)) _

private theorem basePrimeDenoms_le_denoms {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : basePrimeDenoms N p ≤ N.denoms := by
  refine sup_le ?_ ?_
  · rw [Submonoid.powers_le]
    exact (le_sup_left : Submonoid.map _ _ ≤ N.denoms)
      ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero),
        Int.cast_natCast _⟩
  · rw [Submonoid.closure_le]
    rintro _ ⟨j, rfl⟩
    exact (le_sup_right : Submonoid.closure _ ≤ N.denoms) (Submonoid.subset_closure ⟨(p, j), rfl⟩)

private theorem primeDenoms_eq_map_base {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) :
    N.primeDenoms (MvPolynomial (Fin r.val) A) p =
      (basePrimeDenoms N p).map (MvPolynomial.C : A →+* MvPolynomial (Fin r.val) A).toMonoidHom := by
  rw [Normalization.primeDenoms, basePrimeDenoms, Submonoid.map_sup, Submonoid.map_powers,
    MonoidHom.map_mclosure]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_natCast, MvPolynomial.algebraMap_eq,
    ← Set.range_comp, Function.comp_def]

private theorem denoms_le_nonZeroDivisors {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) : N.denoms ≤ nonZeroDivisors A := by
  have htf := isAddTorsionFree_base N
  have hmem_reg : ∀ x : A, IsLeftRegular x → x ∈ nonZeroDivisors A := fun x hx =>
    mem_nonZeroDivisors_iff_left.mpr fun y hy => hx (hy.trans (mul_zero x).symm)
  refine sup_le ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    apply hmem_reg
    intro a b hab
    change (z : A) * a = (z : A) * b at hab
    have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
    have hnat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
    rcases Int.natAbs_eq z with h | h
    · rw [h, Int.cast_natCast, ← nsmul_eq_mul, ← nsmul_eq_mul] at hab
      exact htf.eq_of_nsmul_eq_nsmul_of_addCommute hnat (AddCommute.all a b) hab
    · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, neg_mul] at hab
      have hab' : (z.natAbs : A) * a = (z.natAbs : A) * b := neg_inj.mp hab
      rw [← nsmul_eq_mul, ← nsmul_eq_mul] at hab'
      exact htf.eq_of_nsmul_eq_nsmul_of_addCommute hnat (AddCommute.all a b) hab'
  · rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hmem_reg _ (denom_isLeftRegular N i.1 i.2)

private theorem basePrimeDenoms_le_nonZeroDivisors {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : basePrimeDenoms N p ≤ nonZeroDivisors A :=
  (basePrimeDenoms_le_denoms N p).trans (denoms_le_nonZeroDivisors N)

private theorem basePrimeDenoms_phi_stable {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) {s : A} (hs : s ∈ basePrimeDenoms N p) :
    G.phi p s ∈ basePrimeDenoms N p := by
  have hle : basePrimeDenoms N p ≤ (basePrimeDenoms N p).comap (G.phi p).toMonoidHom := by
    refine sup_le ?_ ?_
    · rw [Submonoid.powers_le]
      change G.phi p (p.val : A) ∈ basePrimeDenoms N p
      rw [map_natCast]
      exact mem_basePrimeDenoms_left N p
    · rw [Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      change G.phi p (N.denom p j) ∈ basePrimeDenoms N p
      have hstep : G.phi p (N.denom p j) = N.denom p (j + 1) := by
        rw [Normalization.denom, Normalization.denom, Function.iterate_succ_apply']
      rw [hstep]
      exact mem_basePrimeDenoms_denom N p (j + 1)
  exact hle hs

private def locAllEquiv {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    Localization (N.allDenoms (MvPolynomial (Fin r.val) A)) ≃ₐ[MvPolynomial (Fin r.val) A]
      MvPolynomial (Fin r.val) (Localization N.denoms) := by
  have : IsLocalization (N.allDenoms (MvPolynomial (Fin r.val) A))
      (MvPolynomial (Fin r.val) (Localization N.denoms)) := by
    change IsLocalization
      (N.denoms.map (MvPolynomial.C : A →+* MvPolynomial (Fin r.val) A).toMonoidHom) _
    exact MvPolynomial.isLocalization N.denoms (Localization N.denoms)
  exact IsLocalization.algEquiv (N.allDenoms (MvPolynomial (Fin r.val) A)) _ _

private def locPrimeEquiv {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) :
    Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p) ≃ₐ[MvPolynomial (Fin r.val) A]
      MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p)) := by
  have : IsLocalization (N.primeDenoms (MvPolynomial (Fin r.val) A) p)
      (MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))) := by
    rw [primeDenoms_eq_map_base N r p]
    exact MvPolynomial.isLocalization (basePrimeDenoms N p) (Localization (basePrimeDenoms N p))
  exact IsLocalization.algEquiv (N.primeDenoms (MvPolynomial (Fin r.val) A) p) _ _

private def baseIncludeLoc {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) :
    Localization (basePrimeDenoms N p) →+* Localization N.denoms :=
  IsLocalization.map (M := basePrimeDenoms N p) (T := N.denoms) _
    (RingHom.id A) (basePrimeDenoms_le_denoms N p)

private theorem baseIncludeLoc_algebraMap {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (a : A) :
    baseIncludeLoc N p (algebraMap A (Localization (basePrimeDenoms N p)) a) =
      algebraMap A (Localization N.denoms) a :=
  IsLocalization.map_eq (M := basePrimeDenoms N p) (T := N.denoms) (g := RingHom.id A)
    (basePrimeDenoms_le_denoms N p) a

private theorem baseIncludeLoc_mk' {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (a : A) (s : basePrimeDenoms N p) :
    baseIncludeLoc N p (IsLocalization.mk' (Localization (basePrimeDenoms N p)) a s) =
      IsLocalization.mk' (Localization N.denoms) a ⟨s.1, basePrimeDenoms_le_denoms N p s.2⟩ :=
  IsLocalization.map_mk' (M := basePrimeDenoms N p) (T := N.denoms) (g := RingHom.id A)
    (basePrimeDenoms_le_denoms N p) a s

private theorem locAllEquiv_includeLocalization {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes)
    (z : Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p)) :
    locAllEquiv N r (N.includeLocalization p z) =
      MvPolynomial.map (baseIncludeLoc N p) (locPrimeEquiv N r p z) := by
  have h : (locAllEquiv N r).toRingHom.comp (N.includeLocalization p) =
      (MvPolynomial.map (baseIncludeLoc N p)).comp (locPrimeEquiv N r p).toRingHom := by
    apply IsLocalization.ringHom_ext (N.primeDenoms (MvPolynomial (Fin r.val) A) p)
    apply MvPolynomial.ringHom_ext
    · intro a
      change locAllEquiv N r (N.includeLocalization p (algebraMap _ _ (MvPolynomial.C a))) =
        MvPolynomial.map (baseIncludeLoc N p)
          (locPrimeEquiv N r p (algebraMap _ _ (MvPolynomial.C a)))
      have hinc : N.includeLocalization p (algebraMap _ _ (MvPolynomial.C a)) =
          algebraMap (MvPolynomial (Fin r.val) A)
            (Localization (N.allDenoms (MvPolynomial (Fin r.val) A))) (MvPolynomial.C a) :=
        IsLocalization.map_eq (M := N.primeDenoms (MvPolynomial (Fin r.val) A) p)
          (T := N.allDenoms (MvPolynomial (Fin r.val) A)) (N.primeDenoms_le p) (MvPolynomial.C a)
      rw [hinc, AlgEquiv.commutes, AlgEquiv.commutes]
      change MvPolynomial.map (algebraMap A (Localization N.denoms)) (MvPolynomial.C a) =
        MvPolynomial.map (baseIncludeLoc N p)
          (MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p))) (MvPolynomial.C a))
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C, baseIncludeLoc_algebraMap]
    · intro i
      change locAllEquiv N r (N.includeLocalization p (algebraMap _ _ (MvPolynomial.X i))) =
        MvPolynomial.map (baseIncludeLoc N p)
          (locPrimeEquiv N r p (algebraMap _ _ (MvPolynomial.X i)))
      have hinc : N.includeLocalization p (algebraMap _ _ (MvPolynomial.X i)) =
          algebraMap (MvPolynomial (Fin r.val) A)
            (Localization (N.allDenoms (MvPolynomial (Fin r.val) A))) (MvPolynomial.X i) :=
        IsLocalization.map_eq (M := N.primeDenoms (MvPolynomial (Fin r.val) A) p)
          (T := N.allDenoms (MvPolynomial (Fin r.val) A)) (N.primeDenoms_le p) (MvPolynomial.X i)
      rw [hinc, AlgEquiv.commutes, AlgEquiv.commutes]
      change MvPolynomial.map (algebraMap A (Localization N.denoms)) (MvPolynomial.X i) =
        MvPolynomial.map (baseIncludeLoc N p)
          (MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p))) (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X]
  exact RingHom.congr_fun h z

private def primeFacGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k : ℕ) : A :=
  ∏ j ∈ Finset.range k, N.denom p j ^ (k / p.val ^ (j + 1))

private theorem primeFacGen_eq_prod_range {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) {k M : ℕ} (hM : k ≤ M) :
    primeFacGen N p k = ∏ j ∈ Finset.range M, N.denom p j ^ (k / p.val ^ (j + 1)) := by
  rw [primeFacGen]
  refine Finset.prod_subset (Finset.range_mono hM) fun j _ hj => ?_
  have hjk : k ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
  have hlt : k < p.val ^ (j + 1) := by
    have h1 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (j + 1) ≤ p.val ^ (j + 1) := Nat.pow_le_pow_left p.property.two_le (j + 1)
    omega
  rw [Nat.div_eq_of_lt hlt, pow_zero]

private theorem primeFacGen_zero {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : primeFacGen N p 0 = 1 := by
  simp only [primeFacGen, Finset.range_zero, Finset.prod_empty]

private theorem primeFacGen_one {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : primeFacGen N p 1 = 1 := by
  rw [primeFacGen, Finset.range_one, Finset.prod_singleton, pow_one,
    Nat.div_eq_of_lt p.property.one_lt, pow_zero]

private theorem primeFacGen_prime {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) : primeFacGen N p p.val = N.d p := by
  rw [primeFacGen, Finset.prod_eq_single 0]
  · rw [zero_add, pow_one, Nat.div_self p.property.pos, pow_one, Normalization.denom,
      Function.iterate_zero_apply]
  · intro j _ hj0
    have hlt : p.val < p.val ^ (j + 1) := by
      have h2 : 2 ≤ j + 1 := by omega
      calc p.val = p.val ^ 1 := (pow_one _).symm
        _ < p.val ^ (j + 1) := Nat.pow_lt_pow_right p.property.one_lt (by omega)
    rw [Nat.div_eq_of_lt hlt, pow_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr p.property.pos) h0

private def primesRange (n : ℕ) : Finset Nat.Primes :=
  Finset.subtype Nat.Prime (Finset.range (n + 1))

private theorem mem_primesRange {p : Nat.Primes} {n : ℕ} : p ∈ primesRange n ↔ p.val < n + 1 := by
  change (⟨p.val, p.property⟩ : Subtype Nat.Prime) ∈ Finset.subtype Nat.Prime (Finset.range (n + 1)) ↔ _
  exact (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (n + 1))).trans Finset.mem_range

private theorem primeFacGen_mem_basePrimeDenoms {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k : ℕ) :
    primeFacGen N p k ∈ basePrimeDenoms N p := by
  rw [primeFacGen]
  refine Submonoid.prod_mem _ fun j _ => Submonoid.pow_mem _ ?_ _
  exact mem_basePrimeDenoms_denom N p j

private theorem factorialGenerator_eq_prod_primeFacGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (k : ℕ) :
    N.factorialGenerator k = ∏ p ∈ primesRange k, primeFacGen N p k := by
  have hfi : factorialIndices k =
      (primesRange k ×ˢ Finset.range k).filter (fun i : Nat.Primes × ℕ => i.1.val ^ (i.2 + 1) ≤ k) := rfl
  rw [Normalization.factorialGenerator, hfi]
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (primesRange k ×ˢ Finset.range k)
    (fun i : Nat.Primes × ℕ => i.1.val ^ (i.2 + 1) ≤ k)
    (fun i : Nat.Primes × ℕ => N.denom i.1 i.2 ^ (k / i.1.val ^ (i.2 + 1)))
  have hrest : ∏ i ∈ (primesRange k ×ˢ Finset.range k).filter
      (fun i : Nat.Primes × ℕ => ¬ i.1.val ^ (i.2 + 1) ≤ k),
      N.denom i.1 i.2 ^ (k / i.1.val ^ (i.2 + 1)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [Nat.div_eq_of_lt (not_le.mp (Finset.mem_filter.mp hi).2), pow_zero]
  rw [hrest, mul_one] at hsplit
  rw [hsplit, Finset.prod_product]
  rfl

private theorem mk_primeFacGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k : ℕ) :
    Ideal.Quotient.mk G.I (primeFacGen N p k) =
      ((p.val ^ (∑ j ∈ Finset.range k, k / p.val ^ (j + 1)) : ℕ) : A ⧸ G.I) := by
  rw [primeFacGen, map_prod, Nat.cast_pow, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow, mk_denom]

private theorem primeFacGen_mul_dvd {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k m : ℕ) :
    primeFacGen N p k * primeFacGen N p m ∣ primeFacGen N p (k + m) := by
  rw [primeFacGen_eq_prod_range N p (Nat.le_add_right k m),
    primeFacGen_eq_prod_range N p (Nat.le_add_left m k), primeFacGen, ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  rw [← pow_add]
  refine pow_dvd_pow _ ?_
  have hpos : 0 < p.val ^ (j + 1) := pow_pos p.property.pos _
  exact Nat.le_div_iff_mul_le hpos |>.mpr (by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self k _) (Nat.div_mul_le_self m _))

private theorem factorialGenerator_mul_dvd {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (k m : ℕ) :
    N.factorialGenerator k * N.factorialGenerator m ∣ N.factorialGenerator (k + m) := by
  rw [factorialGenerator_eq_prod_primeFacGen N k, factorialGenerator_eq_prod_primeFacGen N m,
    factorialGenerator_eq_prod_primeFacGen N (k + m)]
  have hsub1 : primesRange k ⊆ primesRange (k + m) := fun p hp =>
    mem_primesRange.mpr (by have := mem_primesRange.mp hp; omega)
  have hsub2 : primesRange m ⊆ primesRange (k + m) := fun p hp =>
    mem_primesRange.mpr (by have := mem_primesRange.mp hp; omega)
  have heq1 : ∏ p ∈ primesRange k, primeFacGen N p k = ∏ p ∈ primesRange (k + m), primeFacGen N p k := by
    refine Finset.prod_subset hsub1 fun p _ hp => ?_
    have hgt : k < p.val := by have := mem_primesRange.not.mp hp; omega
    rw [primeFacGen]
    apply Finset.prod_eq_one
    intro j _
    rw [Nat.div_eq_of_lt (hgt.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p.val)), pow_zero]
  have heq2 : ∏ p ∈ primesRange m, primeFacGen N p m = ∏ p ∈ primesRange (k + m), primeFacGen N p m := by
    refine Finset.prod_subset hsub2 fun p _ hp => ?_
    have hgt : m < p.val := by have := mem_primesRange.not.mp hp; omega
    rw [primeFacGen]
    apply Finset.prod_eq_one
    intro j _
    rw [Nat.div_eq_of_lt (hgt.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p.val)), pow_zero]
  rw [heq1, heq2, ← Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => primeFacGen_mul_dvd N p k m

private theorem primeFacGen_mul_p {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k : ℕ) :
    primeFacGen N p (p.val * k) = N.d p ^ k * G.phi p (primeFacGen N p k) := by
  have hk : k ≤ p.val * k := Nat.le_mul_of_pos_left k p.property.pos
  rw [primeFacGen_eq_prod_range N p (Nat.le_succ (p.val * k)), Finset.prod_range_succ',
    zero_add, pow_one, Nat.mul_div_cancel_left k p.property.pos, Normalization.denom,
    Function.iterate_zero_apply, mul_comm, primeFacGen_eq_prod_range N p hk, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow, Normalization.denom, Normalization.denom, Function.iterate_succ_apply',
    pow_succ' p.val (j + 1), Nat.mul_div_mul_left k _ p.property.pos]

private def basePRem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k : ℕ) : A :=
  ∏ j ∈ Finset.range (p.val * k),
    N.denom p j ^ ((p.val * k) / p.val ^ (j + 1) - p.val * (k / p.val ^ (j + 1)))

private theorem primeFacGen_pow_p_mul_rem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k : ℕ) :
    primeFacGen N p (p.val * k) = primeFacGen N p k ^ p.val * basePRem N p k := by
  have hk : k ≤ p.val * k := Nat.le_mul_of_pos_left k p.property.pos
  rw [primeFacGen, primeFacGen_eq_prod_range N p hk, basePRem, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← pow_mul, mul_comm (k / p.val ^ (j + 1)) p.val, ← pow_add]
  congr 1
  have hle : p.val * (k / p.val ^ (j + 1)) ≤ (p.val * k) / p.val ^ (j + 1) := by
    apply (Nat.le_div_iff_mul_le (pow_pos p.property.pos _)).mpr
    calc p.val * (k / p.val ^ (j + 1)) * p.val ^ (j + 1)
        = p.val * (k / p.val ^ (j + 1) * p.val ^ (j + 1)) := mul_assoc _ _ _
      _ ≤ p.val * k := Nat.mul_le_mul_left _ (Nat.div_mul_le_self k _)
  omega

private theorem prime_dvd_denom_sub_pow {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (j : ℕ) :
    (p.val : A) ∣ N.denom p j - N.d p ^ (p.val ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, pow_one, Normalization.denom, Function.iterate_zero_apply, sub_self]
    exact dvd_zero _
  | succ j ih =>
    rw [Normalization.denom, Function.iterate_succ_apply', pow_succ, pow_mul]
    have h1 : (p.val : A) ∣ G.phi p (N.denom p j) - N.denom p j ^ p.val := by
      rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
      exact G.lambda.natCast_dvd_adams_sub_pow p.property (N.denom p j)
    have h2 : (p.val : A) ∣ N.denom p j ^ p.val - (N.d p ^ (p.val ^ j)) ^ p.val := by
      have hsub := sub_dvd_pow_sub_pow (N.denom p j) (N.d p ^ (p.val ^ j)) p.val
      exact ih.trans hsub
    have hadd := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at hadd

private theorem nat_base_p_sum (p k M : ℕ) (hp : 0 < p) :
    ∑ j ∈ Finset.range M, ((p * k) / p ^ (j + 1) - p * (k / p ^ (j + 1))) * p ^ j = k % p ^ M := by
  induction M with
  | zero => simp [Nat.mod_one]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hdigit : (p * k) / p ^ (M + 1) - p * (k / p ^ (M + 1)) = (k / p ^ M) % p := by
      have h1 : (p * k) / p ^ (M + 1) = k / p ^ M := by
        rw [pow_succ' p M, Nat.mul_div_mul_left k (p ^ M) hp]
      have h2 : k / p ^ (M + 1) = k / p ^ M / p := by
        rw [pow_succ p M, ← Nat.div_div_eq_div_mul]
      rw [h1, h2]
      have hdm := Nat.div_add_mod (k / p ^ M) p
      omega
    rw [hdigit, pow_succ, Nat.mod_mul]
    ring

private theorem prime_dvd_basePRem_sub_d_pow {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (k : ℕ) :
    (p.val : A) ∣ basePRem N p k - N.d p ^ k := by
  let e : ℕ → ℕ := fun j => (p.val * k) / p.val ^ (j + 1) - p.val * (k / p.val ^ (j + 1))
  have hsum : ∑ j ∈ Finset.range (p.val * k), e j * p.val ^ j = k := by
    rw [nat_base_p_sum p.val k (p.val * k) p.property.pos]
    apply Nat.mod_eq_of_lt
    have hk : k ≤ p.val * k := Nat.le_mul_of_pos_left k p.property.pos
    calc k ≤ p.val * k := hk
      _ < 2 ^ (p.val * k) := Nat.lt_two_pow_self
      _ ≤ p.val ^ (p.val * k) := Nat.pow_le_pow_left p.property.two_le _
  have hpow : N.d p ^ k = ∏ j ∈ Finset.range (p.val * k), (N.d p ^ (p.val ^ j)) ^ e j := by
    conv_lhs => rw [← hsum]
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul, mul_comm (p.val ^ j) (e j)]
  rw [basePRem, hpow]
  have hprod_mod : ∀ (s : Finset ℕ) (f g : ℕ → A),
      (∀ j ∈ s, (p.val : A) ∣ f j - g j) → (p.val : A) ∣ ∏ j ∈ s, f j - ∏ j ∈ s, g j := by
    classical
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : (p.val : A) ∣ (f a - g a) * ∏ j ∈ s, f j :=
        dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a s)) _
      have h2 : (p.val : A) ∣ g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j) :=
        dvd_mul_of_dvd_right (ih fun j hj => hfg j (Finset.mem_insert_of_mem hj)) _
      have hadd := dvd_add h1 h2
      convert hadd using 1
      ring
  refine hprod_mod _ _ _ fun j _ => ?_
  exact (prime_dvd_denom_sub_pow N p j).trans (sub_dvd_pow_sub_pow _ _ _)

private theorem basePRem_prime_pow {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (j : ℕ) :
    basePRem N p (p.val ^ (j + 1)) = N.denom p (j + 1) := by
  rw [basePRem, Finset.prod_eq_single (j + 1)]
  · rw [← pow_succ' p.val (j + 1), Nat.div_self (pow_pos p.property.pos _),
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right p.property.one_lt (Nat.lt_succ_self (j + 1))),
      mul_zero, Nat.sub_zero, pow_one]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hle : m + 1 ≤ j + 1 := hlt
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have h1 : p.val * p.val ^ (j + 1) / p.val ^ (m + 1) = p.val * p.val ^ d := by
        rw [hd, pow_add, ← mul_assoc, mul_comm p.val (p.val ^ (m + 1)), mul_assoc,
          Nat.mul_div_cancel_left _ (pow_pos p.property.pos _)]
      have h2 : p.val ^ (j + 1) / p.val ^ (m + 1) = p.val ^ d := by
        rw [hd, pow_add, Nat.mul_div_cancel_left _ (pow_pos p.property.pos _)]
      rw [h1, h2, Nat.sub_self, pow_zero]
    · have hgt1 : p.val * p.val ^ (j + 1) < p.val ^ (m + 1) := by
        rw [← pow_succ' p.val (j + 1)]
        exact Nat.pow_lt_pow_right p.property.one_lt (by omega)
      have hgt2 : p.val ^ (j + 1) < p.val ^ (m + 1) :=
        Nat.pow_lt_pow_right p.property.one_lt (by omega)
      rw [Nat.div_eq_of_lt hgt1, Nat.div_eq_of_lt hgt2, mul_zero, Nat.sub_zero, pow_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range]
    have h1 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (j + 1) ≤ p.val ^ (j + 1) := Nat.pow_le_pow_left p.property.two_le (j + 1)
    have h3 : p.val ^ (j + 1) ≤ p.val * p.val ^ (j + 1) :=
      Nat.le_mul_of_pos_left _ p.property.pos
    omega

private def multiPrimeFacGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α : Fin r.val →₀ ℕ) : A :=
  ∏ i : Fin r.val, primeFacGen N p (α i)

private def multiFacGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) : A :=
  ∏ i : Fin r.val, N.factorialGenerator (α i)

private theorem multiPrimeFacGen_mem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α : Fin r.val →₀ ℕ) :
    multiPrimeFacGen N r p α ∈ basePrimeDenoms N p :=
  Submonoid.prod_mem _ fun i _ => primeFacGen_mem_basePrimeDenoms N p (α i)

private theorem multiFacGen_mem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) :
    multiFacGen N r α ∈ N.denoms := by
  refine Submonoid.prod_mem _ fun i _ => ?_
  rw [Normalization.factorialGenerator]
  exact Submonoid.prod_mem _ fun j _ => Submonoid.pow_mem _
    ((le_sup_right : Submonoid.closure _ ≤ N.denoms) (Submonoid.subset_closure ⟨j, rfl⟩)) _

private theorem multiPrimeFacGen_dvd_multiFacGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α : Fin r.val →₀ ℕ) :
    multiPrimeFacGen N r p α ∣ multiFacGen N r α := by
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [factorialGenerator_eq_prod_primeFacGen N (α i)]
  by_cases hp : p.val < α i + 1
  · exact Finset.dvd_prod_of_mem _ (mem_primesRange.mpr hp)
  · have h1 : primeFacGen N p (α i) = 1 := by
      rw [primeFacGen]
      apply Finset.prod_eq_one
      intro j _
      have hlt : α i < p.val ^ (j + 1) :=
        lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.succ_ne_zero j) p.val)
      rw [Nat.div_eq_of_lt hlt, pow_zero]
    rw [h1]
    exact one_dvd _

private theorem multiPrimeFacGen_mul_dvd {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α β : Fin r.val →₀ ℕ) :
    multiPrimeFacGen N r p α * multiPrimeFacGen N r p β ∣ multiPrimeFacGen N r p (α + β) := by
  rw [multiPrimeFacGen, multiPrimeFacGen, multiPrimeFacGen, ← Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => primeFacGen_mul_dvd N p (α i) (β i)

private theorem multiFacGen_mul_dvd {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α β : Fin r.val →₀ ℕ) :
    multiFacGen N r α * multiFacGen N r β ∣ multiFacGen N r (α + β) := by
  rw [multiFacGen, multiFacGen, multiFacGen, ← Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => factorialGenerator_mul_dvd N (α i) (β i)

private theorem multiPrimeFacGen_nsmul_p {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α : Fin r.val →₀ ℕ) :
    multiPrimeFacGen N r p (p.val • α) =
      N.d p ^ α.degree * G.phi p (multiPrimeFacGen N r p α) := by
  rw [multiPrimeFacGen, multiPrimeFacGen, map_prod, Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul, primeFacGen_mul_p]

private theorem multiPrimeFacGen_pow_p_mul_rem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α : Fin r.val →₀ ℕ) :
    multiPrimeFacGen N r p (p.val • α) =
      multiPrimeFacGen N r p α ^ p.val * (∏ i : Fin r.val, basePRem N p (α i)) := by
  rw [multiPrimeFacGen, multiPrimeFacGen, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul, primeFacGen_pow_p_mul_rem]

private theorem prime_dvd_multiRem_sub_d_pow {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α : Fin r.val →₀ ℕ) :
    (p.val : A) ∣ (∏ i : Fin r.val, basePRem N p (α i)) - N.d p ^ α.degree := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  have hprod_mod : ∀ (s : Finset (Fin r.val)) (f g : Fin r.val → A),
      (∀ i ∈ s, (p.val : A) ∣ f i - g i) → (p.val : A) ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i := by
    classical
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : (p.val : A) ∣ (f a - g a) * ∏ j ∈ s, f j :=
        dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a s)) _
      have h2 : (p.val : A) ∣ g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j) :=
        dvd_mul_of_dvd_right (ih fun j hj => hfg j (Finset.mem_insert_of_mem hj)) _
      have hadd := dvd_add h1 h2
      convert hadd using 1
      ring
  exact hprod_mod _ _ _ fun i _ => prime_dvd_basePRem_sub_d_pow N p (α i)

private theorem toric_adams_eq {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) {m : ℕ} (hm : m ≠ 0) (f : MvPolynomial (Fin r.val) A) :
    (lambdaAlgebra N r).lambda.adams m f =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.special.adamsRingHom hm))
        (fun i : Fin r.val => MvPolynomial.X i ^ m) f := by
  have hspec := (lambdaAlgebra_exists r N).exists.choose_spec
  rw [← (lambdaAlgebra N r).special.coe_adamsRingHom hm]
  refine RingHom.congr_fun ?_ f
  apply MvPolynomial.ringHom_ext
  · intro a
    let hhom : PreLambdaHom G.lambda (lambdaAlgebra N r).lambda :=
      { __ := (MvPolynomial.C : A →+* MvPolynomial (Fin r.val) A)
        map_lambda' := fun n b => ((lambdaAlgebra N r).map_lambda n b).symm }
    rw [(lambdaAlgebra N r).special.coe_adamsRingHom hm, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, G.special.coe_adamsRingHom]
    exact (hhom.map_adams m a).symm
  · intro i
    rw [(lambdaAlgebra N r).special.coe_adamsRingHom hm, MvPolynomial.eval₂Hom_X']
    exact hspec m hm i

private def basePhiLoc {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) :
    Localization (basePrimeDenoms N p) →+* Localization (basePrimeDenoms N p) :=
  IsLocalization.map (M := basePrimeDenoms N p) (T := basePrimeDenoms N p) _
    (G.phi p) (fun {_} hs => basePrimeDenoms_phi_stable N p hs)

private theorem basePhiLoc_algebraMap {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (a : A) :
    basePhiLoc N p (algebraMap A (Localization (basePrimeDenoms N p)) a) =
      algebraMap A (Localization (basePrimeDenoms N p)) (G.phi p a) :=
  IsLocalization.map_eq (M := basePrimeDenoms N p) (T := basePrimeDenoms N p)
    (fun {_} hs => basePrimeDenoms_phi_stable N p hs) a

private theorem basePhiLoc_mk' {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) (a : A) (s : basePrimeDenoms N p) :
    basePhiLoc N p (IsLocalization.mk' (Localization (basePrimeDenoms N p)) a s) =
      IsLocalization.mk' (Localization (basePrimeDenoms N p)) (G.phi p a)
        ⟨G.phi p s.1, basePrimeDenoms_phi_stable N p s.2⟩ :=
  IsLocalization.map_mk' (M := basePrimeDenoms N p) (T := basePrimeDenoms N p)
    (fun {_} hs => basePrimeDenoms_phi_stable N p hs) a s

private theorem locPrimeEquiv_frobenius {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes)
    (z : Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p)) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI := N.localizedDelta (lambdaAlgebra N r) p
    locPrimeEquiv N r p (DeltaRing.frobenius p.val _ z) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (basePhiLoc N p))
        (fun i : Fin r.val => MvPolynomial.X i ^ p.val) (locPrimeEquiv N r p z) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ := N.localizedDelta (lambdaAlgebra N r) p
  have h : (locPrimeEquiv N r p).toRingHom.comp (DeltaRing.frobenius p.val _) =
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (basePhiLoc N p))
        (fun i : Fin r.val => MvPolynomial.X i ^ p.val)).comp (locPrimeEquiv N r p).toRingHom := by
    apply IsLocalization.ringHom_ext (N.primeDenoms (MvPolynomial (Fin r.val) A) p)
    apply MvPolynomial.ringHom_ext
    · intro a
      change locPrimeEquiv N r p (DeltaRing.frobenius p.val _ (algebraMap _ _ (MvPolynomial.C a))) =
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (basePhiLoc N p))
          (fun i : Fin r.val => MvPolynomial.X i ^ p.val)
          (locPrimeEquiv N r p (algebraMap _ _ (MvPolynomial.C a)))
      have hδ := (N.existsUnique_localizedDelta (lambdaAlgebra N r) p).exists.choose_spec
        (MvPolynomial.C a)
      have hfrob : DeltaRing.frobenius p.val _
            (algebraMap (MvPolynomial (Fin r.val) A)
              (Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p)) (MvPolynomial.C a)) =
          algebraMap (MvPolynomial (Fin r.val) A)
            (Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p))
            ((lambdaAlgebra N r).lambda.adams p.val (MvPolynomial.C a)) := by
        rw [DeltaRing.frobenius_apply]
        exact hδ.symm
      rw [hfrob, toric_adams_eq N r p.property.ne_zero, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        G.special.coe_adamsRingHom, AlgEquiv.commutes, AlgEquiv.commutes]
      change MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p)))
          (MvPolynomial.C (G.lambda.adams p.val a)) =
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (basePhiLoc N p)) _
          (MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p))) (MvPolynomial.C a))
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        basePhiLoc_algebraMap, GlobalPrism.phi, G.special.coe_adamsRingHom]
    · intro i
      change locPrimeEquiv N r p (DeltaRing.frobenius p.val _ (algebraMap _ _ (MvPolynomial.X i))) =
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (basePhiLoc N p))
          (fun i : Fin r.val => MvPolynomial.X i ^ p.val)
          (locPrimeEquiv N r p (algebraMap _ _ (MvPolynomial.X i)))
      have hδ := (N.existsUnique_localizedDelta (lambdaAlgebra N r) p).exists.choose_spec
        (MvPolynomial.X i)
      have hfrob : DeltaRing.frobenius p.val _
            (algebraMap (MvPolynomial (Fin r.val) A)
              (Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p)) (MvPolynomial.X i)) =
          algebraMap (MvPolynomial (Fin r.val) A)
            (Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p))
            ((lambdaAlgebra N r).lambda.adams p.val (MvPolynomial.X i)) := by
        rw [DeltaRing.frobenius_apply]
        exact hδ.symm
      rw [hfrob, toric_adams_eq N r p.property.ne_zero, MvPolynomial.eval₂Hom_X',
        AlgEquiv.commutes, AlgEquiv.commutes]
      change MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p)))
          (MvPolynomial.X i ^ p.val) =
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (basePhiLoc N p)) _
          (MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p))) (MvPolynomial.X i))
      rw [map_pow, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  exact RingHom.congr_fun h z

private def primeFracSubalg {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) :
    Subalgebra (MvPolynomial (Fin r.val) A)
      (MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))) where
  carrier := {f | ∀ α : Fin r.val →₀ ℕ, ∃ a : A,
    algebraMap A (Localization (basePrimeDenoms N p)) (multiPrimeFacGen N r p α) * f.coeff α =
      algebraMap A (Localization (basePrimeDenoms N p)) a}
  mul_mem' {f g} hf hg γ := by
    classical
    rw [MvPolynomial.coeff_mul]
    rw [Finset.mul_sum]
    have hterm : ∀ x ∈ Finset.antidiagonal γ, ∃ a : A,
        algebraMap A (Localization (basePrimeDenoms N p)) (multiPrimeFacGen N r p γ) *
          (f.coeff x.1 * g.coeff x.2) =
          algebraMap A (Localization (basePrimeDenoms N p)) a := by
      intro x hx
      have hxy : x.1 + x.2 = γ := Finset.mem_antidiagonal.mp hx
      obtain ⟨a₁, ha₁⟩ := hf x.1
      obtain ⟨a₂, ha₂⟩ := hg x.2
      obtain ⟨c, hc⟩ := multiPrimeFacGen_mul_dvd N r p x.1 x.2
      refine ⟨c * a₁ * a₂, ?_⟩
      rw [← hxy, hc, map_mul, map_mul, map_mul, map_mul]
      calc algebraMap A _ (multiPrimeFacGen N r p x.1) *
            algebraMap A _ (multiPrimeFacGen N r p x.2) * algebraMap A _ c *
            (f.coeff x.1 * g.coeff x.2)
          = algebraMap A _ c *
            (algebraMap A _ (multiPrimeFacGen N r p x.1) * f.coeff x.1) *
            (algebraMap A _ (multiPrimeFacGen N r p x.2) * g.coeff x.2) := by ring
        _ = algebraMap A _ c * algebraMap A _ a₁ * algebraMap A _ a₂ := by rw [ha₁, ha₂]
    choose a ha using hterm
    refine ⟨∑ x ∈ (Finset.antidiagonal γ).attach, a x.1 x.2, ?_⟩
    rw [map_sum, ← Finset.sum_attach (Finset.antidiagonal γ)]
    exact Finset.sum_congr rfl fun x _ => ha x.1 x.2
  add_mem' {f g} hf hg α := by
    obtain ⟨a, ha⟩ := hf α
    obtain ⟨b, hb⟩ := hg α
    refine ⟨a + b, ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, ha, hb, map_add]
  algebraMap_mem' f α := by
    refine ⟨multiPrimeFacGen N r p α * f.coeff α, ?_⟩
    change algebraMap A _ (multiPrimeFacGen N r p α) *
      (MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p))) f).coeff α = _
    rw [MvPolynomial.coeff_map, map_mul]

private def fracSubalg {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    Subalgebra (MvPolynomial (Fin r.val) A)
      (MvPolynomial (Fin r.val) (Localization N.denoms)) where
  carrier := {f | ∀ α : Fin r.val →₀ ℕ, ∃ a : A,
    algebraMap A (Localization N.denoms) (multiFacGen N r α) * f.coeff α =
      algebraMap A (Localization N.denoms) a}
  mul_mem' {f g} hf hg γ := by
    classical
    rw [MvPolynomial.coeff_mul, Finset.mul_sum]
    have hterm : ∀ x ∈ Finset.antidiagonal γ, ∃ a : A,
        algebraMap A (Localization N.denoms) (multiFacGen N r γ) *
          (f.coeff x.1 * g.coeff x.2) =
          algebraMap A (Localization N.denoms) a := by
      intro x hx
      have hxy : x.1 + x.2 = γ := Finset.mem_antidiagonal.mp hx
      obtain ⟨a₁, ha₁⟩ := hf x.1
      obtain ⟨a₂, ha₂⟩ := hg x.2
      obtain ⟨c, hc⟩ := multiFacGen_mul_dvd N r x.1 x.2
      refine ⟨c * a₁ * a₂, ?_⟩
      rw [← hxy, hc, map_mul, map_mul, map_mul, map_mul]
      calc algebraMap A _ (multiFacGen N r x.1) *
            algebraMap A _ (multiFacGen N r x.2) * algebraMap A _ c *
            (f.coeff x.1 * g.coeff x.2)
          = algebraMap A _ c *
            (algebraMap A _ (multiFacGen N r x.1) * f.coeff x.1) *
            (algebraMap A _ (multiFacGen N r x.2) * g.coeff x.2) := by ring
        _ = algebraMap A _ c * algebraMap A _ a₁ * algebraMap A _ a₂ := by rw [ha₁, ha₂]
    choose a ha using hterm
    refine ⟨∑ x ∈ (Finset.antidiagonal γ).attach, a x.1 x.2, ?_⟩
    rw [map_sum, ← Finset.sum_attach (Finset.antidiagonal γ)]
    exact Finset.sum_congr rfl fun x _ => ha x.1 x.2
  add_mem' {f g} hf hg α := by
    obtain ⟨a, ha⟩ := hf α
    obtain ⟨b, hb⟩ := hg α
    refine ⟨a + b, ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, ha, hb, map_add]
  algebraMap_mem' f α := by
    refine ⟨multiFacGen N r α * f.coeff α, ?_⟩
    change algebraMap A _ (multiFacGen N r α) *
      (MvPolynomial.map (algebraMap A (Localization N.denoms)) f).coeff α = _
    rw [MvPolynomial.coeff_map, map_mul]

private theorem isUnit_prime_in_baseLoc {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes) :
    IsUnit (p.val : Localization (basePrimeDenoms N p)) := by
  have hp : (p.val : A) ∈ basePrimeDenoms N p := mem_basePrimeDenoms_left N p
  simpa only [map_natCast] using
    IsLocalization.map_units (Localization (basePrimeDenoms N p)) ⟨(p.val : A), hp⟩

private theorem delta_monomial_primeFrac {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (α : Fin r.val →₀ ℕ) (a : A) :
    let z := (locPrimeEquiv N r p).symm
      (MvPolynomial.monomial α
        (IsLocalization.mk' (Localization (basePrimeDenoms N p)) a
          ⟨multiPrimeFacGen N r p α, multiPrimeFacGen_mem N r p α⟩))
    ∃ w : A,
      (p.val : A) * w = G.phi p a * N.d p ^ α.degree -
        a ^ p.val * (∏ i : Fin r.val, basePRem N p (α i)) ∧
      locPrimeEquiv N r p ((N.localizedDelta (lambdaAlgebra N r) p).delta z) =
        MvPolynomial.monomial (p.val • α)
          (IsLocalization.mk' (Localization (basePrimeDenoms N p)) w
            ⟨multiPrimeFacGen N r p (p.val • α), multiPrimeFacGen_mem N r p (p.val • α)⟩) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ := N.localizedDelta (lambdaAlgebra N r) p
  let Sp := basePrimeDenoms N p
  let Rp := Localization Sp
  let B := multiPrimeFacGen N r p α
  let B' := multiPrimeFacGen N r p (p.val • α)
  let c₁ := N.d p ^ α.degree
  let c₂ := ∏ i : Fin r.val, basePRem N p (α i)
  have h1 : (p.val : A) ∣ G.phi p a - a ^ p.val := by
    rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
    exact G.lambda.natCast_dvd_adams_sub_pow p.property a
  have h2 : (p.val : A) ∣ c₂ - c₁ := prime_dvd_multiRem_sub_d_pow N r p α
  have hdvd : (p.val : A) ∣ G.phi p a * c₁ - a ^ p.val * c₂ := by
    have ha := dvd_mul_of_dvd_left h1 c₁
    have hb := dvd_mul_of_dvd_right h2 (a ^ p.val)
    have hsub := dvd_sub ha hb
    convert hsub using 1
    ring
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨w, hw.symm, ?_⟩
  let f : MvPolynomial (Fin r.val) Rp :=
    MvPolynomial.monomial α (IsLocalization.mk' Rp a ⟨B, multiPrimeFacGen_mem N r p α⟩)
  let z := (locPrimeEquiv N r p).symm f
  have hz : locPrimeEquiv N r p z = f := (locPrimeEquiv N r p).apply_symm_apply f
  have hfrob_eq : (p.val : MvPolynomial (Fin r.val) Rp) *
      locPrimeEquiv N r p ((N.localizedDelta (lambdaAlgebra N r) p).delta z) =
      locPrimeEquiv N r p (DeltaRing.frobenius p.val _ z) - f ^ p.val := by
    have hfr := DeltaRing.frobenius_apply (p := p.val) z
    have hmap := congrArg (locPrimeEquiv N r p) hfr
    rw [map_add, map_pow, map_mul, map_natCast, hz] at hmap
    exact eq_sub_of_add_eq' hmap.symm
  have hphi_f : locPrimeEquiv N r p (DeltaRing.frobenius p.val _ z) =
      MvPolynomial.monomial (p.val • α)
        (IsLocalization.mk' Rp (G.phi p a)
          ⟨G.phi p B, basePrimeDenoms_phi_stable N p (multiPrimeFacGen_mem N r p α)⟩) := by
    rw [locPrimeEquiv_frobenius N r p z, hz, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
    have hbase : basePhiLoc N p (IsLocalization.mk' Rp a ⟨B, multiPrimeFacGen_mem N r p α⟩) =
        IsLocalization.mk' Rp (G.phi p a)
          ⟨G.phi p B, basePrimeDenoms_phi_stable N p (multiPrimeFacGen_mem N r p α)⟩ :=
      basePhiLoc_mk' N p a ⟨B, multiPrimeFacGen_mem N r p α⟩
    rw [hbase, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
    congr 1
    have hsupp : (p.val • α).support = α.support := by
      ext i
      simp only [Finsupp.mem_support_iff, Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul,
        mul_ne_zero_iff]
      exact and_iff_right p.property.ne_zero
    rw [hsupp]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul, pow_mul]
  have hpow_f : f ^ p.val =
      MvPolynomial.monomial (p.val • α)
        (IsLocalization.mk' Rp (a ^ p.val)
          ⟨B ^ p.val, Submonoid.pow_mem _ (multiPrimeFacGen_mem N r p α) _⟩) := by
    rw [MvPolynomial.monomial_pow]
    congr 1
    rw [← IsLocalization.mk'_pow]
    rfl
  have hB1 : B' = c₁ * G.phi p B := multiPrimeFacGen_nsmul_p N r p α
  have hB2 : B' = B ^ p.val * c₂ := multiPrimeFacGen_pow_p_mul_rem N r p α
  have hcoeff_eq :
      IsLocalization.mk' Rp (G.phi p a)
        ⟨G.phi p B, basePrimeDenoms_phi_stable N p (multiPrimeFacGen_mem N r p α)⟩ -
      IsLocalization.mk' Rp (a ^ p.val)
        ⟨B ^ p.val, Submonoid.pow_mem _ (multiPrimeFacGen_mem N r p α) _⟩ =
      (p.val : Rp) * IsLocalization.mk' Rp w ⟨B', multiPrimeFacGen_mem N r p (p.val • α)⟩ := by
    have hmul_B' : algebraMap A Rp B' *
        (IsLocalization.mk' Rp (G.phi p a)
          ⟨G.phi p B, basePrimeDenoms_phi_stable N p (multiPrimeFacGen_mem N r p α)⟩ -
        IsLocalization.mk' Rp (a ^ p.val)
          ⟨B ^ p.val, Submonoid.pow_mem _ (multiPrimeFacGen_mem N r p α) _⟩) =
        algebraMap A Rp B' *
          ((p.val : Rp) * IsLocalization.mk' Rp w
            ⟨B', multiPrimeFacGen_mem N r p (p.val • α)⟩) := by
      rw [mul_sub]
      have ht1 : algebraMap A Rp B' *
          IsLocalization.mk' Rp (G.phi p a)
            ⟨G.phi p B, basePrimeDenoms_phi_stable N p (multiPrimeFacGen_mem N r p α)⟩ =
          algebraMap A Rp (G.phi p a * c₁) := by
        rw [hB1, map_mul, mul_assoc, mul_mk'_eq, ← map_mul, mul_comm]
      have ht2 : algebraMap A Rp B' *
          IsLocalization.mk' Rp (a ^ p.val)
            ⟨B ^ p.val, Submonoid.pow_mem _ (multiPrimeFacGen_mem N r p α) _⟩ =
          algebraMap A Rp (a ^ p.val * c₂) := by
        rw [hB2, map_mul, mul_comm (algebraMap A Rp (B ^ p.val)), mul_assoc, mul_mk'_eq,
          ← map_mul, mul_comm]
      have ht3 : algebraMap A Rp B' *
          ((p.val : Rp) * IsLocalization.mk' Rp w
            ⟨B', multiPrimeFacGen_mem N r p (p.val • α)⟩) =
          algebraMap A Rp ((p.val : A) * w) := by
        rw [mul_left_comm, mul_mk'_eq, map_mul, map_natCast]
      rw [ht1, ht2, ht3, ← map_sub, hw]
    exact (IsLocalization.map_units Rp ⟨B', multiPrimeFacGen_mem N r p (p.val • α)⟩).mul_left_cancel
      hmul_B'
  have hRHS : locPrimeEquiv N r p (DeltaRing.frobenius p.val _ z) - f ^ p.val =
      (p.val : MvPolynomial (Fin r.val) Rp) *
        MvPolynomial.monomial (p.val • α)
          (IsLocalization.mk' Rp w ⟨B', multiPrimeFacGen_mem N r p (p.val • α)⟩) := by
    rw [hphi_f, hpow_f, ← map_sub, hcoeff_eq, ← MvPolynomial.C_mul_monomial, map_natCast]
  rw [hRHS] at hfrob_eq
  have hunit_p : IsUnit (p.val : MvPolynomial (Fin r.val) Rp) := by
    rw [← map_natCast (MvPolynomial.C : Rp →+* MvPolynomial (Fin r.val) Rp)]
    exact (isUnit_prime_in_baseLoc N p).map _
  exact hunit_p.mul_left_cancel hfrob_eq

private theorem primeFractions_le_primeFracSubalg {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) :
    N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p ≤
      (primeFracSubalg N r p).comap (locPrimeEquiv N r p).toAlgHom := by
  refine sInf_le ⟨?_, ?_⟩
  · intro x hx
    change locPrimeEquiv N r p (N.fraction (lambdaAlgebra N r) p x) ∈ primeFracSubalg N r p
    have hfrac : locPrimeEquiv N r p (N.fraction (lambdaAlgebra N r) p x) =
        MvPolynomial.C (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ⟨N.d p, mem_basePrimeDenoms_d N p⟩) *
        MvPolynomial.map (algebraMap A (Localization (basePrimeDenoms N p)))
          ((lambdaAlgebra N r).lambda.adams p.val x) := by
      have hmul : algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C (N.d p)) *
          N.fraction (lambdaAlgebra N r) p x =
          algebraMap (MvPolynomial (Fin r.val) A) _ ((lambdaAlgebra N r).lambda.adams p.val x) := by
        rw [Normalization.fraction, Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec' (M := N.primeDenoms (MvPolynomial (Fin r.val) A) p)
          (Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p))
          ((lambdaAlgebra N r).lambda.adams p.val x) _
      have hmap := congrArg (locPrimeEquiv N r p) hmul
      rw [map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at hmap
      have hC : algebraMap (MvPolynomial (Fin r.val) A)
            (MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))) (MvPolynomial.C (N.d p)) =
          MvPolynomial.C (algebraMap A (Localization (basePrimeDenoms N p)) (N.d p)) := by
        change MvPolynomial.map _ (MvPolynomial.C (N.d p)) = _
        rw [MvPolynomial.map_C]
      rw [hC] at hmap
      have hu : IsUnit (MvPolynomial.C (algebraMap A (Localization (basePrimeDenoms N p)) (N.d p)) :
          MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))) :=
        (IsLocalization.map_units _ ⟨N.d p, mem_basePrimeDenoms_d N p⟩).map _
      apply hu.mul_left_cancel
      rw [hmap, ← mul_assoc, ← map_mul, mul_mk'_eq, map_one, MvPolynomial.C_1, one_mul]
      rfl
    rw [hfrac]
    intro γ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      toric_adams_eq N r p.property.ne_zero]
    by_cases hγ : γ = 0
    · subst hγ
      have hconst : MvPolynomial.constantCoeff x ∈ G.I := by
        rw [RingHom.mem_ker, augmentation, MvPolynomial.eval₂Hom_zero'] at hx
        exact Ideal.Quotient.eq_zero_iff_mem.mp hx
      have hphi_mem : G.phi p (MvPolynomial.constantCoeff x) ∈ Ideal.span {N.d p} := by
        rw [N.generates p]
        exact G.map_I_le p (Ideal.mem_map_of_mem _ hconst)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hphi_mem
      have hcoeff0 : (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.special.adamsRingHom p.property.ne_zero))
          (fun i : Fin r.val => MvPolynomial.X i ^ p.val) x).coeff 0 =
          G.phi p (MvPolynomial.constantCoeff x) := by
        rw [← MvPolynomial.constantCoeff_eq]
        have hcomp : MvPolynomial.constantCoeff.comp
            (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.special.adamsRingHom p.property.ne_zero))
              (fun i : Fin r.val => MvPolynomial.X i ^ p.val)) =
            (G.phi p).comp MvPolynomial.constantCoeff := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [GlobalPrism.phi]
          · intro i; simp [zero_pow p.property.ne_zero]
        exact RingHom.congr_fun hcomp x
      rw [hcoeff0, hc, map_mul]
      refine ⟨multiPrimeFacGen N r p 0 * c, ?_⟩
      rw [map_mul]
      have h1 : IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ⟨N.d p, mem_basePrimeDenoms_d N p⟩ *
          algebraMap A (Localization (basePrimeDenoms N p)) (N.d p) = 1 := by
        rw [mul_comm, mul_mk'_eq, map_one]
      calc algebraMap A _ (multiPrimeFacGen N r p 0) *
            (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨N.d p, mem_basePrimeDenoms_d N p⟩ *
              (algebraMap A _ (N.d p) * algebraMap A _ c))
          = algebraMap A _ (multiPrimeFacGen N r p 0) *
            ((IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨N.d p, mem_basePrimeDenoms_d N p⟩ * algebraMap A _ (N.d p)) *
              algebraMap A _ c) := by ring
        _ = algebraMap A _ (multiPrimeFacGen N r p 0) * algebraMap A _ c := by rw [h1, one_mul]
    · by_cases hdvd_γ : ∃ α : Fin r.val →₀ ℕ, p.val • α = γ
      · obtain ⟨α, rfl⟩ := hdvd_γ
        have hα0 : α ≠ 0 := fun h => hγ (by rw [h, smul_zero])
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα0
        have hdp_dvd : N.d p ∣ multiPrimeFacGen N r p (p.val • α) := by
          rw [multiPrimeFacGen_nsmul_p]
          have hdeg : 0 < α.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
              ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
          exact dvd_mul_of_dvd_left (dvd_pow_self _ hdeg.ne') _
        obtain ⟨q, hq⟩ := hdp_dvd
        let c := (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (G.special.adamsRingHom p.property.ne_zero))
            (fun i : Fin r.val => MvPolynomial.X i ^ p.val) x).coeff (p.val • α)
        refine ⟨q * c, ?_⟩
        rw [hq, map_mul, map_mul]
        have h1 : algebraMap A (Localization (basePrimeDenoms N p)) (N.d p) *
            IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
              ⟨N.d p, mem_basePrimeDenoms_d N p⟩ = 1 := by
          rw [mul_mk'_eq, map_one]
        calc algebraMap A _ (N.d p) * algebraMap A _ q *
              (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                  ⟨N.d p, mem_basePrimeDenoms_d N p⟩ * algebraMap A _ c)
            = (algebraMap A _ (N.d p) *
                IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                  ⟨N.d p, mem_basePrimeDenoms_d N p⟩) *
              (algebraMap A _ q * algebraMap A _ c) := by ring
          _ = algebraMap A _ q * algebraMap A _ c := by rw [h1, one_mul]
      · have hzero : ∀ g : MvPolynomial (Fin r.val) A,
            (MvPolynomial.eval₂Hom
              (MvPolynomial.C.comp (G.special.adamsRingHom p.property.ne_zero))
              (fun i : Fin r.val => MvPolynomial.X i ^ p.val) g).coeff γ = 0 := by
          intro g
          induction g using MvPolynomial.induction_on' with
          | monomial α a =>
            rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
            have hmon : MvPolynomial.C (G.special.adamsRingHom p.property.ne_zero a) *
                α.prod (fun i k => (MvPolynomial.X i ^ p.val) ^ k) =
                MvPolynomial.monomial (p.val • α) (G.special.adamsRingHom p.property.ne_zero a) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
              congr 1
              have hsupp : (p.val • α).support = α.support := by
                ext i
                simp only [Finsupp.mem_support_iff, Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul,
                  mul_ne_zero_iff]
                exact and_iff_right p.property.ne_zero
              rw [hsupp]
              apply Finset.prod_congr rfl
              intro i _
              rw [Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul, pow_mul]
            have hne : p.val • α ≠ γ := fun h => hdvd_γ ⟨α, h⟩
            rw [hmon, MvPolynomial.coeff_monomial]
            simp only [hne, ↓reduceIte]
          | add f₁ f₂ h₁ h₂ =>
            rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
        rw [hzero x, map_zero, mul_zero, mul_zero]
        exact ⟨0, (map_zero _).symm⟩
  · intro z hz
    let _ : Fact p.val.Prime := ⟨p.property⟩
    let _ := N.localizedDelta (lambdaAlgebra N r) p
    change locPrimeEquiv N r p ((N.localizedDelta (lambdaAlgebra N r) p).delta z) ∈
      primeFracSubalg N r p
    let f := locPrimeEquiv N r p z
    have hzf : z = (locPrimeEquiv N r p).symm f := ((locPrimeEquiv N r p).symm_apply_apply z).symm
    rw [hzf]
    have hf : f ∈ primeFracSubalg N r p := hz
    have hrec : ∀ (s : Finset (Fin r.val →₀ ℕ)) (g : MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))),
        g.support ⊆ s → g ∈ primeFracSubalg N r p →
        locPrimeEquiv N r p ((N.localizedDelta (lambdaAlgebra N r) p).delta ((locPrimeEquiv N r p).symm g)) ∈
          primeFracSubalg N r p := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro g hg _
        have hg0 : g = 0 := by
          ext α
          by_contra h
          exact Finset.notMem_empty α (hg (MvPolynomial.mem_support_iff.mpr h))
        rw [hg0, map_zero, DeltaRing.delta_zero, map_zero]
        exact zero_mem _
      | insert α s hα ih =>
        intro g hgs hg
        let m : MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p)) :=
          MvPolynomial.monomial α (g.coeff α)
        let g' : MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p)) := g - m
        have hgm : g = m + g' := (add_sub_cancel m g).symm
        have hm_mem : m ∈ primeFracSubalg N r p := by
          intro β
          rw [MvPolynomial.coeff_monomial]
          by_cases hβ : α = β
          · subst hβ; simp only [↓reduceIte]; exact hg α
          · simp only [hβ, ↓reduceIte, mul_zero]; exact ⟨0, (map_zero _).symm⟩
        have hg'_mem : g' ∈ primeFracSubalg N r p := sub_mem hg hm_mem
        have hg'_supp : g'.support ⊆ s := by
          intro β hβ
          have hβne : β ≠ α := by
            intro heq; subst heq
            rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
              MvPolynomial.coeff_monomial] at hβ
            simp only [↓reduceIte, sub_self] at hβ
            exact hβ rfl
          have hβg : β ∈ g.support := by
            rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
              MvPolynomial.coeff_monomial] at hβ
            simp only [hβne.symm, ↓reduceIte, sub_zero] at hβ
            exact MvPolynomial.mem_support_iff.mpr hβ
          exact (Finset.mem_insert.mp (hgs hβg)).resolve_left hβne
        have hm_delta : locPrimeEquiv N r p
            ((N.localizedDelta (lambdaAlgebra N r) p).delta ((locPrimeEquiv N r p).symm m)) ∈
            primeFracSubalg N r p := by
          obtain ⟨a, ha⟩ := hg α
          have hm_eq : m = MvPolynomial.monomial α
              (IsLocalization.mk' (Localization (basePrimeDenoms N p)) a
                ⟨multiPrimeFacGen N r p α, multiPrimeFacGen_mem N r p α⟩) := by
            dsimp only [m]
            congr 1
            apply (IsLocalization.map_units (Localization (basePrimeDenoms N p))
              ⟨multiPrimeFacGen N r p α, multiPrimeFacGen_mem N r p α⟩).mul_left_cancel
            exact ha.trans (mul_mk'_eq a (multiPrimeFacGen N r p α) (multiPrimeFacGen_mem N r p α)).symm
          rw [hm_eq]
          obtain ⟨w, _, hw⟩ := delta_monomial_primeFrac N r p α a
          rw [hw]
          intro β
          rw [MvPolynomial.coeff_monomial]
          by_cases hβ : p.val • α = β
          · subst hβ
            simp only [↓reduceIte]
            rw [mul_mk'_eq]
            exact ⟨w, rfl⟩
          · simp only [hβ, ↓reduceIte, mul_zero]; exact ⟨0, (map_zero _).symm⟩
        rw [hgm, map_add, DeltaRing.delta_add, map_add, map_add, DeltaRing.map_addCorrection,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        refine add_mem (add_mem hm_delta (ih g' hg'_supp hg'_mem)) ?_
        rw [DeltaRing.addCorrection_def]
        refine neg_mem (sum_mem fun k _ => ?_)
        exact mul_mem (mul_mem (pow_mem hm_mem k) (pow_mem hg'_mem (p.val - k))) (natCast_mem _ _)
    exact hrec f.support f (Finset.Subset.refl _) hf

private theorem fractions_le_fracSubalg {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    {z : Localization (N.allDenoms (MvPolynomial (Fin r.val) A))}
    (hz : z ∈ N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    locAllEquiv N r z ∈ fracSubalg N r := by
  have hle : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) ≤
      (fracSubalg N r).comap (locAllEquiv N r).toAlgHom := by
    rw [Normalization.fractions, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨p, rfl⟩, y, hy, rfl⟩
    change locAllEquiv N r (N.includeLocalization p y) ∈ fracSubalg N r
    rw [locAllEquiv_includeLocalization]
    have hyp : locPrimeEquiv N r p y ∈ primeFracSubalg N r p :=
      primeFractions_le_primeFracSubalg N r p hy
    intro α
    obtain ⟨a, ha⟩ := hyp α
    obtain ⟨c, hc⟩ := multiPrimeFacGen_dvd_multiFacGen N r p α
    refine ⟨c * a, ?_⟩
    rw [MvPolynomial.coeff_map, hc, map_mul, map_mul]
    have hmap := congrArg (baseIncludeLoc N p) ha
    rw [map_mul, baseIncludeLoc_algebraMap, baseIncludeLoc_algebraMap] at hmap
    calc algebraMap A _ (multiPrimeFacGen N r p α) * algebraMap A _ c *
          baseIncludeLoc N p ((locPrimeEquiv N r p y).coeff α)
        = algebraMap A _ c *
          (algebraMap A _ (multiPrimeFacGen N r p α) *
            baseIncludeLoc N p ((locPrimeEquiv N r p y).coeff α)) := by ring
      _ = algebraMap A _ c * algebraMap A _ a := by rw [hmap]
  exact hle hz

private theorem mem_primeFractions_fraction {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) {x : MvPolynomial (Fin r.val) A}
    (hx : x ∈ RingHom.ker (augmentation r G)) :
    N.fraction (lambdaAlgebra N r) p x ∈
      N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p := by
  have hle : Algebra.adjoin (MvPolynomial (Fin r.val) A) {N.fraction (lambdaAlgebra N r) p x} ≤
      N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p := by
    rw [Normalization.primeFractions]
    refine le_sInf fun B hB => Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (hB.1 x hx))
  exact hle (Algebra.subset_adjoin (Set.mem_singleton _))

private theorem mem_primeFractions_delta {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes)
    {z : Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p)}
    (hz : z ∈ N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p) :
    (N.localizedDelta (lambdaAlgebra N r) p).delta z ∈
      N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p := by
  have hle : Algebra.adjoin (MvPolynomial (Fin r.val) A)
        {(N.localizedDelta (lambdaAlgebra N r) p).delta z} ≤
      N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p := by
    rw [Normalization.primeFractions] at hz ⊢
    refine le_sInf fun B hB =>
      Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (hB.2 z (sInf_le hB hz)))
  exact hle (Algebra.subset_adjoin (Set.mem_singleton _))

private theorem monomial_inv_primeFacGen_prime_pow_mem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (i : Fin r.val) (j : ℕ) :
    (locPrimeEquiv N r p).symm
      (MvPolynomial.monomial (Finsupp.single i (p.val ^ (j + 1)))
        (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ⟨primeFacGen N p (p.val ^ (j + 1)), primeFacGen_mem_basePrimeDenoms N p _⟩)) ∈
      N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p := by
  have hmulti : ∀ k : ℕ, multiPrimeFacGen N r p (Finsupp.single i k) = primeFacGen N p k := by
    intro k
    rw [multiPrimeFacGen, Finset.prod_eq_single i]
    · rw [Finsupp.single_eq_same]
    · intro l _ hl
      rw [Finsupp.single_eq_of_ne hl, primeFacGen_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  induction j with
  | zero =>
    rw [zero_add, pow_one]
    have hX : MvPolynomial.X i ∈ RingHom.ker (augmentation r G) := by
      rw [RingHom.mem_ker, augmentation, MvPolynomial.eval₂Hom_X']
    have hmem' : N.fraction (lambdaAlgebra N r) p (MvPolynomial.X i) ∈
        N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p :=
      mem_primeFractions_fraction N r p hX
    convert hmem' using 1
    apply (locPrimeEquiv N r p).injective
    rw [AlgEquiv.apply_symm_apply]
    have hmul : algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C (N.d p)) *
        N.fraction (lambdaAlgebra N r) p (MvPolynomial.X i) =
        algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.X i ^ p.val) := by
      have h1 : algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C (N.d p)) *
          N.fraction (lambdaAlgebra N r) p (MvPolynomial.X i) =
          algebraMap (MvPolynomial (Fin r.val) A) _
            ((lambdaAlgebra N r).lambda.adams p.val (MvPolynomial.X i)) := by
        rw [Normalization.fraction, Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec' (M := N.primeDenoms (MvPolynomial (Fin r.val) A) p)
          (Localization (N.primeDenoms (MvPolynomial (Fin r.val) A) p))
          ((lambdaAlgebra N r).lambda.adams p.val (MvPolynomial.X i)) _
      rw [h1, toric_adams_eq N r p.property.ne_zero, MvPolynomial.eval₂Hom_X']
    have hmap := congrArg (locPrimeEquiv N r p) hmul
    rw [map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at hmap
    have hu : IsUnit (MvPolynomial.C (algebraMap A (Localization (basePrimeDenoms N p)) (N.d p)) :
        MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))) :=
      (IsLocalization.map_units _ ⟨N.d p, mem_basePrimeDenoms_d N p⟩).map _
    apply hu.mul_left_cancel
    have hC : algebraMap (MvPolynomial (Fin r.val) A)
          (MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))) (MvPolynomial.C (N.d p)) =
        MvPolynomial.C (algebraMap A (Localization (basePrimeDenoms N p)) (N.d p)) := by
      change MvPolynomial.map _ (MvPolynomial.C (N.d p)) = _
      rw [MvPolynomial.map_C]
    rw [hC] at hmap
    rw [hmap, MvPolynomial.C_mul_monomial]
    have h1 : algebraMap A (Localization (basePrimeDenoms N p)) (N.d p) *
        IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ⟨primeFacGen N p p.val, primeFacGen_mem_basePrimeDenoms N p p.val⟩ = 1 := by
      have : (⟨primeFacGen N p p.val, primeFacGen_mem_basePrimeDenoms N p p.val⟩ :
          basePrimeDenoms N p) = ⟨N.d p, mem_basePrimeDenoms_d N p⟩ :=
        Subtype.ext (primeFacGen_prime N p)
      rw [this, mul_mk'_eq, map_one]
    rw [h1, ← MvPolynomial.X_pow_eq_monomial]
    change MvPolynomial.X i ^ p.val = MvPolynomial.map _ (MvPolynomial.X i ^ p.val)
    rw [map_pow, MvPolynomial.map_X]
  | succ j ih =>
    let α := Finsupp.single i (p.val ^ (j + 1))
    let B := primeFacGen N p (p.val ^ (j + 1))
    let B' := primeFacGen N p (p.val ^ (j + 2))
    let z := (locPrimeEquiv N r p).symm
      (MvPolynomial.monomial α
        (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ⟨B, primeFacGen_mem_basePrimeDenoms N p _⟩))
    have hz_mem : z ∈ N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p := ih
    have hdz_mem : (N.localizedDelta (lambdaAlgebra N r) p).delta z ∈
        N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p :=
      mem_primeFractions_delta N r p hz_mem
    have hα_deg : α.degree = p.val ^ (j + 1) := by
      rw [Finsupp.degree_single]
    have hα_smul : p.val • α = Finsupp.single i (p.val ^ (j + 2)) := by
      rw [Finsupp.smul_single, smul_eq_mul, ← pow_succ' p.val (j + 1)]
    have hB_eq : multiPrimeFacGen N r p α = B := hmulti (p.val ^ (j + 1))
    have hB'_eq : multiPrimeFacGen N r p (p.val • α) = B' := by
      rw [hα_smul]; exact hmulti (p.val ^ (j + 2))
    have hrem_eq : (∏ l : Fin r.val, basePRem N p (α l)) = N.denom p (j + 1) := by
      rw [Finset.prod_eq_single i]
      · rw [Finsupp.single_eq_same]; exact basePRem_prime_pow N p j
      · intro l _ hl
        rw [Finsupp.single_eq_of_ne hl, basePRem, mul_zero, Finset.range_zero,
          Finset.prod_empty]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hz_eq : z = (locPrimeEquiv N r p).symm
        (MvPolynomial.monomial α
          (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
            ⟨multiPrimeFacGen N r p α, multiPrimeFacGen_mem N r p α⟩)) := by
      dsimp only [z]
      congr 2
      exact congrArg (IsLocalization.mk' _ 1) (Subtype.ext hB_eq.symm)
    obtain ⟨w, hw, hdw⟩ := delta_monomial_primeFrac N r p α 1
    rw [map_one, one_mul, one_pow, one_mul, hα_deg, hrem_eq] at hw
    rw [← hz_eq] at hdw
    -- Compute mk G.I w:
    have h2le : 2 ≤ p.val ^ (j + 1) :=
      le_trans p.property.two_le (Nat.le_self_pow (Nat.succ_ne_zero j) p.val)
    let e := p.val ^ (j + 1) - 2
    let u : A := (p.val ^ e : ℕ) * N.denom p (j + 1) - w
    have hmk_u : Ideal.Quotient.mk G.I u = 1 := by
      apply isLeftRegular_natCast_quot N p.property.ne_zero
      change (p.val : A ⧸ G.I) * Ideal.Quotient.mk G.I u = (p.val : A ⧸ G.I) * 1
      have hpw : Ideal.Quotient.mk G.I ((p.val : A) * w) =
          (p.val : A ⧸ G.I) ^ (p.val ^ (j + 1)) - (p.val : A ⧸ G.I) := by
        rw [hw, map_sub, map_pow, N.residue p, mk_denom]
      rw [map_sub, map_mul, map_natCast, mk_denom, mul_sub, ← map_natCast (Ideal.Quotient.mk G.I),
        ← map_mul, hpw, map_natCast]
      have hexp : p.val ^ (j + 1) = e + 2 := by omega
      rw [hexp, pow_add, pow_two]
      push_cast
      ring
    obtain ⟨vu, hvu⟩ := isUnit_of_mk_eq_one N hmk_u
    let comb := algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C ((vu⁻¹ : Aˣ) : A)) *
      (algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C ((p.val ^ e : ℕ) : A)) * z ^ p.val -
        (N.localizedDelta (lambdaAlgebra N r) p).delta z)
    have hcomb_mem : comb ∈
        N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p :=
      mul_mem (algebraMap_mem _ _) (sub_mem (mul_mem (algebraMap_mem _ _) (pow_mem hz_mem _)) hdz_mem)
    convert hcomb_mem using 1
    apply (locPrimeEquiv N r p).injective
    rw [AlgEquiv.apply_symm_apply]
    simp only [comb, map_mul, map_sub, map_pow, AlgEquiv.commutes, hdw]
    have hC_map : ∀ a : A, algebraMap (MvPolynomial (Fin r.val) A)
        (MvPolynomial (Fin r.val) (Localization (basePrimeDenoms N p))) (MvPolynomial.C a) =
        MvPolynomial.C (algebraMap A (Localization (basePrimeDenoms N p)) a) := fun a => by
      change MvPolynomial.map _ (MvPolynomial.C a) = _
      rw [MvPolynomial.map_C]
    rw [hC_map, hC_map]
    have hz_loc : locPrimeEquiv N r p z =
        MvPolynomial.monomial α
          (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
            ⟨B, primeFacGen_mem_basePrimeDenoms N p _⟩) :=
      (locPrimeEquiv N r p).apply_symm_apply _
    rw [hz_loc, MvPolynomial.monomial_pow, ← IsLocalization.mk'_pow, one_pow,
      MvPolynomial.C_mul_monomial]
    have hB'_fact : B' = B ^ p.val * N.denom p (j + 1) := by
      have h := primeFacGen_pow_p_mul_rem N p (p.val ^ (j + 1))
      rw [← pow_succ' p.val (j + 1), basePRem_prime_pow N p j] at h
      exact h
    have hterm1 : algebraMap A (Localization (basePrimeDenoms N p)) ((p.val ^ e : ℕ) : A) *
        IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ((⟨B, primeFacGen_mem_basePrimeDenoms N p _⟩ : basePrimeDenoms N p) ^ p.val) =
        IsLocalization.mk' (Localization (basePrimeDenoms N p))
          ((p.val ^ e : ℕ) * N.denom p (j + 1))
          ⟨B', primeFacGen_mem_basePrimeDenoms N p _⟩ := by
      have hpow_sub : (⟨B, primeFacGen_mem_basePrimeDenoms N p _⟩ : basePrimeDenoms N p) ^ p.val =
          ⟨B ^ p.val, Submonoid.pow_mem _ (primeFacGen_mem_basePrimeDenoms N p _) _⟩ :=
        Subtype.ext (SubmonoidClass.coe_pow _ _)
      rw [hpow_sub]
      apply (IsLocalization.map_units (Localization (basePrimeDenoms N p))
        ⟨B', primeFacGen_mem_basePrimeDenoms N p _⟩).mul_left_cancel
      change algebraMap A (Localization (basePrimeDenoms N p)) B' * _ =
        algebraMap A (Localization (basePrimeDenoms N p)) B' * _
      rw [mul_mk'_eq, hB'_fact, map_mul, map_mul]
      calc algebraMap A _ (B ^ p.val) * algebraMap A _ (N.denom p (j + 1)) *
            (algebraMap A _ ((p.val ^ e : ℕ) : A) *
              IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨B ^ p.val, Submonoid.pow_mem _ (primeFacGen_mem_basePrimeDenoms N p _) _⟩)
          = (algebraMap A _ (B ^ p.val) *
              IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨B ^ p.val, Submonoid.pow_mem _ (primeFacGen_mem_basePrimeDenoms N p _) _⟩) *
            (algebraMap A _ ((p.val ^ e : ℕ) : A) * algebraMap A _ (N.denom p (j + 1))) := by ring
        _ = algebraMap A _ ((p.val ^ e : ℕ) : A) * algebraMap A _ (N.denom p (j + 1)) := by
            rw [mul_mk'_eq, map_one, one_mul]
    have hterm2 : IsLocalization.mk' (Localization (basePrimeDenoms N p)) w
        ⟨multiPrimeFacGen N r p (p.val • α), multiPrimeFacGen_mem N r p (p.val • α)⟩ =
        IsLocalization.mk' (Localization (basePrimeDenoms N p)) w
          ⟨B', primeFacGen_mem_basePrimeDenoms N p _⟩ :=
      congrArg (IsLocalization.mk' _ w) (Subtype.ext hB'_eq)
    rw [hterm1, hterm2, hα_smul, ← map_sub, MvPolynomial.C_mul_monomial]
    congr 1
    apply (IsLocalization.map_units (Localization (basePrimeDenoms N p))
      ⟨B', primeFacGen_mem_basePrimeDenoms N p _⟩).mul_left_cancel
    change algebraMap A (Localization (basePrimeDenoms N p)) B' * _ =
      algebraMap A (Localization (basePrimeDenoms N p)) B' * _
    rw [mul_mk'_eq, map_one, mul_left_comm, mul_sub, mul_mk'_eq,
      mul_mk'_eq, ← map_sub, ← map_mul]
    change (1 : Localization (basePrimeDenoms N p)) =
      algebraMap A _ (((vu⁻¹ : Aˣ) : A) * u)
    rw [← hvu, Units.inv_mul, map_one]

private theorem monomial_inv_primeFacGen_mem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (p : Nat.Primes) (i : Fin r.val) (k : ℕ) :
    (locPrimeEquiv N r p).symm
      (MvPolynomial.monomial (Finsupp.single i k)
        (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ⟨primeFacGen N p k, primeFacGen_mem_basePrimeDenoms N p k⟩)) ∈
      N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hkp : k < p.val
    · have h1 : primeFacGen N p k = 1 := by
        rw [primeFacGen]
        apply Finset.prod_eq_one
        intro j _
        rw [Nat.div_eq_of_lt (hkp.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p.val)), pow_zero]
      have hXmem : algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.X i ^ k) ∈
          N.primeFractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) p :=
        algebraMap_mem _ _
      convert hXmem using 1
      apply (locPrimeEquiv N r p).injective
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      have hmk1 : IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
          ⟨primeFacGen N p k, primeFacGen_mem_basePrimeDenoms N p k⟩ = 1 := by
        apply (IsLocalization.map_units (Localization (basePrimeDenoms N p))
          ⟨primeFacGen N p k, primeFacGen_mem_basePrimeDenoms N p k⟩).mul_left_cancel
        change algebraMap A (Localization (basePrimeDenoms N p)) (primeFacGen N p k) * _ =
          algebraMap A (Localization (basePrimeDenoms N p)) (primeFacGen N p k) * 1
        rw [mul_mk'_eq, h1, map_one, mul_one]
      rw [hmk1, ← MvPolynomial.X_pow_eq_monomial]
      change MvPolynomial.X i ^ k = MvPolynomial.map _ (MvPolynomial.X i ^ k)
      rw [map_pow, MvPolynomial.map_X]
    · have hkpos : 0 < k := by have := p.property.pos; omega
      let m := Nat.log p.val k
      have hm1 : 1 ≤ m := by
        rw [Nat.le_log_iff_pow_le p.property.one_lt hkpos.ne', pow_one]
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hm1
      have hle : p.val ^ (j + 1) ≤ k := by
        rw [← hj]
        exact Nat.pow_log_le_self p.val hkpos.ne'
      have hlt : k < p.val ^ (j + 2) := by
        have : m + 1 = j + 2 := by omega
        rw [← this]
        exact Nat.lt_pow_succ_log_self p.property.one_lt k
      let k' := k - p.val ^ (j + 1)
      have hk'_lt : k' < k := Nat.sub_lt hkpos (pow_pos p.property.pos _)
      have hfac_eq : primeFacGen N p k = primeFacGen N p (p.val ^ (j + 1)) * primeFacGen N p k' := by
        rw [primeFacGen, primeFacGen_eq_prod_range N p hle,
          primeFacGen_eq_prod_range N p (Nat.sub_le k _), ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro t _
        rw [← pow_add]
        congr 1
        by_cases ht : t + 1 ≤ j + 1
        · have hdvd : p.val ^ (t + 1) ∣ p.val ^ (j + 1) := Nat.pow_dvd_pow p.val ht
          have hadd : k = p.val ^ (j + 1) + k' := (Nat.add_sub_of_le hle).symm
          conv_lhs => rw [hadd]
          exact Nat.add_div_of_dvd_right hdvd
        · have hlt1 : k < p.val ^ (t + 1) :=
            hlt.trans_le (Nat.pow_le_pow_right p.property.pos (by omega))
          have hlt2 : p.val ^ (j + 1) < p.val ^ (t + 1) :=
            Nat.pow_lt_pow_right p.property.one_lt (by omega)
          have hlt3 : k' < p.val ^ (t + 1) := hk'_lt.trans hlt1
          rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hlt3]
      have h1 := monomial_inv_primeFacGen_prime_pow_mem N r p i j
      have h2 := ih k' hk'_lt
      have hmul := mul_mem h1 h2
      convert hmul using 1
      apply (locPrimeEquiv N r p).injective
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        MvPolynomial.monomial_mul_monomial, ← Finsupp.single_add, Nat.add_sub_of_le hle]
      congr 1
      apply (IsLocalization.map_units (Localization (basePrimeDenoms N p))
        ⟨primeFacGen N p k, primeFacGen_mem_basePrimeDenoms N p k⟩).mul_left_cancel
      change algebraMap A (Localization (basePrimeDenoms N p)) (primeFacGen N p k) * _ =
        algebraMap A (Localization (basePrimeDenoms N p)) (primeFacGen N p k) * _
      rw [mul_mk'_eq, map_one, hfac_eq, map_mul]
      calc (1 : Localization (basePrimeDenoms N p))
          = 1 * 1 := (one_mul 1).symm
        _ = (algebraMap A _ (primeFacGen N p (p.val ^ (j + 1))) *
              IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨primeFacGen N p (p.val ^ (j + 1)), primeFacGen_mem_basePrimeDenoms N p _⟩) *
            (algebraMap A _ (primeFacGen N p k') *
              IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨primeFacGen N p k', primeFacGen_mem_basePrimeDenoms N p k'⟩) := by
            rw [mul_mk'_eq, mul_mk'_eq, map_one]
        _ = algebraMap A _ (primeFacGen N p (p.val ^ (j + 1))) * algebraMap A _ (primeFacGen N p k') *
            (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨primeFacGen N p (p.val ^ (j + 1)), primeFacGen_mem_basePrimeDenoms N p _⟩ *
              IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
                ⟨primeFacGen N p k', primeFacGen_mem_basePrimeDenoms N p k'⟩) := by ring

private theorem monomial_inv_factorialGenerator_mem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (i : Fin r.val) (k : ℕ) :
    (locAllEquiv N r).symm
      (MvPolynomial.monomial (Finsupp.single i k)
        (IsLocalization.mk' (Localization N.denoms) 1
          ⟨N.factorialGenerator k, factorialGenerator_mem_denoms N k⟩)) ∈
      N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) := by
  have hsingle : ∀ p : Nat.Primes,
      (locAllEquiv N r).symm
        (MvPolynomial.monomial (Finsupp.single i k)
          (IsLocalization.mk' (Localization N.denoms) 1
            ⟨primeFacGen N p k, basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩)) ∈
        N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) := by
    intro p
    have hp := monomial_inv_primeFacGen_mem N r p i k
    have hmem : N.includeLocalization p
        ((locPrimeEquiv N r p).symm
          (MvPolynomial.monomial (Finsupp.single i k)
            (IsLocalization.mk' (Localization (basePrimeDenoms N p)) 1
              ⟨primeFacGen N p k, primeFacGen_mem_basePrimeDenoms N p k⟩))) ∈
        N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) := by
      rw [Normalization.fractions]
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, ⟨_, hp, rfl⟩⟩)
    convert hmem using 1
    apply (locAllEquiv N r).injective
    rw [AlgEquiv.apply_symm_apply, locAllEquiv_includeLocalization, AlgEquiv.apply_symm_apply,
      MvPolynomial.map_monomial]
    congr 1
    exact (baseIncludeLoc_mk' N p 1
      ⟨primeFacGen N p k, primeFacGen_mem_basePrimeDenoms N p k⟩).symm
  have hcop : ∀ p q : Nat.Primes, p ≠ q → IsCoprime (primeFacGen N p k) (primeFacGen N q k) := by
    intro p q hne
    refine isCoprime_of_mk_natCast N (mk_primeFacGen N p k) (mk_primeFacGen N q k) ?_
    exact ((Nat.coprime_primes p.property q.property).mpr (fun h => hne (Subtype.ext h))).pow _ _
  have hprod_mem : ∀ T : Finset Nat.Primes,
      (locAllEquiv N r).symm
        (MvPolynomial.monomial (Finsupp.single i k)
          (IsLocalization.mk' (Localization N.denoms) 1
            ⟨∏ p ∈ T, primeFacGen N p k,
              Submonoid.prod_mem _ fun p _ =>
                basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩)) ∈
        N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hX : algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.X i ^ k) ∈
          N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
        algebraMap_mem _ _
      convert hX using 1
      apply (locAllEquiv N r).injective
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      have hmk1 : IsLocalization.mk' (Localization N.denoms) 1
          ⟨∏ p ∈ (∅ : Finset Nat.Primes), primeFacGen N p k,
            Submonoid.prod_mem _ fun p _ =>
              basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩ = 1 := by
        apply (IsLocalization.map_units (Localization N.denoms)
          ⟨∏ p ∈ (∅ : Finset Nat.Primes), primeFacGen N p k,
            Submonoid.prod_mem _ fun p _ =>
              basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩).mul_left_cancel
        change algebraMap A (Localization N.denoms) (∏ p ∈ (∅ : Finset Nat.Primes), primeFacGen N p k) * _ =
          algebraMap A (Localization N.denoms) (∏ p ∈ (∅ : Finset Nat.Primes), primeFacGen N p k) * 1
        rw [mul_mk'_eq, Finset.prod_empty, map_one, mul_one]
      rw [hmk1, ← MvPolynomial.X_pow_eq_monomial]
      change MvPolynomial.X i ^ k = MvPolynomial.map _ (MvPolynomial.X i ^ k)
      rw [map_pow, MvPolynomial.map_X]
    | insert p T hp ih =>
      have hcp : IsCoprime (primeFacGen N p k) (∏ q ∈ T, primeFacGen N q k) :=
        IsCoprime.prod_right fun q hq => hcop p q (fun h => hp (h ▸ hq))
      obtain ⟨x, y, hxy⟩ := hcp
      have hcomb : algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C y) *
            (locAllEquiv N r).symm (MvPolynomial.monomial (Finsupp.single i k)
              (IsLocalization.mk' (Localization N.denoms) 1
                ⟨primeFacGen N p k, basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩)) +
          algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C x) *
            (locAllEquiv N r).symm (MvPolynomial.monomial (Finsupp.single i k)
              (IsLocalization.mk' (Localization N.denoms) 1
                ⟨∏ q ∈ T, primeFacGen N q k,
                  Submonoid.prod_mem _ fun q _ =>
                    basePrimeDenoms_le_denoms N q (primeFacGen_mem_basePrimeDenoms N q k)⟩)) ∈
          N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
        add_mem (mul_mem (algebraMap_mem _ _) (hsingle p)) (mul_mem (algebraMap_mem _ _) ih)
      convert hcomb using 1
      apply (locAllEquiv N r).injective
      rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply, AlgEquiv.commutes, AlgEquiv.commutes]
      have hC_map : ∀ a : A, algebraMap (MvPolynomial (Fin r.val) A)
          (MvPolynomial (Fin r.val) (Localization N.denoms)) (MvPolynomial.C a) =
          MvPolynomial.C (algebraMap A (Localization N.denoms) a) := fun a => by
        change MvPolynomial.map _ (MvPolynomial.C a) = _
        rw [MvPolynomial.map_C]
      rw [hC_map, hC_map, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, ← map_add]
      congr 1
      apply (IsLocalization.map_units (Localization N.denoms)
        ⟨∏ q ∈ insert p T, primeFacGen N q k,
          Submonoid.prod_mem _ fun q _ =>
            basePrimeDenoms_le_denoms N q (primeFacGen_mem_basePrimeDenoms N q k)⟩).mul_left_cancel
      change algebraMap A (Localization N.denoms) (∏ q ∈ insert p T, primeFacGen N q k) * _ =
        algebraMap A (Localization N.denoms) (∏ q ∈ insert p T, primeFacGen N q k) * _
      rw [mul_mk'_eq, map_one, Finset.prod_insert hp, map_mul, mul_add]
      have ht1 : algebraMap A (Localization N.denoms) (primeFacGen N p k) *
          algebraMap A (Localization N.denoms) (∏ q ∈ T, primeFacGen N q k) *
          (algebraMap A _ y * IsLocalization.mk' (Localization N.denoms) 1
            ⟨primeFacGen N p k, basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩) =
          algebraMap A _ (y * ∏ q ∈ T, primeFacGen N q k) := by
        rw [map_mul]
        calc algebraMap A _ (primeFacGen N p k) * algebraMap A _ (∏ q ∈ T, primeFacGen N q k) *
              (algebraMap A _ y * IsLocalization.mk' (Localization N.denoms) 1
                ⟨primeFacGen N p k, basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩)
            = (algebraMap A _ (primeFacGen N p k) * IsLocalization.mk' (Localization N.denoms) 1
                ⟨primeFacGen N p k, basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩) *
              (algebraMap A _ y * algebraMap A _ (∏ q ∈ T, primeFacGen N q k)) := by ring
          _ = algebraMap A _ y * algebraMap A _ (∏ q ∈ T, primeFacGen N q k) := by
              rw [mul_mk'_eq, map_one, one_mul]
      have ht2 : algebraMap A (Localization N.denoms) (primeFacGen N p k) *
          algebraMap A (Localization N.denoms) (∏ q ∈ T, primeFacGen N q k) *
          (algebraMap A _ x * IsLocalization.mk' (Localization N.denoms) 1
            ⟨∏ q ∈ T, primeFacGen N q k, Submonoid.prod_mem _ fun q _ =>
              basePrimeDenoms_le_denoms N q (primeFacGen_mem_basePrimeDenoms N q k)⟩) =
          algebraMap A _ (x * primeFacGen N p k) := by
        rw [map_mul]
        calc algebraMap A _ (primeFacGen N p k) * algebraMap A _ (∏ q ∈ T, primeFacGen N q k) *
              (algebraMap A _ x * IsLocalization.mk' (Localization N.denoms) 1
                ⟨∏ q ∈ T, primeFacGen N q k, Submonoid.prod_mem _ fun q _ =>
                  basePrimeDenoms_le_denoms N q (primeFacGen_mem_basePrimeDenoms N q k)⟩)
            = (algebraMap A _ (∏ q ∈ T, primeFacGen N q k) *
                IsLocalization.mk' (Localization N.denoms) 1
                  ⟨∏ q ∈ T, primeFacGen N q k, Submonoid.prod_mem _ fun q _ =>
                    basePrimeDenoms_le_denoms N q (primeFacGen_mem_basePrimeDenoms N q k)⟩) *
              (algebraMap A _ x * algebraMap A _ (primeFacGen N p k)) := by ring
          _ = algebraMap A _ x * algebraMap A _ (primeFacGen N p k) := by
              rw [mul_mk'_eq, map_one, one_mul]
      rw [ht1, ht2, ← map_add, add_comm, hxy, map_one]
  have hsub : (⟨N.factorialGenerator k, factorialGenerator_mem_denoms N k⟩ : N.denoms) =
      ⟨∏ p ∈ primesRange k, primeFacGen N p k,
        Submonoid.prod_mem _ fun p _ =>
          basePrimeDenoms_le_denoms N p (primeFacGen_mem_basePrimeDenoms N p k)⟩ :=
    Subtype.ext (factorialGenerator_eq_prod_primeFacGen N k)
  rw [hsub]
  exact hprod_mem (primesRange k)

private theorem monomial_inv_multiFacGen_mem {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) :
    (locAllEquiv N r).symm
      (MvPolynomial.monomial α
        (IsLocalization.mk' (Localization N.denoms) 1
          ⟨multiFacGen N r α, multiFacGen_mem N r α⟩)) ∈
      N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) := by
  have hprod : ∏ i : Fin r.val,
      (locAllEquiv N r).symm
        (MvPolynomial.monomial (Finsupp.single i (α i))
          (IsLocalization.mk' (Localization N.denoms) 1
            ⟨N.factorialGenerator (α i), factorialGenerator_mem_denoms N (α i)⟩)) ∈
      N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
    prod_mem fun i _ => monomial_inv_factorialGenerator_mem N r i (α i)
  convert hprod using 1
  apply (locAllEquiv N r).injective
  rw [AlgEquiv.apply_symm_apply, map_prod]
  simp only [AlgEquiv.apply_symm_apply]
  have hmon : ∀ (s : Finset (Fin r.val)) (g : Fin r.val → Localization N.denoms),
      ∏ i ∈ s, MvPolynomial.monomial (Finsupp.single i (α i)) (g i) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (α i)) (∏ i ∈ s, g i) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
        MvPolynomial.monomial_mul_monomial]
  rw [hmon, Finsupp.univ_sum_single α]
  congr 1
  apply (IsLocalization.map_units (Localization N.denoms)
    ⟨multiFacGen N r α, multiFacGen_mem N r α⟩).mul_left_cancel
  change algebraMap A (Localization N.denoms) (multiFacGen N r α) * _ =
    algebraMap A (Localization N.denoms) (multiFacGen N r α) * _
  rw [mul_mk'_eq, map_one, multiFacGen, map_prod, ← Finset.prod_mul_distrib]
  symm
  apply Finset.prod_eq_one
  intro i _
  rw [mul_mk'_eq, map_one]

private theorem mem_fractions_iff_mem_fracSubalg {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (z : Localization (N.allDenoms (MvPolynomial (Fin r.val) A))) :
    z ∈ N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) ↔
      locAllEquiv N r z ∈ fracSubalg N r := by
  refine ⟨fractions_le_fracSubalg N r, fun hz => ?_⟩
  let f := locAllEquiv N r z
  have hzf : z = (locAllEquiv N r).symm f := ((locAllEquiv N r).symm_apply_apply z).symm
  rw [hzf]
  have hf_sum : f = ∑ α ∈ f.support, MvPolynomial.monomial α (f.coeff α) :=
    MvPolynomial.as_sum f
  rw [hf_sum, map_sum]
  refine sum_mem fun α _ => ?_
  obtain ⟨a, ha⟩ := hz α
  have hterm : MvPolynomial.monomial α (f.coeff α) =
      MvPolynomial.C (algebraMap A (Localization N.denoms) a) *
      MvPolynomial.monomial α
        (IsLocalization.mk' (Localization N.denoms) 1
          ⟨multiFacGen N r α, multiFacGen_mem N r α⟩) := by
    rw [MvPolynomial.C_mul_monomial]
    congr 1
    apply (IsLocalization.map_units (Localization N.denoms)
      ⟨multiFacGen N r α, multiFacGen_mem N r α⟩).mul_left_cancel
    change algebraMap A (Localization N.denoms) (multiFacGen N r α) * _ =
      algebraMap A (Localization N.denoms) (multiFacGen N r α) * _
    rw [ha, mul_left_comm, mul_mk'_eq, map_one, mul_one]
  rw [hterm, map_mul]
  refine mul_mem ?_ (monomial_inv_multiFacGen_mem N r α)
  have hC : (locAllEquiv N r).symm (MvPolynomial.C (algebraMap A (Localization N.denoms) a)) =
      algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C a) := by
    apply (locAllEquiv N r).injective
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
    change MvPolynomial.C _ = MvPolynomial.map _ (MvPolynomial.C a)
    rw [MvPolynomial.map_C]
  rw [hC]
  exact algebraMap_mem _ _

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The ordinary PD envelope of the coordinate
ideal on the special fibre, relative to the zero PD ideal of A/I. -/
@[expose] def pdEnvelope (G : GlobalPrism A) :=
  ordinaryEnvelope (botDPRing (A ⧸ G.I)) (MvPolynomial.C (σ := Fin r.val))
    (Ideal.span (Set.range MvPolynomial.X)) (by exact (Ideal.map_bot (f := _)).le.trans bot_le)

local notation "D" => DividedPowerRing.carrier (DividedPowerEnvelope.object (pdEnvelope r G))
local notation "Jfac" => Masullo.System.level (pdSystem (DividedPowerRing.dividedPowers
  (DividedPowerEnvelope.object (pdEnvelope r G))))
local notation "ρP" => RingHom.comp (IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (pdEnvelope r G)))
  (MvPolynomial.map (Ideal.Quotient.mk G.I) : P →+* P₀)

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem isDPMorphism_of_bot_local {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {K₀ : Ideal S} {δ : DividedPowers I} {ε : DividedPowers K₀}
    (g : R →+* S) (hI : I = ⊥) : δ.IsDPMorphism ε g := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (hI.trans Ideal.span_empty.symm) ?_ ?_
  · intro x hx
    exact (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem isDPMorphism_eq_rec {S : Type*} [CommRing S] {I₁ I₂ : Ideal S}
    (h : I₁ = I₂) (δ : DividedPowers I₁) :
    δ.IsDPMorphism (h ▸ δ) (RingHom.id S) := by
  subst h
  exact ⟨by rw [Ideal.map_id], fun {_} _ _ => rfl⟩

private def pdEnvelopeTarget {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A) :
    Masullo.CompatibleTarget (Crystalline.botDPRing (A ⧸ G.I))
      (MvPolynomial.C : (Crystalline.botDPRing (A ⧸ G.I)) →+*
        MvPolynomial (Fin r.val) (Crystalline.botDPRing (A ⧸ G.I)))
      (Ideal.span (Set.range MvPolynomial.X)) where
  object := (pdEnvelope r G).object
  map := (pdEnvelope r G).algebraMap.toRingHom
  carries := (pdEnvelope r G).algebraMap.ideal_comp
  compat := by
    have hI : (pdEnvelope r G).object.ideal =
        (pdEnvelope r G).object.ideal +
          (Crystalline.botDPRing (A ⧸ G.I)).ideal.map
            ((pdEnvelope r G).algebraMap.toRingHom.comp MvPolynomial.C) := by
      ext x
      change x ∈ (pdEnvelope r G).object.ideal ↔
        x ∈ (pdEnvelope r G).object.ideal +
          Ideal.map ((pdEnvelope r G).algebraMap.toRingHom.comp MvPolynomial.C) ⊥
      rw [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
    exact ⟨hI ▸ (pdEnvelope r G).object.dividedPowers,
      isDPMorphism_of_bot_local _ rfl,
      isDPMorphism_eq_rec hI (pdEnvelope r G).object.dividedPowers⟩

private def pdEnvelopeFromPDPoly {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A) :
    PDPoly (A ⧸ G.I) r.val →+* (pdEnvelope r G).object :=
  (PDPoly.isCompatibleEnvelope r.val (Crystalline.botDPRing (A ⧸ G.I))
    (pdEnvelopeTarget r G)).exists.choose

private theorem pdEnvelopeFromPDPoly_spec {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A) :
    (pdEnvelopeFromPDPoly r G).comp
        (PDPoly.compatibleTarget r.val (Crystalline.botDPRing (A ⧸ G.I))).map =
        (pdEnvelope r G).algebraMap.toRingHom ∧
      (PDPoly.gamma (A ⧸ G.I) r.val).IsDPMorphism (pdEnvelope r G).object.dividedPowers
        (pdEnvelopeFromPDPoly r G) :=
  (PDPoly.isCompatibleEnvelope r.val (Crystalline.botDPRing (A ⧸ G.I))
    (pdEnvelopeTarget r G)).exists.choose_spec

private def pdEnvelopeToPDPoly {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A) :
    (pdEnvelope r G).object →+* PDPoly (A ⧸ G.I) r.val := by
  let R₀ : DividedPowerRing.{u} := Crystalline.botDPRing (A ⧸ G.I)
  let C : DividedPowerRing.{u} := (PDPoly.compatibleTarget r.val R₀).object
  let b : MvPolynomial (Fin r.val) R₀ →+* C := (PDPoly.compatibleTarget r.val R₀).map
  let hb : (Ideal.span (Set.range MvPolynomial.X)).map b ≤ C.ideal :=
    PDPoly.map_variableIdeal_le r.val R₀
  let ha : R₀.dividedPowers.IsDPMorphism C.dividedPowers (b.comp MvPolynomial.C) :=
    isDPMorphism_of_bot_local _ rfl
  let a := DividedPowers.DPMorphism.mk' ha
  let hbot : R₀.ideal.map (MvPolynomial.C : R₀ →+* MvPolynomial (Fin r.val) R₀) ≤
      Ideal.span (Set.range MvPolynomial.X) :=
    (Ideal.map_bot (f := _)).le.trans bot_le
  let t : Crystalline.IdealPair.HomOver
      (Crystalline.IdealPair.Hom.ofRingHom
        (MvPolynomial.C : R₀ →+* MvPolynomial (Fin r.val) R₀) hbot)
      (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom b hb, Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  exact (((pdEnvelope r G).homEquiv C a).symm t).val.toRingHom

private theorem pdEnvelopeToPDPoly_spec {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A) :
    (pdEnvelopeToPDPoly r G).comp (pdEnvelope r G).algebraMap.toRingHom =
        (PDPoly.compatibleTarget r.val (Crystalline.botDPRing (A ⧸ G.I))).map ∧
      (pdEnvelope r G).object.dividedPowers.IsDPMorphism (PDPoly.gamma (A ⧸ G.I) r.val)
        (pdEnvelopeToPDPoly r G) := by
  let R₀ : DividedPowerRing.{u} := Crystalline.botDPRing (A ⧸ G.I)
  let C : DividedPowerRing.{u} := (PDPoly.compatibleTarget r.val R₀).object
  let b : MvPolynomial (Fin r.val) R₀ →+* C := (PDPoly.compatibleTarget r.val R₀).map
  let hb : (Ideal.span (Set.range MvPolynomial.X)).map b ≤ C.ideal :=
    PDPoly.map_variableIdeal_le r.val R₀
  let ha : R₀.dividedPowers.IsDPMorphism C.dividedPowers (b.comp MvPolynomial.C) :=
    isDPMorphism_of_bot_local _ rfl
  let a := DividedPowers.DPMorphism.mk' ha
  let hbot : R₀.ideal.map (MvPolynomial.C : R₀ →+* MvPolynomial (Fin r.val) R₀) ≤
      Ideal.span (Set.range MvPolynomial.X) :=
    (Ideal.map_bot (f := _)).le.trans bot_le
  let t : Crystalline.IdealPair.HomOver
      (Crystalline.IdealPair.Hom.ofRingHom
        (MvPolynomial.C : R₀ →+* MvPolynomial (Fin r.val) R₀) hbot)
      (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom b hb, Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  refine ⟨?_, (((pdEnvelope r G).homEquiv C a).symm t).val.isDPMorphism⟩
  have h := congrArg Subtype.val (((pdEnvelope r G).homEquiv C a).apply_symm_apply t)
  rw [(pdEnvelope r G).homEquiv_apply] at h
  exact congrArg Crystalline.IdealPair.Hom.toRingHom h

private def pdEnvelopeEquiv {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A) :
    PDPoly (A ⧸ G.I) r.val ≃+* (pdEnvelope r G).object := by
  let f := pdEnvelopeFromPDPoly r G
  let g := pdEnvelopeToPDPoly r G
  have hf := pdEnvelopeFromPDPoly_spec r G
  have hg := pdEnvelopeToPDPoly_spec r G
  have hgf_dp : (PDPoly.gamma (A ⧸ G.I) r.val).IsDPMorphism (PDPoly.gamma (A ⧸ G.I) r.val)
      (g.comp f) :=
    ⟨by rw [← Ideal.map_map]; exact (Ideal.map_mono hf.2.ideal_comp).trans hg.2.ideal_comp,
     fun {n} x hx => by
       rw [RingHom.comp_apply,
         hg.2.dpow_comp (n := n) (f x) (hf.2.ideal_comp (Ideal.mem_map_of_mem _ hx)),
         hf.2.dpow_comp (n := n) x hx]
       rfl⟩
  have hfg_dp : (pdEnvelope r G).object.dividedPowers.IsDPMorphism
      (pdEnvelope r G).object.dividedPowers (f.comp g) :=
    ⟨by rw [← Ideal.map_map]; exact (Ideal.map_mono hg.2.ideal_comp).trans hf.2.ideal_comp,
     fun {n} x hx => by
       rw [RingHom.comp_apply,
         hf.2.dpow_comp (n := n) (g x) (hg.2.ideal_comp (Ideal.mem_map_of_mem _ hx)),
         hg.2.dpow_comp (n := n) x hx]
       rfl⟩
  have hgf : g.comp f = RingHom.id _ := by
    refine (PDPoly.isCompatibleEnvelope r.val (Crystalline.botDPRing (A ⧸ G.I))
      (PDPoly.compatibleTarget r.val (Crystalline.botDPRing (A ⧸ G.I)))).unique ?_ ?_
    · refine ⟨?_, hgf_dp⟩
      apply RingHom.ext
      intro x
      exact (congrArg g (RingHom.congr_fun hf.1 x)).trans (RingHom.congr_fun hg.1 x)
    · exact ⟨RingHom.id_comp _,
        ⟨Ideal.map_le_iff_le_comap.mpr fun _ hx => Ideal.mem_comap.mpr hx, fun {_} _ _ => rfl⟩⟩
  have hfg : f.comp g = RingHom.id _ := by
    have hcomp : (f.comp g).comp (pdEnvelope r G).algebraMap.toRingHom =
        (RingHom.id _).comp (pdEnvelope r G).algebraMap.toRingHom := by
      rw [RingHom.comp_assoc, hg.1, hf.1, RingHom.id_comp]
    have hstr : (f.comp g).comp (pdEnvelope r G).structureMap.toRingHom =
        (RingHom.id _).comp (pdEnvelope r G).structureMap.toRingHom := by
      rw [← (pdEnvelope r G).algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hcomp]
    refine congrArg DividedPowers.DPMorphism.toRingHom
      (Crystalline.envelopeHom_ext (pdEnvelope r G) (pdEnvelope r G).object
        (.mk' hfg_dp)
        (.mk' ⟨Ideal.map_le_iff_le_comap.mpr fun _ hx => Ideal.mem_comap.mpr hx,
          fun {_} _ _ => rfl⟩) ?_ hcomp)
    apply DividedPowers.DPMorphism.ext
    funext x
    exact DFunLike.congr_fun hstr x
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => RingHom.congr_fun hgf x
      right_inv := fun x => RingHom.congr_fun hfg x
      map_mul' := f.map_mul
      map_add' := f.map_add }

private theorem pdEnvelopeEquiv_aeval {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A)
    (f : MvPolynomial (Fin r.val) (A ⧸ G.I)) :
    pdEnvelopeEquiv r G (MvPolynomial.aeval (PDPoly.X (A ⧸ G.I) r.val) f) =
      (pdEnvelope r G).algebraMap.toRingHom f :=
  RingHom.congr_fun (pdEnvelopeFromPDPoly_spec r G).1 f

private theorem pdEnvelopeEquiv_map_pdSystem {A : Type u} [CommRing A] (r : ℕ+) (G : GlobalPrism A)
    (n : ℕ) :
    ((pdSystem (PDPoly.gamma (A ⧸ G.I) r.val)).level n).map (pdEnvelopeEquiv r G).toRingHom =
      (pdSystem (pdEnvelope r G).object.dividedPowers).level n := by
  have hf := (pdEnvelopeFromPDPoly_spec r G).2
  have hg := (pdEnvelopeToPDPoly_spec r G).2
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact Masullo.pd_le hf n
  · intro y hy
    have hy' : (pdEnvelopeEquiv r G).symm y ∈ (pdSystem (PDPoly.gamma (A ⧸ G.I) r.val)).level n :=
      Masullo.pd_le hg n hy
    have hmem := Ideal.mem_map_of_mem (pdEnvelopeEquiv r G).toRingHom hy'
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] using hmem

private theorem mem_pdPoly_pdFiltration_iff {R : Type*} [CommRing R] (d n : ℕ) (y : PDPoly R d) :
    y ∈ (PDPoly.gamma R d).pdFiltration n ↔
      ∀ α : Fin d →₀ ℕ, α.degree < n → (PDPoly.basis R d).repr y α = 0 := by
  constructor
  · intro hy
    have hy' : y ∈ Submodule.span R ((PDPoly.basis R d) '' {α : Fin d →₀ ℕ | n ≤ α.degree}) := by
      rw [← PDPoly.pdFiltration_eq_span R d n]
      exact hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨β, hβ, rfl⟩ α hα
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      have hne : β ≠ α := fun h => by subst h; exact not_le_of_gt hα hβ
      simp only [hne, ↓reduceIte]
    · intro α _; simp only [map_zero, Finsupp.zero_apply]
    · intro u v _ _ hu hv α hα
      rw [map_add, Finsupp.add_apply, hu α hα, hv α hα, add_zero]
    · intro c u _ hu α hα
      rw [map_smul, Finsupp.smul_apply, hu α hα, smul_zero]
  · intro hy
    change y ∈ ((PDPoly.gamma R d).pdFiltration n).restrictScalars R
    rw [PDPoly.pdFiltration_eq_span R d n, ← (PDPoly.basis R d).linearCombination_repr y,
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    have hne : (PDPoly.basis R d).repr y α ≠ 0 := Finsupp.mem_support_iff.mp hα
    have hge : n ≤ α.degree := by
      by_contra hlt
      exact hne (hy α (not_le.mp hlt))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hge, rfl⟩)

private theorem mem_pdPoly_pdSystem_iff {R : Type*} [CommRing R] (d n : ℕ) (y : PDPoly R d) :
    y ∈ (pdSystem (PDPoly.gamma R d)).level n ↔
      (∀ α : Fin d →₀ ℕ, α.degree < n → (PDPoly.basis R d).repr y α = 0) ∧
      ∀ α : Fin d →₀ ℕ, (n.factorial : R) ∣ (PDPoly.basis R d).repr y α := by
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    have hsmul : ((n.factorial : PDPoly R d) • z) = (n.factorial : R) • z := by
      rw [smul_eq_mul, Algebra.smul_def, map_natCast]
    rw [hsmul]
    refine ⟨fun α hα => ?_, fun α => ?_⟩
    · rw [map_smul, Finsupp.smul_apply, (mem_pdPoly_pdFiltration_iff d n z).mp hz α hα,
        smul_zero]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
  · rintro ⟨hdeg, hdvd⟩
    classical
    choose c hc using hdvd
    let z : PDPoly R d :=
      ∑ α ∈ ((PDPoly.basis R d).repr y).support, c α • PDPoly.basis R d α
    have hz : z ∈ (PDPoly.gamma R d).pdFiltration n := by
      change z ∈ ((PDPoly.gamma R d).pdFiltration n).restrictScalars R
      rw [PDPoly.pdFiltration_eq_span R d n]
      refine Submodule.sum_mem _ fun α hα => ?_
      have hne : (PDPoly.basis R d).repr y α ≠ 0 := Finsupp.mem_support_iff.mp hα
      have hge : n ≤ α.degree := by
        by_contra hlt
        exact hne (hdeg α (not_le.mp hlt))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hge, rfl⟩)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, hz, ?_⟩
    have hsmul : ((n.factorial : PDPoly R d) • z) = (n.factorial : R) • z := by
      rw [smul_eq_mul, Algebra.smul_def, map_natCast]
    rw [hsmul, Finset.smul_sum]
    conv_rhs => rw [← (PDPoly.basis R d).linearCombination_repr y,
      Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [smul_smul, ← hc α]

private theorem algebraMap_denoms_injective {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) :
    Function.Injective (algebraMap A (Localization N.denoms)) :=
  IsLocalization.injective (Localization N.denoms) (denoms_le_nonZeroDivisors N)

private def cF {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    A →+* N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
  (algebraMap (MvPolynomial (Fin r.val) A)
    (N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp MvPolynomial.C

private theorem toEnvelope_cF {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (a : A) :
    N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) (cF N r a) =
      algebraMap (MvPolynomial (Fin r.val) A)
        (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) (MvPolynomial.C a) :=
  AlgHom.commutes _ (MvPolynomial.C a)

private theorem fractionIdeal_eq_map_cF {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) = G.I.map (cF N r) := by
  rw [Normalization.fractionIdeal, Ideal.map_map]
  rfl

private def fracGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) :
    N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
  ⟨(locAllEquiv N r).symm
    (MvPolynomial.monomial α
      (IsLocalization.mk' (Localization N.denoms) 1 ⟨multiFacGen N r α, multiFacGen_mem N r α⟩)),
    monomial_inv_multiFacGen_mem N r α⟩

private def fracCoord {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) : A :=
  (fractions_le_fracSubalg N r y.2 α).choose

private theorem fracCoord_spec {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    algebraMap A (Localization N.denoms) (multiFacGen N r α) * (locAllEquiv N r y.val).coeff α =
      algebraMap A (Localization N.denoms) (fracCoord N r y α) :=
  (fractions_le_fracSubalg N r y.2 α).choose_spec

private theorem fracCoord_eq_of_mul {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) (a : A)
    (h : algebraMap A (Localization N.denoms) (multiFacGen N r α) *
      (locAllEquiv N r y.val).coeff α = algebraMap A (Localization N.denoms) a) :
    fracCoord N r y α = a :=
  algebraMap_denoms_injective N ((fracCoord_spec N r y α).symm.trans h)

private theorem fracCoord_zero {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) :
    fracCoord N r 0 α = 0 := by
  apply fracCoord_eq_of_mul
  rw [ZeroMemClass.coe_zero, map_zero, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    mul_zero]

private theorem fracCoord_add {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y z : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    fracCoord N r (y + z) α = fracCoord N r y α + fracCoord N r z α := by
  apply fracCoord_eq_of_mul
  rw [Subalgebra.coe_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add,
    fracCoord_spec, fracCoord_spec, map_add]

private theorem fracCoord_sub {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y z : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    fracCoord N r (y - z) α = fracCoord N r y α - fracCoord N r z α := by
  apply fracCoord_eq_of_mul
  rw [Subalgebra.coe_sub, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub,
    fracCoord_spec, fracCoord_spec, map_sub]

private theorem fracCoord_sum {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) {ι : Type*} (s : Finset ι)
    (g : ι → N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    fracCoord N r (∑ i ∈ s, g i) α = ∑ i ∈ s, fracCoord N r (g i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, fracCoord_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fracCoord_add, ih]

private theorem locAllEquiv_cF {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (a : A) :
    locAllEquiv N r (cF N r a).val =
      MvPolynomial.C (algebraMap A (Localization N.denoms) a) := by
  change locAllEquiv N r (algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.C a)) = _
  rw [AlgEquiv.commutes]
  change MvPolynomial.map _ (MvPolynomial.C a) = _
  rw [MvPolynomial.map_C]

private theorem cF_multiFacGen_mul_fracGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) :
    cF N r (multiFacGen N r α) * fracGen N r α =
      algebraMap (MvPolynomial (Fin r.val) A)
        (N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
        (MvPolynomial.monomial α 1) := by
  apply Subtype.ext
  apply (locAllEquiv N r).injective
  rw [Subalgebra.coe_mul, map_mul, locAllEquiv_cF]
  dsimp only [fracGen]
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.C_mul_monomial, mul_mk'_eq,
    map_one (algebraMap A (Localization N.denoms))]
  change MvPolynomial.monomial α 1 =
    locAllEquiv N r (algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.monomial α 1))
  rw [AlgEquiv.commutes]
  change MvPolynomial.monomial α 1 = MvPolynomial.map _ (MvPolynomial.monomial α 1)
  rw [MvPolynomial.map_monomial, map_one (algebraMap A (Localization N.denoms))]

private theorem fracCoord_cF_mul {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (a : A)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    fracCoord N r (cF N r a * y) α = a * fracCoord N r y α := by
  apply fracCoord_eq_of_mul
  rw [Subalgebra.coe_mul, map_mul, locAllEquiv_cF, MvPolynomial.coeff_C_mul, mul_left_comm,
    fracCoord_spec, map_mul]

private theorem fracCoord_fracGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α β : Fin r.val →₀ ℕ) :
    fracCoord N r (fracGen N r α) β = if α = β then 1 else 0 := by
  apply fracCoord_eq_of_mul
  dsimp only [fracGen]
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.coeff_monomial]
  by_cases h : α = β
  · subst h
    simp only [↓reduceIte, mul_mk'_eq, map_one]
  · simp only [h, ↓reduceIte, mul_zero, map_zero]

private theorem fracCoord_eq_zero_iff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    fracCoord N r y α = 0 ↔ (locAllEquiv N r y.val).coeff α = 0 := by
  constructor
  · intro h
    have hmul := fracCoord_spec N r y α
    rw [h, map_zero] at hmul
    exact (IsLocalization.map_units (Localization N.denoms)
      ⟨multiFacGen N r α, multiFacGen_mem N r α⟩).mul_right_eq_zero.mp hmul
  · intro h
    apply fracCoord_eq_of_mul
    rw [h, mul_zero, map_zero]

private theorem fracCoord_inj {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    {y z : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))}
    (h : ∀ α, fracCoord N r y α = fracCoord N r z α) : y = z := by
  apply Subtype.ext
  apply (locAllEquiv N r).injective
  ext α
  have h1 := fracCoord_spec N r y α
  have h2 := fracCoord_spec N r z α
  rw [h α] at h1
  exact (IsLocalization.map_units (Localization N.denoms)
    ⟨multiFacGen N r α, multiFacGen_mem N r α⟩).mul_left_cancel (h1.trans h2.symm)

private theorem eq_sum_fracGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    y = ∑ α ∈ (locAllEquiv N r y.val).support, cF N r (fracCoord N r y α) * fracGen N r α := by
  apply fracCoord_inj N r
  intro β
  rw [fracCoord_sum]
  by_cases hβ : β ∈ (locAllEquiv N r y.val).support
  · rw [Finset.sum_eq_single β]
    · rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [↓reduceIte, mul_one]
    · intro α _ hαβ
      rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [hαβ, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd hβ hnot
  · have hzero : fracCoord N r y β = 0 :=
      (fracCoord_eq_zero_iff N r y β).mpr (MvPolynomial.notMem_support_iff.mp hβ)
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro α hα
    have hne : α ≠ β := fun heq => hβ (heq ▸ hα)
    rw [fracCoord_cF_mul, fracCoord_fracGen]
    simp only [hne, ↓reduceIte, mul_zero]

private theorem fracGen_zero {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) : fracGen N r 0 = 1 := by
  apply Subtype.ext
  apply (locAllEquiv N r).injective
  dsimp only [fracGen]
  rw [AlgEquiv.apply_symm_apply, OneMemClass.coe_one, map_one]
  have h0 : multiFacGen N r 0 = 1 := by
    rw [multiFacGen]
    apply Finset.prod_eq_one
    intro i _
    simp only [Finsupp.coe_zero, Pi.zero_apply, Normalization.factorialGenerator]
    have hempty : factorialIndices 0 = ∅ := by
      ext x
      simp only [mem_factorialIndices, Nat.not_lt_zero, Finset.notMem_empty, false_and, and_false]
    rw [hempty, Finset.prod_empty]
  have hmk : IsLocalization.mk' (Localization N.denoms) 1
      ⟨multiFacGen N r 0, multiFacGen_mem N r 0⟩ = 1 := by
    apply (IsLocalization.map_units (Localization N.denoms)
      ⟨multiFacGen N r 0, multiFacGen_mem N r 0⟩).mul_left_cancel
    change algebraMap A (Localization N.denoms) (multiFacGen N r 0) * _ =
      algebraMap A (Localization N.denoms) (multiFacGen N r 0) * 1
    rw [mul_mk'_eq, h0, map_one, mul_one]
  rw [hmk, MvPolynomial.monomial_zero', map_one]

private theorem fracGen_single_one {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (i : Fin r.val) :
    fracGen N r (Finsupp.single i 1) =
      algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.X i) := by
  apply Subtype.ext
  apply (locAllEquiv N r).injective
  dsimp only [fracGen]
  rw [AlgEquiv.apply_symm_apply]
  change MvPolynomial.monomial (Finsupp.single i 1) _ =
    locAllEquiv N r (algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.X i))
  rw [AlgEquiv.commutes]
  have h1 : multiFacGen N r (Finsupp.single i 1) = 1 := by
    rw [multiFacGen]
    apply Finset.prod_eq_one
    intro l _
    have hle1 : (Finsupp.single i 1) l ≤ 1 := by
      by_cases hl : l = i
      · subst hl; rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hl]; exact Nat.zero_le 1
    rw [Normalization.factorialGenerator]
    have hempty : factorialIndices ((Finsupp.single i 1) l) = ∅ := by
      ext x
      simp only [mem_factorialIndices, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, hle⟩
      have h2 : 2 ≤ x.1.val ^ (x.2 + 1) :=
        le_trans x.1.property.two_le (Nat.le_self_pow (Nat.succ_ne_zero x.2) x.1.val)
      omega
    rw [hempty, Finset.prod_empty]
  have hmk : IsLocalization.mk' (Localization N.denoms) 1
      ⟨multiFacGen N r (Finsupp.single i 1), multiFacGen_mem N r _⟩ = 1 := by
    apply (IsLocalization.map_units (Localization N.denoms)
      ⟨multiFacGen N r (Finsupp.single i 1), multiFacGen_mem N r _⟩).mul_left_cancel
    change algebraMap A (Localization N.denoms) (multiFacGen N r (Finsupp.single i 1)) * _ =
      algebraMap A (Localization N.denoms) (multiFacGen N r (Finsupp.single i 1)) * 1
    rw [mul_mk'_eq, h1, map_one, mul_one]
  rw [hmk, ← MvPolynomial.X_pow_eq_monomial, pow_one]
  change MvPolynomial.X i = MvPolynomial.map _ (MvPolynomial.X i)
  rw [MvPolynomial.map_X]

private theorem fracGen_mul {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α β : Fin r.val →₀ ℕ) :
    ∃ c : A,
      fracGen N r α * fracGen N r β = cF N r c * fracGen N r (α + β) ∧
      Ideal.Quotient.mk G.I c =
        ((∏ i : Fin r.val, (α i + β i).choose (α i) : ℕ) : A ⧸ G.I) := by
  obtain ⟨c, hc⟩ := multiFacGen_mul_dvd N r α β
  refine ⟨c, ?_, ?_⟩
  · apply Subtype.ext
    apply (locAllEquiv N r).injective
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_mul, locAllEquiv_cF]
    dsimp only [fracGen]
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial]
    congr 1
    apply (IsLocalization.map_units (Localization N.denoms)
      ⟨multiFacGen N r (α + β), multiFacGen_mem N r (α + β)⟩).mul_left_cancel
    change algebraMap A (Localization N.denoms) (multiFacGen N r (α + β)) * _ =
      algebraMap A (Localization N.denoms) (multiFacGen N r (α + β)) * _
    have hRHS : algebraMap A (Localization N.denoms) (multiFacGen N r (α + β)) *
        (algebraMap A (Localization N.denoms) c *
          IsLocalization.mk' (Localization N.denoms) 1
            ⟨multiFacGen N r (α + β), multiFacGen_mem N r (α + β)⟩) =
        algebraMap A (Localization N.denoms) c := by
      rw [mul_left_comm, mul_mk'_eq, map_one, mul_one]
    rw [hRHS, hc, map_mul, map_mul]
    calc algebraMap A _ (multiFacGen N r α) * algebraMap A _ (multiFacGen N r β) *
          algebraMap A _ c *
          (IsLocalization.mk' (Localization N.denoms) 1 ⟨multiFacGen N r α, multiFacGen_mem N r α⟩ *
            IsLocalization.mk' (Localization N.denoms) 1 ⟨multiFacGen N r β, multiFacGen_mem N r β⟩)
        = (algebraMap A _ (multiFacGen N r α) *
            IsLocalization.mk' (Localization N.denoms) 1 ⟨multiFacGen N r α, multiFacGen_mem N r α⟩) *
          (algebraMap A _ (multiFacGen N r β) *
            IsLocalization.mk' (Localization N.denoms) 1 ⟨multiFacGen N r β, multiFacGen_mem N r β⟩) *
          algebraMap A _ c := by ring
      _ = algebraMap A _ c := by rw [mul_mk'_eq, mul_mk'_eq, map_one, one_mul, one_mul]
  · have hmk_gen : ∀ γ : Fin r.val →₀ ℕ,
        Ideal.Quotient.mk G.I (multiFacGen N r γ) =
          ((∏ i : Fin r.val, (γ i).factorial : ℕ) : A ⧸ G.I) := fun γ => by
      rw [multiFacGen, map_prod, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      exact mk_factorialGenerator N (γ i)
    let m : ℕ := (∏ i : Fin r.val, (α i).factorial) * (∏ i : Fin r.val, (β i).factorial)
    have hm : m ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
    apply isLeftRegular_natCast_quot N hm
    change (m : A ⧸ G.I) * Ideal.Quotient.mk G.I c =
      (m : A ⧸ G.I) * ((∏ i : Fin r.val, (α i + β i).choose (α i) : ℕ) : A ⧸ G.I)
    have hmap := congrArg (Ideal.Quotient.mk G.I) hc
    rw [map_mul, map_mul, hmk_gen, hmk_gen, hmk_gen] at hmap
    have hnat : m * (∏ i : Fin r.val, (α i + β i).choose (α i)) =
        ∏ i : Fin r.val, ((α + β) i).factorial := by
      dsimp only [m]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finsupp.add_apply]
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α i) (β i))
      rw [Nat.add_sub_cancel_left] at hch
      linarith
    rw [← Nat.cast_mul, hnat, hmap, Nat.cast_mul]

private theorem mem_map_cF_iff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (I : Ideal A)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    y ∈ I.map (cF N r) ↔ ∀ α, fracCoord N r y α ∈ I := by
  let S : Ideal (N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :=
    { carrier := {y | ∀ α, fracCoord N r y α ∈ I}
      zero_mem' := fun α => by rw [fracCoord_zero]; exact I.zero_mem
      add_mem' := fun {y z} hy hz α => by rw [fracCoord_add]; exact I.add_mem (hy α) (hz α)
      smul_mem' := fun z y hy => by
        change ∀ α, fracCoord N r (z * y) α ∈ I
        rw [eq_sum_fracGen N r z, eq_sum_fracGen N r y, Finset.sum_mul]
        intro γ
        rw [fracCoord_sum]
        refine I.sum_mem fun α _ => ?_
        rw [Finset.mul_sum, fracCoord_sum]
        refine I.sum_mem fun β _ => ?_
        obtain ⟨c, hmul, _⟩ := fracGen_mul N r α β
        have hterm : cF N r (fracCoord N r z α) * fracGen N r α *
            (cF N r (fracCoord N r y β) * fracGen N r β) =
            cF N r (fracCoord N r z α * fracCoord N r y β * c) * fracGen N r (α + β) := by
          rw [map_mul, map_mul]
          calc cF N r (fracCoord N r z α) * fracGen N r α *
                (cF N r (fracCoord N r y β) * fracGen N r β)
              = cF N r (fracCoord N r z α) * cF N r (fracCoord N r y β) *
                (fracGen N r α * fracGen N r β) := by ring
            _ = cF N r (fracCoord N r z α) * cF N r (fracCoord N r y β) *
                (cF N r c * fracGen N r (α + β)) := by rw [hmul]
            _ = cF N r (fracCoord N r z α) * cF N r (fracCoord N r y β) * cF N r c *
                fracGen N r (α + β) := by ring
        rw [hterm, fracCoord_cF_mul, fracCoord_fracGen]
        by_cases h : α + β = γ
        · simp only [h, ↓reduceIte, mul_one]
          exact I.mul_mem_right c (I.mul_mem_left _ (hy β))
        · simp only [h, ↓reduceIte, mul_zero]; exact I.zero_mem }
  constructor
  · intro hy
    have hle : I.map (cF N r) ≤ S := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha α
      have h1 : cF N r a = cF N r a * fracGen N r 0 := by rw [fracGen_zero, mul_one]
      change fracCoord N r (cF N r a) α ∈ I
      rw [h1, fracCoord_cF_mul, fracCoord_fracGen]
      by_cases h0 : (0 : Fin r.val →₀ ℕ) = α
      · simp only [h0, ↓reduceIte, mul_one]; exact ha
      · simp only [h0, ↓reduceIte, mul_zero]; exact I.zero_mem
    exact hle hy
  · intro hy
    rw [eq_sum_fracGen N r y]
    exact Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hy α))

private theorem mem_fractionIdeal_pow_iff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (b : ℕ)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    y ∈ (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) ^ b ↔
      ∀ α, fracCoord N r y α ∈ G.I ^ b := by
  rw [fractionIdeal_eq_map_cF, ← Ideal.map_pow]
  exact mem_map_cF_iff N r (G.I ^ b) y

private def fracToPDPoly {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) →+*
      PDPoly (A ⧸ G.I) r.val := by
  classical
  let φ : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) →
      PDPoly (A ⧸ G.I) r.val := fun y =>
    ∑ α ∈ (locAllEquiv N r y.val).support,
      Ideal.Quotient.mk G.I (fracCoord N r y α) • PDPoly.basis (A ⧸ G.I) r.val α
  have hrepr : ∀ y α, (PDPoly.basis (A ⧸ G.I) r.val).repr (φ y) α =
      Ideal.Quotient.mk G.I (fracCoord N r y α) := by
    intro y α
    dsimp only [φ]
    rw [map_sum]
    change (Finsupp.applyAddHom α) _ = _
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply]
    by_cases hα : α ∈ (locAllEquiv N r y.val).support
    · rw [Finset.sum_eq_single α]
      · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro β _ hβα
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hβα), smul_zero]
      · intro hnot; exact absurd hα hnot
    · have hz : fracCoord N r y α = 0 :=
        (fracCoord_eq_zero_iff N r y α).mpr (MvPolynomial.notMem_support_iff.mp hα)
      rw [hz, map_zero]
      apply Finset.sum_eq_zero
      intro β hβ
      have hne : α ≠ β := fun heq => hα (heq ▸ hβ)
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne,
        smul_zero]
  have hadd : ∀ y z, φ (y + z) = φ y + φ z := fun y z => by
    apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
    ext α
    rw [map_add, Finsupp.add_apply, hrepr, hrepr, hrepr, fracCoord_add, map_add]
  have hsum : ∀ (s : Finset (Fin r.val →₀ ℕ))
      (g : (Fin r.val →₀ ℕ) → N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))),
      φ (∑ i ∈ s, g i) = ∑ i ∈ s, φ (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
      ext α
      rw [Finset.sum_empty, Finset.sum_empty, hrepr, fracCoord_zero, map_zero, map_zero,
        Finsupp.zero_apply]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
  have hsmul : ∀ (a : A) y, φ (cF N r a * y) = Ideal.Quotient.mk G.I a • φ y := fun a y => by
    apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
    ext α
    rw [map_smul, Finsupp.smul_apply, hrepr, hrepr, fracCoord_cF_mul, map_mul, smul_eq_mul]
  have hgen : ∀ α, φ (fracGen N r α) = PDPoly.basis (A ⧸ G.I) r.val α := fun α => by
    apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
    ext β
    rw [hrepr, fracCoord_fracGen, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : α = β
    · simp only [h, ↓reduceIte, map_one]
    · simp only [h, ↓reduceIte, map_zero]
  refine
    { toFun := φ
      map_one' := by
        rw [← fracGen_zero N r, hgen]
        rw [PDPoly.basis_apply]
        apply Finset.prod_eq_one
        intro i _
        exact (PDPoly.gamma (A ⧸ G.I) r.val).dpow_zero (PDPoly.X_mem_augIdeal _ _ i)
      map_zero' := by
        apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
        ext α
        rw [hrepr, fracCoord_zero, map_zero, map_zero, Finsupp.zero_apply]
      map_add' := hadd
      map_mul' := fun y z => by
        conv_lhs => rw [eq_sum_fracGen N r y, eq_sum_fracGen N r z]
        conv_rhs => rw [eq_sum_fracGen N r y, eq_sum_fracGen N r z]
        rw [Finset.sum_mul, hsum, hsum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro α _
        rw [Finset.mul_sum, hsum, hsum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro β _
        obtain ⟨c, hmul, hmkc⟩ := fracGen_mul N r α β
        have hterm : cF N r (fracCoord N r y α) * fracGen N r α *
            (cF N r (fracCoord N r z β) * fracGen N r β) =
            cF N r (fracCoord N r y α * fracCoord N r z β * c) * fracGen N r (α + β) := by
          rw [map_mul, map_mul]
          calc cF N r (fracCoord N r y α) * fracGen N r α *
                (cF N r (fracCoord N r z β) * fracGen N r β)
              = cF N r (fracCoord N r y α) * cF N r (fracCoord N r z β) *
                (fracGen N r α * fracGen N r β) := by ring
            _ = cF N r (fracCoord N r y α) * cF N r (fracCoord N r z β) *
                (cF N r c * fracGen N r (α + β)) := by rw [hmul]
            _ = cF N r (fracCoord N r y α) * cF N r (fracCoord N r z β) * cF N r c *
                fracGen N r (α + β) := by ring
        rw [hterm, hsmul, hsmul, hsmul, hgen, hgen, hgen, smul_mul_smul_comm, PDPoly.basis_mul,
          map_mul, map_mul, hmkc]
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, Nat.cast_prod, mul_assoc] }

private theorem fracToPDPoly_repr {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    (PDPoly.basis (A ⧸ G.I) r.val).repr (fracToPDPoly N r y) α =
      Ideal.Quotient.mk G.I (fracCoord N r y α) := by
  classical
  dsimp only [fracToPDPoly, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_sum]
  change (Finsupp.applyAddHom α) _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  by_cases hα : α ∈ (locAllEquiv N r y.val).support
  · rw [Finset.sum_eq_single α]
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro β _ hβα
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hβα), smul_zero]
    · intro hnot; exact absurd hα hnot
  · have hz : fracCoord N r y α = 0 :=
      (fracCoord_eq_zero_iff N r y α).mpr (MvPolynomial.notMem_support_iff.mp hα)
    rw [hz, map_zero]
    apply Finset.sum_eq_zero
    intro β hβ
    have hne : α ≠ β := fun heq => hα (heq ▸ hβ)
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne,
      smul_zero]

private theorem fracToPDPoly_fracGen {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) :
    fracToPDPoly N r (fracGen N r α) = PDPoly.basis (A ⧸ G.I) r.val α := by
  apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
  ext β
  rw [fracToPDPoly_repr, fracCoord_fracGen, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : α = β
  · simp only [h, ↓reduceIte, map_one]
  · simp only [h, ↓reduceIte, map_zero]

private theorem fracToPDPoly_cF {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (a : A) :
    fracToPDPoly N r (cF N r a) = algebraMap (A ⧸ G.I) (PDPoly (A ⧸ G.I) r.val)
      (Ideal.Quotient.mk G.I a) := by
  apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
  ext β
  have h1 : cF N r a = cF N r a * fracGen N r 0 := by rw [fracGen_zero, mul_one]
  have h0 : (1 : PDPoly (A ⧸ G.I) r.val) = PDPoly.basis (A ⧸ G.I) r.val 0 := by
    rw [← fracToPDPoly_fracGen N r 0, fracGen_zero, map_one]
  have hsm : algebraMap (A ⧸ G.I) (PDPoly (A ⧸ G.I) r.val) (Ideal.Quotient.mk G.I a) =
      Ideal.Quotient.mk G.I a • PDPoly.basis (A ⧸ G.I) r.val 0 := by
    rw [Algebra.smul_def, ← h0, mul_one]
  rw [fracToPDPoly_repr, h1, fracCoord_cF_mul, fracCoord_fracGen, hsm,
    map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases h : (0 : Fin r.val →₀ ℕ) = β
  · simp only [h, ↓reduceIte, mul_one]
  · simp only [h, ↓reduceIte, mul_zero, map_zero]

private theorem fracToPDPoly_algebraMap {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (f : MvPolynomial (Fin r.val) A) :
    fracToPDPoly N r (algebraMap (MvPolynomial (Fin r.val) A) _ f) =
      MvPolynomial.aeval (PDPoly.X (A ⧸ G.I) r.val) (MvPolynomial.map (Ideal.Quotient.mk G.I) f) := by
  have h : (fracToPDPoly N r).comp (algebraMap (MvPolynomial (Fin r.val) A) _) =
      (MvPolynomial.aeval (PDPoly.X (A ⧸ G.I) r.val)).toRingHom.comp
        (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change fracToPDPoly N r (cF N r a) = _
      rw [fracToPDPoly_cF, RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X, ← fracGen_single_one N r i, fracToPDPoly_fracGen,
        PDPoly.basis_apply]
      rw [Finset.prod_eq_single i]
      · rw [Finsupp.single_eq_same,
          (PDPoly.gamma (A ⧸ G.I) r.val).dpow_one (PDPoly.X_mem_augIdeal _ _ i)]
      · intro l _ hl
        rw [Finsupp.single_eq_of_ne hl,
          (PDPoly.gamma (A ⧸ G.I) r.val).dpow_zero (PDPoly.X_mem_augIdeal _ _ l)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  exact RingHom.congr_fun h f

private theorem ker_fracToPDPoly {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    RingHom.ker (fracToPDPoly N r) =
      N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) := by
  ext y
  rw [RingHom.mem_ker, fractionIdeal_eq_map_cF, mem_map_cF_iff]
  constructor
  · intro hy α
    have h := congrArg (fun z => (PDPoly.basis (A ⧸ G.I) r.val).repr z α) hy
    rw [fracToPDPoly_repr, map_zero, Finsupp.zero_apply] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  · intro hy
    apply (PDPoly.basis (A ⧸ G.I) r.val).repr.injective
    ext α
    rw [fracToPDPoly_repr, map_zero, Finsupp.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hy α)

private theorem fracToPDPoly_surjective {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) : Function.Surjective (fracToPDPoly N r) := by
  intro z
  choose lift hlift using fun α => Ideal.Quotient.mk_surjective ((PDPoly.basis (A ⧸ G.I) r.val).repr z α)
  refine ⟨∑ α ∈ ((PDPoly.basis (A ⧸ G.I) r.val).repr z).support,
    cF N r (lift α) * fracGen N r α, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← (PDPoly.basis (A ⧸ G.I) r.val).linearCombination_repr z,
    Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_mul, fracToPDPoly_cF, fracToPDPoly_fracGen, hlift α, Algebra.smul_def]

private def envEvalₐ {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (b : ℕ) :
    N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) →+*
      N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) ⧸
        (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) ^ b :=
  (AdicCompletion.evalₐ
    (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) b).toRingHom

private def envEvalOne {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) →+*
      N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) ⧸
        N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
  (AdicCompletion.evalOneₐ
    (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).toRingHom

private theorem envEvalₐ_toEnvelope {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (b : ℕ)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    envEvalₐ N r b (N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) y) =
      Ideal.Quotient.mk _ y :=
  AdicCompletion.evalₐ_of _ b y

private theorem envEvalOne_toEnvelope {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    envEvalOne N r (N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) y) =
      Ideal.Quotient.mk _ y :=
  AdicCompletion.evalOneₐ_of _ y

private theorem factor_envEvalₐ_one {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    Ideal.Quotient.factor (show (N.fractionIdeal (lambdaAlgebra N r)
        (RingHom.ker (augmentation r G))) ^ 1 ≤ _ by simp) (envEvalₐ N r 1 x) =
      envEvalOne N r x :=
  AdicCompletion.factorₐ_evalₐ_one
    (I := N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) x

private theorem envCoeff_exists {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    ∃ a : A, ∀ (b : ℕ)
      (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))),
      envEvalₐ N r b x = Ideal.Quotient.mk _ y → a - fracCoord N r y α ∈ G.I ^ b := by
  let J := N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))
  obtain ⟨f, hf⟩ := AdicCompletion.mk_surjective J
    (N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) x
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      fracCoord N r (f.val m) α ≡ fracCoord N r (f.val n) α
        [SMOD (G.I ^ m • (⊤ : Submodule A A))] := by
    intro m n hmn
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
      Ideal.map_id, ← fracCoord_sub]
    have hdiff : f.val m - f.val n ∈ J ^ m := by
      have h1 := (SModEq.sub_mem (U := (J ^ m • (⊤ : Submodule _ _)))).mp (f.property hmn)
      rwa [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
        Ideal.map_id] at h1
    exact (mem_fractionIdeal_pow_iff N r m _).mp hdiff α
  obtain ⟨a, ha⟩ := N.complete.toIsPrecomplete.prec' (fun b => fracCoord N r (f.val b) α) hcauchy
  refine ⟨a, fun b y hy => ?_⟩
  have hfa : a - fracCoord N r (f.val b) α ∈ G.I ^ b := by
    have h1 := (SModEq.sub_mem (U := (G.I ^ b • (⊤ : Submodule A A)))).mp (ha b)
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
      Ideal.map_id] at h1
    simpa only [neg_sub] using neg_mem h1
  have hfy : f.val b - y ∈ J ^ b := by
    have hy' : AdicCompletion.evalₐ J b (AdicCompletion.mk J _ f) = Ideal.Quotient.mk (J ^ b) y := by
      rw [hf]; exact hy
    rw [AdicCompletion.evalₐ_mk] at hy'
    exact Ideal.Quotient.eq.mp hy'
  have hfy_c : fracCoord N r (f.val b) α - fracCoord N r y α ∈ G.I ^ b := by
    rw [← fracCoord_sub]
    exact (mem_fractionIdeal_pow_iff N r b _).mp hfy α
  have hsum := Ideal.add_mem _ hfa hfy_c
  rwa [sub_add_sub_cancel] at hsum

private def envCoeff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) : A :=
  (envCoeff_exists N r x α).choose

private theorem envCoeff_spec {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) (b : ℕ)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (hy : envEvalₐ N r b x = Ideal.Quotient.mk _ y) :
    envCoeff N r x α - fracCoord N r y α ∈ G.I ^ b :=
  (envCoeff_exists N r x α).choose_spec b y hy

private theorem envCoeff_unique {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) (a : A)
    (ha : ∀ (b : ℕ)
      (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))),
      envEvalₐ N r b x = Ideal.Quotient.mk _ y → a - fracCoord N r y α ∈ G.I ^ b) :
    envCoeff N r x α = a := by
  apply sub_eq_zero.mp
  refine N.complete.toIsHausdorff.haus' (envCoeff N r x α - a) fun b => ?_
  rw [SModEq.zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
    Ideal.map_id]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b x)
  have h1 := envCoeff_spec N r x α b y hy.symm
  have h2 := ha b y hy.symm
  have hdiff := Ideal.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at hdiff

private theorem envCoeff_zero {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (α : Fin r.val →₀ ℕ) :
    envCoeff N r 0 α = 0 := by
  apply envCoeff_unique
  intro b y hy
  rw [map_zero] at hy
  have hy0 : y ∈ (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) ^ b :=
    Ideal.Quotient.eq_zero_iff_mem.mp hy.symm
  rw [zero_sub]
  exact neg_mem ((mem_fractionIdeal_pow_iff N r b y).mp hy0 α)

private theorem envCoeff_add {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x z : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    envCoeff N r (x + z) α = envCoeff N r x α + envCoeff N r z α := by
  apply envCoeff_unique
  intro b y hy
  obtain ⟨yx, hyx⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b x)
  obtain ⟨yz, hyz⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b z)
  have h1 := envCoeff_spec N r x α b yx hyx.symm
  have h2 := envCoeff_spec N r z α b yz hyz.symm
  have hdiff : yx + yz - y ∈
      (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) ^ b := by
    rw [map_add, ← hyx, ← hyz, ← (Ideal.Quotient.mk _).map_add] at hy
    exact Ideal.Quotient.eq.mp hy
  have h3 : fracCoord N r yx α + fracCoord N r yz α - fracCoord N r y α ∈ G.I ^ b := by
    rw [← fracCoord_add, ← fracCoord_sub]
    exact (mem_fractionIdeal_pow_iff N r b _).mp hdiff α
  have hsum := Ideal.add_mem _ (Ideal.add_mem _ h1 h2) h3
  convert hsum using 1
  ring

private theorem envCoeff_cE_mul {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (a : A)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    envCoeff N r
      (((algebraMap (MvPolynomial (Fin r.val) A)
          (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
          (algebraMap A (MvPolynomial (Fin r.val) A))) a * x) α =
      a * envCoeff N r x α := by
  apply envCoeff_unique
  intro b y hy
  obtain ⟨yx, hyx⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b x)
  have h1 := envCoeff_spec N r x α b yx hyx.symm
  have hdiff : cF N r a * yx - y ∈
      (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) ^ b := by
    have hto : ((algebraMap (MvPolynomial (Fin r.val) A)
        (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
        (algebraMap A (MvPolynomial (Fin r.val) A))) a =
        N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) (cF N r a) :=
      (toEnvelope_cF N r a).symm
    rw [map_mul, hto, envEvalₐ_toEnvelope, ← hyx, ← map_mul] at hy
    exact Ideal.Quotient.eq.mp hy
  have h2 : a * fracCoord N r yx α - fracCoord N r y α ∈ G.I ^ b := by
    rw [← fracCoord_cF_mul, ← fracCoord_sub]
    exact (mem_fractionIdeal_pow_iff N r b _).mp hdiff α
  have hsum := Ideal.add_mem _ (Ideal.mul_mem_left _ a h1) h2
  convert hsum using 1
  ring

private theorem envCoeff_toEnvelope {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    envCoeff N r (N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) y) α =
      fracCoord N r y α := by
  apply envCoeff_unique
  intro b z hz
  have hdy : y - z ∈
      (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) ^ b := by
    rw [envEvalₐ_toEnvelope] at hz
    exact Ideal.Quotient.eq.mp hz
  rw [← fracCoord_sub]
  exact (mem_fractionIdeal_pow_iff N r b _).mp hdy α

private theorem envCoeff_inj {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    {x z : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))}
    (h : ∀ α, envCoeff N r x α = envCoeff N r z α) : x = z := by
  apply AdicCompletion.ext_evalₐ
  intro b
  obtain ⟨yx, hyx⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b x)
  obtain ⟨yz, hyz⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b z)
  change envEvalₐ N r b x = envEvalₐ N r b z
  rw [← hyx, ← hyz]
  apply Ideal.Quotient.eq.mpr
  rw [mem_fractionIdeal_pow_iff]
  intro α
  have h1 := envCoeff_spec N r x α b yx hyx.symm
  have h2 := envCoeff_spec N r z α b yz hyz.symm
  rw [h α] at h1
  rw [fracCoord_sub]
  have hdiff := Ideal.sub_mem _ h2 h1
  rwa [sub_sub_sub_cancel_left] at hdiff

private theorem envCoeff_finite_mod {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) (b : ℕ) :
    {α : Fin r.val →₀ ℕ | envCoeff N r x α ∉ G.I ^ b}.Finite := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b x)
  refine ((locAllEquiv N r y.val).support.finite_toSet).subset fun α hα => ?_
  by_contra hnot
  have hz : fracCoord N r y α = 0 :=
    (fracCoord_eq_zero_iff N r y α).mpr (MvPolynomial.notMem_support_iff.mp hnot)
  have hmem := envCoeff_spec N r x α b y hy.symm
  rw [hz, sub_zero] at hmem
  exact hα hmem

private theorem envCoeff_exists_of_null {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (c : (Fin r.val →₀ ℕ) → A)
    (hnull : ∀ b : ℕ, {α : Fin r.val →₀ ℕ | c α ∉ G.I ^ b}.Finite) :
    ∃ x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)),
      ∀ α, envCoeff N r x α = c α := by
  classical
  let J := N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))
  let F' := N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))
  let y : ℕ → F' := fun b =>
    ∑ α ∈ (hnull b).toFinset, cF N r (c α) * fracGen N r α
  have hcoord : ∀ b α, fracCoord N r (y b) α = if α ∈ (hnull b).toFinset then c α else 0 := by
    intro b α
    dsimp only [y]
    rw [fracCoord_sum]
    by_cases hα : α ∈ (hnull b).toFinset
    · simp only [hα, ↓reduceIte]
      rw [Finset.sum_eq_single α]
      · rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [↓reduceIte, mul_one]
      · intro β _ hβα
        rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [hβα, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hα hnot
    · simp only [hα, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro β hβ
      have hne : β ≠ α := fun heq => hα (heq ▸ hβ)
      rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [hne, ↓reduceIte, mul_zero]
  have happrox : ∀ b α, c α - fracCoord N r (y b) α ∈ G.I ^ b := by
    intro b α
    rw [hcoord]
    by_cases hα : α ∈ (hnull b).toFinset
    · simp only [hα, ↓reduceIte, sub_self]; exact (G.I ^ b).zero_mem
    · simp only [hα, ↓reduceIte, sub_zero]
      by_contra hnot
      exact hα ((hnull b).mem_toFinset.mpr hnot)
  have hcauchy : AdicCompletion.IsAdicCauchy J F' y := by
    intro m n hmn
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
      Ideal.map_id, mem_fractionIdeal_pow_iff]
    intro α
    rw [fracCoord_sub]
    have h1 := happrox m α
    have h2 : c α - fracCoord N r (y n) α ∈ G.I ^ m := Ideal.pow_le_pow_right hmn (happrox n α)
    have hdiff := Ideal.sub_mem _ h2 h1
    rwa [sub_sub_sub_cancel_left] at hdiff
  let seq : AdicCompletion.AdicCauchySequence J F' := ⟨y, hcauchy⟩
  let x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
    AdicCompletion.mk J F' seq
  refine ⟨x, fun α => ?_⟩
  apply envCoeff_unique
  intro b z hz
  have hdz : y b - z ∈ J ^ b := by
    have hev : envEvalₐ N r b x = Ideal.Quotient.mk (J ^ b) (y b) :=
      AdicCompletion.evalₐ_mk J b seq
    rw [hev] at hz
    exact Ideal.Quotient.eq.mp hz
  have h1 := happrox b α
  have h2 : fracCoord N r (y b) α - fracCoord N r z α ∈ G.I ^ b := by
    rw [← fracCoord_sub]
    exact (mem_fractionIdeal_pow_iff N r b _).mp hdz α
  have hsum := Ideal.add_mem _ h1 h2
  rwa [sub_add_sub_cancel] at hsum

private theorem ker_envEvalOne {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    RingHom.ker (envEvalOne N r) =
      G.I.map ((algebraMap (MvPolynomial (Fin r.val) A)
        (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
        (algebraMap A (MvPolynomial (Fin r.val) A))) := by
  let cE' := (algebraMap (MvPolynomial (Fin r.val) A)
    (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
    (algebraMap A (MvPolynomial (Fin r.val) A))
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hcoeff_mem : ∀ α, envCoeff N r x α ∈ G.I := by
      intro α
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r 1 x)
      have hyJ : y ∈ N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) := by
        have hf := factor_envEvalₐ_one N r x
        rw [← hy, hx] at hf
        exact Ideal.Quotient.eq_zero_iff_mem.mp hf
      have h1 := envCoeff_spec N r x α 1 y hy.symm
      rw [pow_one] at h1
      have h2 : fracCoord N r y α ∈ G.I := by
        rw [fractionIdeal_eq_map_cF, mem_map_cF_iff] at hyJ
        exact hyJ α
      have hsum := Ideal.add_mem _ h1 h2
      rwa [sub_add_cancel] at hsum
    rcases N.principal with hbot | ⟨h, hreg, hspan⟩
    · have hx0 : x = 0 := by
        apply envCoeff_inj N r
        intro α
        rw [envCoeff_zero]
        have := hcoeff_mem α
        rwa [hbot, Ideal.mem_bot] at this
      rw [hx0]
      exact Ideal.zero_mem _
    · have hex : ∀ α, ∃ q : A, envCoeff N r x α = h * q := fun α => by
        have hmem := hcoeff_mem α
        rw [hspan, Ideal.mem_span_singleton] at hmem
        exact hmem
      choose q hq using hex
      have hnull : ∀ b : ℕ, {α : Fin r.val →₀ ℕ | q α ∉ G.I ^ b}.Finite := by
        intro b
        refine (envCoeff_finite_mod N r x (b + 1)).subset fun α hα hmem => ?_
        apply hα
        rw [hspan, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem ⊢
        obtain ⟨t, ht⟩ := hmem
        rw [hq α, pow_succ', mul_assoc] at ht
        exact ⟨t, hreg ht⟩
      obtain ⟨w, hw⟩ := envCoeff_exists_of_null N r q hnull
      have hxw : x = cE' h * w := by
        apply envCoeff_inj N r
        intro α
        rw [envCoeff_cE_mul, hw α, hq α]
      rw [hxw]
      exact Ideal.mul_mem_right w _ (Ideal.mem_map_of_mem cE' (by rw [hspan]; exact Ideal.subset_span rfl))
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hto : cE' a = N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) (cF N r a) :=
      (toEnvelope_cF N r a).symm
    change envEvalOne N r (cE' a) = 0
    rw [hto, envEvalOne_toEnvelope]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [fractionIdeal_eq_map_cF]
    exact Ideal.mem_map_of_mem _ ha

private def envToPDPoly {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) →+*
      PDPoly (A ⧸ G.I) r.val :=
  (Ideal.Quotient.lift
      (N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
      (fracToPDPoly N r)
      (fun _ hy => by rw [← RingHom.mem_ker, ker_fracToPDPoly]; exact hy)).comp
    (envEvalOne N r)

private theorem envToPDPoly_toEnvelope {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    envToPDPoly N r (N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) y) =
      fracToPDPoly N r y := rfl

private theorem envToPDPoly_repr {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))
    (α : Fin r.val →₀ ℕ) :
    (PDPoly.basis (A ⧸ G.I) r.val).repr (envToPDPoly N r x) α =
      Ideal.Quotient.mk G.I (envCoeff N r x α) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r 1 x)
  have h1 : envEvalOne N r x = Ideal.Quotient.mk _ y := by
    rw [← factor_envEvalₐ_one N r x, ← hy]
    rfl
  have heq : envToPDPoly N r x = fracToPDPoly N r y := by
    dsimp only [envToPDPoly]
    rw [RingHom.comp_apply, h1, Ideal.Quotient.lift_mk]
  rw [heq, fracToPDPoly_repr]
  have hdiff := envCoeff_spec N r x α 1 y hy.symm
  rw [pow_one] at hdiff
  exact (Ideal.Quotient.eq.mpr hdiff).symm

private theorem envToPDPoly_surjective {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) : Function.Surjective (envToPDPoly N r) := by
  intro z
  obtain ⟨y, rfl⟩ := fracToPDPoly_surjective N r z
  exact ⟨N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) y,
    envToPDPoly_toEnvelope N r y⟩

private theorem ker_envToPDPoly {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    RingHom.ker (envToPDPoly N r) =
      G.I.map ((algebraMap (MvPolynomial (Fin r.val) A)
        (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
        (algebraMap A (MvPolynomial (Fin r.val) A))) := by
  rw [← ker_envEvalOne N r]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (envEvalOne N r x)
  rw [← hy]
  dsimp only [envToPDPoly]
  rw [RingHom.comp_apply, ← hy, Ideal.Quotient.lift_mk,
    Ideal.Quotient.eq_zero_iff_mem, ← ker_fracToPDPoly N r, RingHom.mem_ker]

private def envToD {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) →+* (pdEnvelope r G).object :=
  (pdEnvelopeEquiv r G).toRingHom.comp (envToPDPoly N r)

private theorem envToD_comp_algebraMap {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    (envToD N r).comp
        (algebraMap (MvPolynomial (Fin r.val) A)
          (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))) =
      (pdEnvelope r G).algebraMap.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
  apply RingHom.ext
  intro f
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change pdEnvelopeEquiv r G (envToPDPoly N r
    (N.toEnvelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))
      (algebraMap (MvPolynomial (Fin r.val) A) _ f))) = _
  rw [envToPDPoly_toEnvelope, fracToPDPoly_algebraMap, pdEnvelopeEquiv_aeval]
  rfl

private theorem envToD_surjective {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) : Function.Surjective (envToD N r) :=
  (pdEnvelopeEquiv r G).surjective.comp (envToPDPoly_surjective N r)

private theorem ker_envToD {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) :
    RingHom.ker (envToD N r) =
      G.I.map ((algebraMap (MvPolynomial (Fin r.val) A)
        (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
        (algebraMap A (MvPolynomial (Fin r.val) A))) := by
  rw [← ker_envToPDPoly N r]
  ext x
  simp only [envToD, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, map_eq_zero_iff _ (pdEnvelopeEquiv r G).injective]

private theorem mem_mvPolynomial_span_X_pow_iff {R : Type*} [CommRing R] (d n : ℕ)
    (f : MvPolynomial (Fin d) R) :
    f ∈ (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R))) ^ n ↔
      ∀ α : Fin d →₀ ℕ, α.degree < n → f.coeff α = 0 := by
  have hdeg_add : ∀ α β : Fin d →₀ ℕ, (α + β).degree = α.degree + β.degree := fun α β => by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl
  let degIdeal : ℕ → Ideal (MvPolynomial (Fin d) R) := fun k =>
    { carrier := {g | ∀ α : Fin d →₀ ℕ, α.degree < k → g.coeff α = 0}
      zero_mem' := fun _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl
      add_mem' := fun {g₁ g₂} h₁ h₂ α hα => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁ α hα, h₂ α hα, add_zero]
      smul_mem' := fun g₁ g₂ h₂ α hα => by
        classical
        change (g₁ * g₂).coeff α = 0
        rw [MvPolynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro x hx
        have hdeg : x.1.degree + x.2.degree = α.degree := by
          rw [← hdeg_add, Finset.mem_antidiagonal.mp hx]
        rw [h₂ x.2 (by omega), mul_zero] }
  have hmul : ∀ m k, degIdeal m * degIdeal k ≤ degIdeal (m + k) := by
    intro m k
    rw [Ideal.mul_le]
    intro g₁ hg₁ g₂ hg₂ α hα
    classical
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hdeg : x.1.degree + x.2.degree = α.degree := by
      rw [← hdeg_add, Finset.mem_antidiagonal.mp hx]
    by_cases h1 : x.1.degree < m
    · rw [hg₁ x.1 h1, zero_mul]
    · rw [hg₂ x.2 (by omega), mul_zero]
  have hpow : (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R))) ^ n ≤
      degIdeal n := by
    induction n with
    | zero =>
      intro g _ α hα
      exact absurd hα (Nat.not_lt_zero _)
    | succ k ih =>
      rw [pow_succ]
      have h1 : Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R)) ≤
          degIdeal 1 := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩ α hα
        have hα0 : α = 0 := by
          ext l
          have hle : α l ≤ α.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have h0l : (0 : Fin d →₀ ℕ) l = 0 := rfl
          omega
        subst hα0
        rw [MvPolynomial.coeff_X]
        have hne : Finsupp.single i 1 ≠ (0 : Fin d →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
        simp only [hne, ↓reduceIte]
      exact (Ideal.mul_mono ih h1).trans (hmul k 1)
  constructor
  · exact fun hf => hpow hf
  · intro hf
    rw [MvPolynomial.as_sum f]
    refine Ideal.sum_mem _ fun α hα => ?_
    have hge : n ≤ α.degree := by
      by_contra hlt
      exact MvPolynomial.mem_support_iff.mp hα (hf α (not_le.mp hlt))
    rw [MvPolynomial.monomial_eq]
    refine Ideal.mul_mem_left _ _ ?_
    have hprod_mem : ∀ (s : Finset (Fin d)),
        (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) R) ^ α i) ∈
          (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R))) ^
            (∑ i ∈ s, α i) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, pow_zero, Ideal.one_eq_top]
        trivial
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
        exact Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (α i)) ih
    have hdeg_eq : ∑ i ∈ α.support, α i = α.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        Finsupp.notMem_support_iff.mp hi
    rw [Finsupp.prod]
    exact Ideal.pow_le_pow_right hge (hdeg_eq ▸ hprod_mem α.support)

private theorem mem_fractionOrder_iff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (n : ℕ)
    (y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    y ∈ fractionOrder N r n ↔ ∀ α : Fin r.val →₀ ℕ, α.degree < n → fracCoord N r y α = 0 := by
  let vars : Ideal (MvPolynomial (Fin r.val) A) := Ideal.span (Set.range MvPolynomial.X)
  let varsLoc : Ideal (MvPolynomial (Fin r.val) (Localization N.denoms)) :=
    Ideal.span (Set.range MvPolynomial.X)
  have hmap_vars : (vars.map (algebraMap (MvPolynomial (Fin r.val) A) _)).map
      (locAllEquiv N r).toRingHom = varsLoc := by
    rw [Ideal.map_map]
    have hcomp : (locAllEquiv N r).toRingHom.comp (algebraMap (MvPolynomial (Fin r.val) A) _) =
        MvPolynomial.map (algebraMap A (Localization N.denoms)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change locAllEquiv N r (cF N r a).val =
          MvPolynomial.map (algebraMap A (Localization N.denoms)) (MvPolynomial.C a)
        rw [locAllEquiv_cF, MvPolynomial.map_C]
      · intro i
        change locAllEquiv N r (algebraMap (MvPolynomial (Fin r.val) A) _ (MvPolynomial.X i)) =
          MvPolynomial.map (algebraMap A (Localization N.denoms)) (MvPolynomial.X i)
        rw [AlgEquiv.commutes]
        rfl
    rw [hcomp, Ideal.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, MvPolynomial.map_X]
  have hmem_iff : y ∈ fractionOrder N r n ↔ locAllEquiv N r y.val ∈ varsLoc ^ n := by
    rw [fractionOrder, Ideal.mem_comap]
    change y.val ∈ (vars.map (algebraMap (MvPolynomial (Fin r.val) A) _)) ^ n ↔ _
    have hpow_map : ((vars.map (algebraMap (MvPolynomial (Fin r.val) A) _)) ^ n).map
        (locAllEquiv N r).toRingHom = varsLoc ^ n := by
      rw [Ideal.map_pow, hmap_vars]
    rw [← hpow_map]
    constructor
    · intro hy
      exact Ideal.mem_map_of_mem (locAllEquiv N r).toRingHom hy
    · intro hy
      have hsymm := Ideal.mem_map_of_mem (locAllEquiv N r).symm.toRingHom hy
      rw [Ideal.map_map] at hsymm
      have hid : (locAllEquiv N r).symm.toRingHom.comp (locAllEquiv N r).toRingHom =
          RingHom.id _ := by
        ext z; exact (locAllEquiv N r).symm_apply_apply z
      rw [hid, Ideal.map_id] at hsymm
      change (locAllEquiv N r).symm (locAllEquiv N r y.val) ∈ _ at hsymm
      rwa [AlgEquiv.symm_apply_apply] at hsymm
  rw [hmem_iff, mem_mvPolynomial_span_X_pow_iff]
  exact forall_congr' fun α => imp_congr_right fun _ => (fracCoord_eq_zero_iff N r y α).symm

private theorem mem_completedOrder_iff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (n : ℕ)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    x ∈ completedOrder N r n ↔ ∀ α : Fin r.val →₀ ℕ, α.degree < n → envCoeff N r x α = 0 := by
  let J := N.fractionIdeal (lambdaAlgebra N r) (RingHom.ker (augmentation r G))
  constructor
  · intro hx α hα
    refine N.complete.toIsHausdorff.haus' (envCoeff N r x α) fun b => ?_
    rw [SModEq.zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
      Ideal.map_id]
    have hxb : envEvalₐ N r b x ∈ (fractionOrder N r n).map (Ideal.Quotient.mk (J ^ b)) :=
      Ideal.mem_iInf.mp hx b
    have hmem_map : ∀ z ∈ (fractionOrder N r n).map (Ideal.Quotient.mk (J ^ b)),
        ∃ y ∈ fractionOrder N r n, z = Ideal.Quotient.mk (J ^ b) y := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
      · exact ⟨0, Ideal.zero_mem _, (map_zero _).symm⟩
      · rintro _ _ _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, Ideal.add_mem _ hy₁ hy₂, ((Ideal.Quotient.mk (J ^ b)).map_add y₁ y₂).symm⟩
      · rintro q _ _ ⟨y, hy, rfl⟩
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨u * y, Ideal.mul_mem_left _ u hy, ((Ideal.Quotient.mk (J ^ b)).map_mul u y).symm⟩
    obtain ⟨y, hy, heq⟩ := hmem_map _ hxb
    have hspec := envCoeff_spec N r x α b y heq
    rw [(mem_fractionOrder_iff N r n y).mp hy α hα, sub_zero] at hspec
    exact hspec
  · intro hx
    rw [completedOrder, Ideal.mem_iInf]
    intro b
    change envEvalₐ N r b x ∈ (fractionOrder N r n).map (Ideal.Quotient.mk (J ^ b))
    classical
    let S := (envCoeff_finite_mod N r x b).toFinset
    let y : N.fractions (lambdaAlgebra N r) (RingHom.ker (augmentation r G)) :=
      ∑ α ∈ S, cF N r (envCoeff N r x α) * fracGen N r α
    have hy_coord : ∀ α, fracCoord N r y α = if α ∈ S then envCoeff N r x α else 0 := by
      intro α
      dsimp only [y]
      rw [fracCoord_sum]
      by_cases hα : α ∈ S
      · simp only [hα, ↓reduceIte]
        rw [Finset.sum_eq_single α]
        · rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [↓reduceIte, mul_one]
        · intro β _ hβα
          rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [hβα, ↓reduceIte, mul_zero]
        · intro hnot; exact absurd hα hnot
      · simp only [hα, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro β hβ
        have hne : β ≠ α := fun heq => hα (heq ▸ hβ)
        rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [hne, ↓reduceIte, mul_zero]
    have hy_ord : y ∈ fractionOrder N r n := by
      rw [mem_fractionOrder_iff]
      intro α hα
      rw [hy_coord, hx α hα]
      split_ifs <;> rfl
    have hev : envEvalₐ N r b x = Ideal.Quotient.mk (J ^ b) y := by
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (envEvalₐ N r b x)
      rw [← hz]
      apply Ideal.Quotient.eq.mpr
      rw [mem_fractionIdeal_pow_iff]
      intro α
      rw [fracCoord_sub]
      have h1 := envCoeff_spec N r x α b z hz.symm
      have h2 : envCoeff N r x α - fracCoord N r y α ∈ G.I ^ b := by
        rw [hy_coord]
        by_cases hα : α ∈ S
        · simp only [hα, ↓reduceIte, sub_self]; exact (G.I ^ b).zero_mem
        · simp only [hα, ↓reduceIte, sub_zero]
          by_contra hnot
          exact hα ((envCoeff_finite_mod N r x b).mem_toFinset.mpr hnot)
      have hdiff := Ideal.sub_mem _ h2 h1
      rwa [sub_sub_sub_cancel_left] at hdiff
    rw [hev]
    exact Ideal.mem_map_of_mem _ hy_ord

private theorem factorialGenerator_mul_mem_I_pow_iff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (n b : ℕ) (a : A) :
    N.factorialGenerator n * a ∈ G.I ^ b ↔ a ∈ G.I ^ b := by
  refine ⟨fun h => ?_, fun h => Ideal.mul_mem_left _ _ h⟩
  have hmod1 : ∀ y : A, N.factorialGenerator n * y ∈ G.I → y ∈ G.I := by
    intro y hy
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    rw [map_mul, mk_factorialGenerator N n] at hq
    exact isLeftRegular_natCast_quot N (Nat.factorial_ne_zero n)
      (by simpa only [mul_zero] using hq)
  rcases N.principal with hbot | ⟨h, hreg, hspan⟩
  · cases b with
    | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ b =>
      rw [hbot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero b), Ideal.zero_eq_bot,
        Ideal.mem_bot] at h ⊢
      exact factorialGenerator_isLeftRegular N n (by simpa only [mul_zero] using h)
  · induction b generalizing a with
    | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ b ih =>
      have haI : a ∈ G.I :=
        hmod1 a (Ideal.pow_le_pow_right (Nat.succ_pos b) h |> fun hm => by rwa [pow_one] at hm)
      rw [hspan, Ideal.mem_span_singleton] at haI
      obtain ⟨a', rfl⟩ := haI
      rw [hspan, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      obtain ⟨t, ht⟩ := h
      have ht' : N.factorialGenerator n * a' = h ^ b * t := by
        apply hreg
        calc h * (N.factorialGenerator n * a') = N.factorialGenerator n * (h * a') := by ring
          _ = h ^ (b + 1) * t := ht
          _ = h * (h ^ b * t) := by rw [pow_succ', mul_assoc]
      have ha'mem : a' ∈ G.I ^ b := ih a' (by
        rw [hspan, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨t, ht'⟩)
      rw [hspan, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha'mem
      obtain ⟨u, hu⟩ := ha'mem
      refine ⟨u, ?_⟩
      rw [hu, pow_succ', mul_assoc]

private theorem mem_factorialLevel_iff {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (n : ℕ)
    (x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))) :
    x ∈ factorialLevel N r n ↔
      (∀ α : Fin r.val →₀ ℕ, α.degree < n → envCoeff N r x α = 0) ∧
      ∀ α : Fin r.val →₀ ℕ, N.factorialGenerator n ∣ envCoeff N r x α := by
  let cE' := (algebraMap (MvPolynomial (Fin r.val) A)
    (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
    (algebraMap A (MvPolynomial (Fin r.val) A))
  have hlevel : factorialLevel N r n =
      Ideal.span {cE' (N.factorialGenerator n)} * completedOrder N r n := by
    rw [factorialLevel, factorialIdeal_eq_span N n, Ideal.map_span, Set.image_singleton]
  constructor
  · intro hx
    rw [hlevel] at hx
    refine Submodule.mul_induction_on' ?_ ?_ hx
    · intro u hu w hw
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hu
      have hzw : z * w ∈ completedOrder N r n := Ideal.mul_mem_left _ z hw
      rw [mul_assoc]
      refine ⟨fun α hα => ?_, fun α => ?_⟩
      · rw [envCoeff_cE_mul, (mem_completedOrder_iff N r n _).mp hzw α hα, mul_zero]
      · rw [envCoeff_cE_mul]
        exact dvd_mul_right _ _
    · intro z₁ z₂ _ _ h₁ h₂
      exact ⟨fun α hα => by rw [envCoeff_add, h₁.1 α hα, h₂.1 α hα, add_zero],
        fun α => by rw [envCoeff_add]; exact dvd_add (h₁.2 α) (h₂.2 α)⟩
  · rintro ⟨hdeg, hdvd⟩
    choose q hq using hdvd
    have hnull : ∀ b : ℕ, {α : Fin r.val →₀ ℕ | q α ∉ G.I ^ b}.Finite := by
      intro b
      refine (envCoeff_finite_mod N r x b).subset fun α hα hmem => ?_
      apply hα
      rw [hq α] at hmem
      exact (factorialGenerator_mul_mem_I_pow_iff N n b (q α)).mp hmem
    obtain ⟨w, hw⟩ := envCoeff_exists_of_null N r q hnull
    have hw_ord : w ∈ completedOrder N r n := by
      rw [mem_completedOrder_iff]
      intro α hα
      rw [hw α]
      have h0 := hdeg α hα
      rw [hq α] at h0
      exact factorialGenerator_isLeftRegular N n (by simpa only [mul_zero] using h0)
    have hxw : x = cE' (N.factorialGenerator n) * w := by
      apply envCoeff_inj N r
      intro α
      rw [envCoeff_cE_mul, hw α, hq α]
    rw [hlevel, hxw]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hw_ord

private theorem cE_reg_on_factorialLevel_quotient {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (r : ℕ+) (n : ℕ) {h : A}
    (hreg : IsLeftRegular h) (hspan : G.I = Ideal.span {h})
    {x : N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G))}
    (hx : ((algebraMap (MvPolynomial (Fin r.val) A)
        (N.envelope (lambdaAlgebra N r) (RingHom.ker (augmentation r G)))).comp
        (algebraMap A (MvPolynomial (Fin r.val) A))) h * x ∈ factorialLevel N r n) :
    x ∈ factorialLevel N r n := by
  rw [mem_factorialLevel_iff] at hx ⊢
  refine ⟨fun α hα => ?_, fun α => ?_⟩
  · have h0 := hx.1 α hα
    rw [envCoeff_cE_mul] at h0
    exact hreg (by simpa only [mul_zero] using h0)
  · obtain ⟨t, ht⟩ := hx.2 α
    rw [envCoeff_cE_mul] at ht
    have htI : t ∈ G.I := by
      have h1 : N.factorialGenerator n * t ∈ G.I ^ 1 := by
        rw [pow_one, ← ht, hspan, Ideal.mem_span_singleton]
        exact ⟨envCoeff N r x α, rfl⟩
      simpa only [pow_one] using (factorialGenerator_mul_mem_I_pow_iff N n 1 t).mp h1
    rw [hspan, Ideal.mem_span_singleton] at htI
    obtain ⟨t', rfl⟩ := htI
    refine ⟨t', hreg ?_⟩
    calc h * envCoeff N r x α = N.factorialGenerator n * (h * t') := ht
      _ = h * (N.factorialGenerator n * t') := by ring

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The canonical reduction to the PD envelope
is characterized by its polynomial structure map. -/
theorem reduction_exists : ∃! ρ : E →+* D, ρ.comp (algebraMap P E) = ρP := by
  refine ⟨envToD N r, envToD_comp_algebraMap N r, fun ρ hρ => ?_⟩
  have hker : G.I.map cE ≤ RingHom.ker ρ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change ρ (algebraMap P E (MvPolynomial.C a)) = 0
    have h1 := RingHom.congr_fun hρ (MvPolynomial.C a)
    change ρ (algebraMap P E (MvPolynomial.C a)) =
      (pdEnvelope r G).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.C a)) at h1
    rw [h1, MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    exact map_zero (pdEnvelope r G).algebraMap.toRingHom
  have hF : ∀ y : F, ρ (N.toEnvelope L K y) = envToD N r (N.toEnvelope L K y) := by
    intro y
    rw [eq_sum_fracGen N r y, map_sum (N.toEnvelope L K), map_sum ρ, map_sum (envToD N r)]
    apply Finset.sum_congr rfl
    intro α _
    rw [map_mul, map_mul, map_mul, toEnvelope_cF]
    have hc : ρ (algebraMap P E (MvPolynomial.C (fracCoord N r y α))) =
        envToD N r (algebraMap P E (MvPolynomial.C (fracCoord N r y α))) := by
      have h1 := RingHom.congr_fun hρ (MvPolynomial.C (fracCoord N r y α))
      have h2 := RingHom.congr_fun (envToD_comp_algebraMap N r) (MvPolynomial.C (fracCoord N r y α))
      exact h1.trans h2.symm
    rw [hc]
    congr 1
    let g := multiFacGen N r α
    have hmulF : cF N r g * fracGen N r α = algebraMap P F (MvPolynomial.monomial α 1) :=
      cF_multiFacGen_mul_fracGen N r α
    have hmulE : algebraMap P E (MvPolynomial.C g) * N.toEnvelope L K (fracGen N r α) =
        algebraMap P E (MvPolynomial.monomial α 1) := by
      rw [← toEnvelope_cF, ← map_mul, hmulF]
      exact AlgHom.commutes (N.toEnvelope L K) _
    have hmk : Ideal.Quotient.mk G.I g = ((∏ i : Fin r.val, (α i).factorial : ℕ) : A₀) := by
      dsimp only [g, multiFacGen]
      rw [map_prod, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      exact mk_factorialGenerator N (α i)
    have hρg : ρ (algebraMap P E (MvPolynomial.C g)) =
        ((∏ i : Fin r.val, (α i).factorial : ℕ) : D) := by
      have h1 := RingHom.congr_fun hρ (MvPolynomial.C g)
      change ρ (algebraMap P E (MvPolynomial.C g)) =
        (pdEnvelope r G).algebraMap.toRingHom
          (MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.C g)) at h1
      rw [h1, MvPolynomial.map_C, hmk, map_natCast]
      exact map_natCast (pdEnvelope r G).algebraMap.toRingHom _
    have hρg' : envToD N r (algebraMap P E (MvPolynomial.C g)) =
        ((∏ i : Fin r.val, (α i).factorial : ℕ) : D) := by
      have h1 := RingHom.congr_fun (envToD_comp_algebraMap N r) (MvPolynomial.C g)
      change envToD N r (algebraMap P E (MvPolynomial.C g)) =
        (pdEnvelope r G).algebraMap.toRingHom
          (MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.C g)) at h1
      rw [h1, MvPolynomial.map_C, hmk, map_natCast]
      exact map_natCast (pdEnvelope r G).algebraMap.toRingHom _
    have heq_mul : ((∏ i : Fin r.val, (α i).factorial : ℕ) : D) *
        ρ (N.toEnvelope L K (fracGen N r α)) =
        ((∏ i : Fin r.val, (α i).factorial : ℕ) : D) *
        envToD N r (N.toEnvelope L K (fracGen N r α)) :=
      calc ((∏ i : Fin r.val, (α i).factorial : ℕ) : D) * ρ (N.toEnvelope L K (fracGen N r α))
          = ρ (algebraMap P E (MvPolynomial.C g)) * ρ (N.toEnvelope L K (fracGen N r α)) := by
            rw [hρg]
        _ = ρ (algebraMap P E (MvPolynomial.monomial α 1)) := by rw [← map_mul, hmulE]
        _ = envToD N r (algebraMap P E (MvPolynomial.monomial α 1)) :=
            (RingHom.congr_fun hρ _).trans (RingHom.congr_fun (envToD_comp_algebraMap N r) _).symm
        _ = envToD N r (algebraMap P E (MvPolynomial.C g)) *
              envToD N r (N.toEnvelope L K (fracGen N r α)) := by rw [← map_mul, hmulE]
        _ = ((∏ i : Fin r.val, (α i).factorial : ℕ) : D) *
              envToD N r (N.toEnvelope L K (fracGen N r α)) := by rw [hρg']
    apply (pdEnvelopeEquiv r G).symm.injective
    apply (PDPoly.basis A₀ r.val).repr.injective
    ext β
    have hm : (∏ i : Fin r.val, (α i).factorial) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
    apply isLeftRegular_natCast_quot N hm
    have hmap := congrArg
      (fun d => (PDPoly.basis A₀ r.val).repr ((pdEnvelopeEquiv r G).symm d) β) heq_mul
    have hsm : ∀ y : PDPoly A₀ r.val,
        ((∏ i : Fin r.val, (α i).factorial : ℕ) : PDPoly A₀ r.val) * y =
        ((∏ i : Fin r.val, (α i).factorial : ℕ) : A₀) • y := fun y => by
      rw [Algebra.smul_def, map_natCast]
    rw [map_mul, map_natCast, hsm, map_mul, map_natCast, hsm,
      map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul] at hmap
    exact hmap
  ext x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (envEvalOne N r x)
  have hdiff : x - N.toEnvelope L K y ∈ G.I.map cE := by
    rw [← ker_envEvalOne N r, RingHom.mem_ker, map_sub, envEvalOne_toEnvelope, ← hy, sub_self]
  have h1 : ρ x = ρ (N.toEnvelope L K y) := by
    have h0 : ρ (x - N.toEnvelope L K y) = 0 := hker hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have h2 : envToD N r x = envToD N r (N.toEnvelope L K y) := by
    have h0 : envToD N r (x - N.toEnvelope L K y) = 0 := by
      rw [← RingHom.mem_ker, ker_envToD N r]
      exact hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [h1, h2, hF y]

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The common reduction map for all orders. -/
@[expose] def reduction : E →+* D := (reduction_exists N r).exists.choose

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Reduction is a ring isomorphism on the
special fibre, over the reduced polynomial ring via its specified map. -/
theorem reduction_specialFibre :
    ∃ e : (E ⧸ G.I.map cE) ≃+* D,
      e.toRingHom.comp (Ideal.Quotient.mk _) = reduction N r ∧
      (reduction N r).comp (algebraMap P E) = ρP := by
  have hred : reduction N r = envToD N r :=
    (reduction_exists N r).unique (reduction_exists N r).exists.choose_spec
      (envToD_comp_algebraMap N r)
  let e1 : (E ⧸ G.I.map cE) ≃+* (E ⧸ RingHom.ker (envToD N r)) :=
    Ideal.quotEquivOfEq (ker_envToD N r).symm
  let e2 : (E ⧸ RingHom.ker (envToD N r)) ≃+* D :=
    RingHom.quotientKerEquivOfSurjective (envToD_surjective N r)
  refine ⟨e1.trans e2, ?_, hred ▸ envToD_comp_algebraMap N r⟩
  ext x
  rw [hred]
  rfl

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The reduced image of every level is precisely
the factorial PD ideal. All levels use the same ring map to D. -/
theorem reduction_level_image (n : ℕ) :
    (factorialLevel N r n).map (reduction N r) = Jfac n := by
  have hred : reduction N r = envToD N r :=
    (reduction_exists N r).unique (reduction_exists N r).exists.choose_spec
      (envToD_comp_algebraMap N r)
  rw [hred, envToD, ← Ideal.map_map, ← pdEnvelopeEquiv_map_pdSystem r G n]
  congr 1
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_pdPoly_pdSystem_iff]
    rw [mem_factorialLevel_iff] at hx
    refine ⟨fun α hα => ?_, fun α => ?_⟩
    · rw [envToPDPoly_repr, hx.1 α hα, map_zero]
    · rw [envToPDPoly_repr]
      obtain ⟨q, hq⟩ := hx.2 α
      rw [hq, map_mul, mk_factorialGenerator N n]
      exact dvd_mul_right _ _
  · intro z hz
    rw [mem_pdPoly_pdSystem_iff] at hz
    obtain ⟨hdeg, hdvd⟩ := hz
    classical
    choose q hq using hdvd
    choose a ha using fun α => Ideal.Quotient.mk_surjective (q α)
    let S := ((PDPoly.basis A₀ r.val).repr z).support
    let y : F := ∑ α ∈ S, cF N r (a α) * fracGen N r α
    let x : E := cE (N.factorialGenerator n) * N.toEnvelope L K y
    have hy_coord : ∀ α, fracCoord N r y α = if α ∈ S then a α else 0 := by
      intro α
      dsimp only [y]
      rw [fracCoord_sum]
      by_cases hα : α ∈ S
      · simp only [hα, ↓reduceIte]
        rw [Finset.sum_eq_single α]
        · rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [↓reduceIte, mul_one]
        · intro β _ hβα
          rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [hβα, ↓reduceIte, mul_zero]
        · intro hnot; exact absurd hα hnot
      · simp only [hα, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro β hβ
        have hne : β ≠ α := fun heq => hα (heq ▸ hβ)
        rw [fracCoord_cF_mul, fracCoord_fracGen]; simp only [hne, ↓reduceIte, mul_zero]
    have hx_mem : x ∈ factorialLevel N r n := by
      rw [mem_factorialLevel_iff]
      refine ⟨fun α hα => ?_, fun α => ?_⟩
      · dsimp only [x]
        rw [envCoeff_cE_mul, envCoeff_toEnvelope, hy_coord]
        have hnot : α ∉ S := fun hmem =>
          (Finsupp.mem_support_iff.mp hmem) (hdeg α hα)
        simp only [hnot, ↓reduceIte, mul_zero]
      · dsimp only [x]
        rw [envCoeff_cE_mul, envCoeff_toEnvelope]
        exact dvd_mul_right _ _
    have hxz : envToPDPoly N r x = z := by
      apply (PDPoly.basis A₀ r.val).repr.injective
      ext α
      rw [envToPDPoly_repr]
      dsimp only [x]
      rw [envCoeff_cE_mul, envCoeff_toEnvelope, hy_coord, map_mul,
        mk_factorialGenerator N n]
      by_cases hα : α ∈ S
      · simp only [hα, ↓reduceIte, ha α, ← hq α]
      · simp only [hα, ↓reduceIte, map_zero, mul_zero]
        exact (Finsupp.notMem_support_iff.mp hα).symm
    rw [← hxz]
    exact Ideal.mem_map_of_mem _ hx_mem

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. The reduced inclusion at each level is
injective. Its kernel before reduction is exactly I times that level. -/
theorem reduction_level_kernel (n : ℕ) :
    factorialLevel N r n ⊓ RingHom.ker (reduction N r) =
      (G.I.map cE) * factorialLevel N r n := by
  have hred : reduction N r = envToD N r :=
    (reduction_exists N r).unique (reduction_exists N r).exists.choose_spec
      (envToD_comp_algebraMap N r)
  rw [hred, ker_envToD N r]
  apply le_antisymm
  · rintro x ⟨hxH, hxI⟩
    rcases N.principal with hbot | ⟨h, hreg, hspan⟩
    · have hx0 : x = 0 := by
        have hmap_bot : G.I.map cE = ⊥ := by
          rw [← Ideal.map_bot (f := cE)]
          exact congrArg (Ideal.map cE) hbot
        exact Ideal.mem_bot.mp (hmap_bot ▸ hxI)
      rw [hx0]
      exact Ideal.zero_mem _
    · have hxI' : x ∈ Ideal.span {cE h} := by
        have hmap_span : G.I.map cE = Ideal.span {cE h} := by
          rw [← Set.image_singleton, ← Ideal.map_span]
          exact congrArg (Ideal.map cE) hspan
        exact hmap_span ▸ hxI
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hxI'
      have hw : w ∈ factorialLevel N r n :=
        cE_reg_on_factorialLevel_quotient N r n hreg hspan hxH
      exact Ideal.mul_mem_mul
        (Ideal.mem_map_of_mem cE (by rw [hspan]; exact Ideal.subset_span rfl)) hw
  · exact le_inf Ideal.mul_le_right Ideal.mul_le_left

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Test the canonical comparison from derived
to ordinary extension of scalars at the given module in degree zero. Its
naturality applies to each inclusion of ideals and each quotient map. -/
@[expose] def reductionDiscrete (G : GlobalPrism A) (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)).comparison.app
    ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)))

section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

private theorem reductionDiscrete_of_regular {A : Type u} [CommRing A]
    {G : GlobalPrism A} (N : Normalization G)
    (M : Type u) [AddCommGroup M] [Module A M]
    (hreg_M : ∀ h : A, IsLeftRegular h → G.I = Ideal.span {h} →
      Function.Injective (fun m : M => h • m)) :
    reductionDiscrete G M := by
  unfold reductionDiscrete
  let φ : A →+* A ⧸ G.I := Ideal.Quotient.mk G.I
  let Mcat : ModuleCat.{u} A := ModuleCat.of A M
  let Acat : ModuleCat.{u} A := ModuleCat.of A A
  let Bcat : ModuleCat.{u} A :=
    (ModuleCat.restrictScalars φ).obj (ModuleCat.of (A ⧸ G.I) (A ⧸ G.I))
  have hTor' : ∀ n : ℕ, 0 < n →
      IsZero (((Tor' (ModuleCat.{u} A) n).obj Bcat).obj Mcat) := by
    rcases N.principal with hbot | ⟨h, hreg, hspan⟩
    · intro n hn
      cases n with
      | zero => exact absurd hn (lt_irrefl 0)
      | succ k =>
        let gLin : A →ₗ[A] Bcat :=
          { toFun := φ
            map_add' := map_add φ
            map_smul' := fun a b => by
              change φ (a * b) = φ a * φ b
              exact map_mul φ a b }
        have hbij : Function.Bijective gLin :=
          ⟨(RingHom.injective_iff_ker_eq_bot φ).mpr (by rw [Ideal.mk_ker, hbot]),
           Ideal.Quotient.mk_surjective⟩
        let eAB : Acat ≅ Bcat := (LinearEquiv.ofBijective gLin hbij).toModuleIso
        have hA : IsZero (((Tor' (ModuleCat.{u} A) (k + 1)).obj Acat).obj Mcat) :=
          isZero_Tor'_succ_of_projective (ModuleCat.{u} A) Acat Mcat k
        exact IsZero.of_iso hA (((Tor' (ModuleCat.{u} A) (k + 1)).mapIso eAB.symm).app Mcat)
    · let fLin : A →ₗ[A] A := LinearMap.mulLeft A h
      let gLin : A →ₗ[A] Bcat :=
        { toFun := φ
          map_add' := map_add φ
          map_smul' := fun a b => by
            change φ (a * b) = φ a * φ b
            exact map_mul φ a b }
      have hexact : Function.Exact fLin gLin := by
        intro x
        change φ x = 0 ↔ ∃ y : A, h * y = x
        rw [Ideal.Quotient.eq_zero_iff_mem, hspan, Ideal.mem_span_singleton]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
      let S : ShortComplex (ModuleCat.{u} A) :=
        ShortComplex.mk (ModuleCat.ofHom fLin) (ModuleCat.ofHom gLin) (by
          ext
          change φ (h * 1) = 0
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, hspan]
          exact Ideal.subset_span rfl)
      have hS : S.ShortExact :=
        ModuleCat.shortComplex_shortExact S hexact hreg Ideal.Quotient.mk_surjective
      intro n hn
      cases n with
      | zero => exact absurd hn (lt_irrefl 0)
      | succ n =>
        cases n with
        | zero =>
          have hT1A : IsZero (((Tor' (ModuleCat.{u} A) 1).obj Acat).obj Mcat) :=
            isZero_Tor'_succ_of_projective (ModuleCat.{u} A) Acat Mcat 0
          have : Mono (Stacks.Tor.Tor'δFirstZero hS Mcat) :=
            Stacks.Tor.mono_Tor'δFirstZero hS Mcat hT1A
          have hzero : Stacks.Tor.Tor'δFirstZero hS Mcat ≫ (S.f ▷ Mcat) = 0 :=
            (Stacks.Tor.Tor'_composableArrows_exact_first_zero hS Mcat).toIsComplex.zero 2
          have hcompat : ∀ t : A ⊗[A] M,
              TensorProduct.lid A M ((S.f ▷ Mcat).hom t) = h • TensorProduct.lid A M t := by
            intro t
            induction t using TensorProduct.inductionOn with
            | tmul a m =>
              change TensorProduct.lid A M ((h * a) ⊗ₜ[A] m) = h • (a • m)
              rw [TensorProduct.lid_tmul, mul_smul]
            | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, smul_add]
          have hinj : Function.Injective (S.f ▷ Mcat).hom := by
            intro t₁ t₂ ht
            apply (TensorProduct.lid A M).injective
            apply hreg_M h hreg hspan
            dsimp only
            rw [← hcompat t₁, ← hcompat t₂, ht]
          have : Mono (S.f ▷ Mcat) := (ModuleCat.mono_iff_injective (S.f ▷ Mcat)).mpr hinj
          have hδ0 : Stacks.Tor.Tor'δFirstZero hS Mcat = 0 :=
            (cancel_mono (S.f ▷ Mcat)).mp (by rw [hzero, Limits.zero_comp])
          exact (IsZero.iff_id_eq_zero _).mpr
            ((cancel_mono (Stacks.Tor.Tor'δFirstZero hS Mcat)).mp
              (by rw [Category.id_comp, hδ0, Limits.zero_comp]))
        | succ k =>
          have h1 : IsZero (((Tor' (ModuleCat.{u} A) (k + 2)).obj Acat).obj Mcat) :=
            isZero_Tor'_succ_of_projective (ModuleCat.{u} A) Acat Mcat (k + 1)
          have h2 : IsZero (((Tor' (ModuleCat.{u} A) (k + 1)).obj Acat).obj Mcat) :=
            isZero_Tor'_succ_of_projective (ModuleCat.{u} A) Acat Mcat k
          have hex := (Stacks.Tor.Tor'_composableArrows_exact_first hS Mcat (k + 1)).exact' 1 2 3
          have : Mono (Stacks.Tor.Tor'δFirst hS Mcat (k + 1)) := hex.mono_g (h1.eq_of_src _ _)
          have h0 : Stacks.Tor.Tor'δFirst hS Mcat (k + 1) = 0 := h2.eq_of_tgt _ _
          exact (IsZero.iff_id_eq_zero _).mpr
            ((cancel_mono (Stacks.Tor.Tor'δFirst hS Mcat (k + 1))).mp
              (by rw [Category.id_comp, h0, Limits.zero_comp]))
  have hTor : ∀ n : ℕ, 0 < n →
      IsZero (((Tor (ModuleCat.{u} A) n).obj Bcat).obj Mcat) := fun n hn =>
    IsZero.of_iso (hTor' n hn) (((Tor_iso_Tor' A n).app Bcat).app Mcat)
  let PR := projectiveResolution Mcat
  let Ext := ModuleCat.extendScalars.{u, u, u} φ
  have : Ext.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).isLeftAdjoint
  have hπ₀ : QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.down ℕ)).map PR.π) := by
    have h0 : QuasiIso (((tensorLeft Bcat).mapHomologicalComplex (ComplexShape.down ℕ)).map PR.π) :=
      RingTheory.TorIndependence.quasiIso_tensor_map_projectiveResolution_of_isZero_Tor
        Bcat Mcat PR hTor
    let extIso : Ext ⋙ ModuleCat.restrictScalars φ ≅ tensorLeft Bcat :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
    have hq_iso {F₁ F₂ : HomologicalComplex (ModuleCat.{u} A) (ComplexShape.down ℕ) ⥤
        HomologicalComplex (ModuleCat.{u} A) (ComplexShape.down ℕ)}
        (e : F₁ ≅ F₂) {X Y} (f : X ⟶ Y) (hf : QuasiIso (F₂.map f)) :
        QuasiIso (F₁.map f) :=
      (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality f).symm)).2 hf
    have h1 : QuasiIso (((Ext ⋙ ModuleCat.restrictScalars φ).mapHomologicalComplex
        (ComplexShape.down ℕ)).map PR.π) :=
      hq_iso (NatIso.mapHomologicalComplex extIso (ComplexShape.down ℕ)) PR.π h0
    have h2 : QuasiIso (((ModuleCat.restrictScalars φ).mapHomologicalComplex
        (ComplexShape.down ℕ)).map ((Ext.mapHomologicalComplex (ComplexShape.down ℕ)).map PR.π)) :=
      hq_iso (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.down ℕ)) PR.π h1
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (ModuleCat.restrictScalars φ)).1 h2
  let PC : CochainComplex (ModuleCat.{u} A) ℤ :=
    PR.complex.extend ComplexShape.embeddingDownNat
  let TC : CochainComplex (ModuleCat.{u} A) ℤ :=
    (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj Mcat
  let q : PC ⟶ TC :=
    HomologicalComplex.extendMap PR.π ComplexShape.embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat Mcat 0 0 (by simp)).hom
  have : QuasiIso q := by
    have : QuasiIso (HomologicalComplex.extendMap PR.π ComplexShape.embeddingDownNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2 PR.quasiIso
    exact quasiIso_comp _ _
  have hPC : CochainComplex.KFlat.{u, u} PC := by
    have : ∀ n, Module.Flat A (PC.X n) := fun n => by
      have : Projective (PC.X n) := by
        by_cases hn : ∃ m, ComplexShape.embeddingDownNat.f m = n
        · obtain ⟨m, hm⟩ := hn
          exact Projective.of_iso
            (PR.complex.extendXIso ComplexShape.embeddingDownNat hm).symm (PR.projective m)
        · exact (PR.complex.isZero_extend_X ComplexShape.embeddingDownNat n
            (by simpa using hn)).projective
      have : Module.Projective A (PC.X n) := ModuleCat.projective_of_module_projective _
      exact Module.Flat.of_projective
    exact CochainComplex.KFlat.kFlat_of_flat PC 0
  have hExtq : QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map q) := by
    have : QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap PR.π ComplexShape.embeddingDownNat)) :=
      (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk
          (HomologicalComplex.mapHomologicalComplexExtendIso Ext PR.complex
            ComplexShape.embeddingDownNat).symm
          (HomologicalComplex.mapHomologicalComplexExtendIso Ext _
            ComplexShape.embeddingDownNat).symm
          (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality Ext _ PR.π
            ComplexShape.embeddingDownNat).symm)).2
        ((HomologicalComplex.quasiIso_extendMap_iff _ _).2 hπ₀)
    change QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.up ℤ)).map q)
    dsimp only [q]
    rw [Functor.map_comp]
    infer_instance
  let DE := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} φ
  have : IsIso (DE.comparison.app PC) := DE.comparison_isIso_of_kFlat PC hPC
  have : IsIso ((DerivedCategory.Q ⋙ DE.functor).map q) := by
    dsimp only [Functor.comp_map]
    infer_instance
  have : IsIso ((CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral.{u, 0, u}
      φ).map q) := by
    change IsIso (DerivedCategory.Q.map ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map q))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hExtq
  have hRHS : IsIso (DE.comparison.app PC ≫
      (CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral.{u, 0, u} φ).map q) :=
    inferInstance
  rw [← DE.comparison.naturality q] at hRHS
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ DE.functor).map q) _

end

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Derived reduction of E is its ordinary
algebraic special fibre in degree zero. -/
theorem derived_envelope :
    letI := RingHom.toAlgebra cE
    reductionDiscrete G E := by
  let _ := RingHom.toAlgebra cE
  refine reductionDiscrete_of_regular N E fun h hreg _ x y hxy => ?_
  apply envCoeff_inj N r
  intro α
  have hxy' : cE h * x = cE h * y := hxy
  have h1 : h * envCoeff N r x α = h * envCoeff N r y α := by
    rw [← envCoeff_cE_mul N r h x α, ← envCoeff_cE_mul N r h y α, hxy']
  exact hreg h1

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Each ideal has discrete derived reduction.
Together with its image and kernel this identifies the reduced arrow with
the inclusion of the factorial PD ideal. -/
theorem derived_level (n : ℕ) :
    letI := RingHom.toAlgebra cE
    reductionDiscrete G (factorialLevel N r n) := by
  let _ := RingHom.toAlgebra cE
  refine reductionDiscrete_of_regular N (factorialLevel N r n) fun h hreg _ x y hxy => ?_
  apply Subtype.ext
  apply envCoeff_inj N r
  intro α
  have hxy' : cE h * x.val = cE h * y.val := congrArg Subtype.val hxy
  have h1 : h * envCoeff N r x.val α = h * envCoeff N r y.val α := by
    rw [← envCoeff_cE_mul N r h x.val α, ← envCoeff_cE_mul N r h y.val α, hxy']
  exact hreg h1

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. On the ordinary tensor products computing
derived reduction, a single polynomial-algebra isomorphism identifies all
level inclusions. The second square is the transition from n+1 to n. -/
theorem filtered_reduction :
    letI := RingHom.toAlgebra cE
    letI : Algebra A₀ D := RingHom.toAlgebra ((pdEnvelope r G).structureMap.toRingHom : A₀ →+* D)
    letI : Algebra P₀ D := RingHom.toAlgebra ((pdEnvelope r G).algebraMap.toRingHom : P₀ →+* D)
    letI := (MvPolynomial.eval₂Hom (algebraMap A₀ (A₀ ⊗[A] E)) fun i : Fin r.val =>
      (1 : A₀) ⊗ₜ[A] (algebraMap P E (MvPolynomial.X i))).toAlgebra
    let H := factorialLevel N r
    let J := pdSystem (pdEnvelope r G).object.dividedPowers
    ∃ (e : (A₀ ⊗[A] E) ≃ₐ[P₀] D) (levels : ∀ n : ℕ, (A₀ ⊗[A] (H n)) ≃ₗ[A₀] (J.level n)),
      (∀ x : E, e ((1 : A₀) ⊗ₜ[A] x) = reduction N r x) ∧
      (∀ n (x : A₀ ⊗[A] (H n)),
        e (((H n).subtype.restrictScalars A).lTensor A₀ x) = (levels n x).val) ∧
      ∀ n (x : A₀ ⊗[A] (H (n+1))),
        let inc := Submodule.inclusion (factorialLevel_antitone N r (Nat.le_succ n))
        levels n ((inc.restrictScalars A).lTensor A₀ x) =
          Submodule.inclusion (J.anti (Nat.le_succ n)) (levels (n+1) x) := by
  let _ : Algebra A E := RingHom.toAlgebra cE
  let _ : Algebra A₀ D := RingHom.toAlgebra ((pdEnvelope r G).structureMap.toRingHom : A₀ →+* D)
  let _ : Algebra P₀ D := RingHom.toAlgebra ((pdEnvelope r G).algebraMap.toRingHom : P₀ →+* D)
  let _ : Algebra P₀ (A₀ ⊗[A] E) :=
    (MvPolynomial.eval₂Hom (algebraMap A₀ (A₀ ⊗[A] E)) fun i : Fin r.val =>
      (1 : A₀) ⊗ₜ[A] (algebraMap P E (MvPolynomial.X i))).toAlgebra
  let _ : Algebra A D :=
    RingHom.toAlgebra ((pdEnvelope r G).structureMap.toRingHom.comp (Ideal.Quotient.mk G.I))
  have hred_cE : ∀ a : A, reduction N r (cE a) =
      (pdEnvelope r G).structureMap.toRingHom (Ideal.Quotient.mk G.I a) := by
    intro a
    have h1 := RingHom.congr_fun (reduction_specialFibre N r).choose_spec.2 (MvPolynomial.C a)
    change reduction N r (algebraMap P E (MvPolynomial.C a)) =
      (pdEnvelope r G).algebraMap.toRingHom
        (MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.C a)) at h1
    change reduction N r (algebraMap P E (MvPolynomial.C a)) = _
    rw [h1, MvPolynomial.map_C]
    exact (RingHom.congr_fun (pdEnvelope r G).algebraMap_comp (Ideal.Quotient.mk G.I a))
  have hred_algA : ∀ a : A, reduction N r (algebraMap A E a) = algebraMap A D a := hred_cE
  let redAlg : E →ₐ[A] D :=
    { toRingHom := reduction N r
      commutes' := hred_algA }
  let incA0 : A₀ →ₐ[A] D :=
    { toRingHom := (pdEnvelope r G).structureMap.toRingHom
      commutes' := fun _ => rfl }
  let φ : (A₀ ⊗[A] E) →ₐ[A] D := Algebra.TensorProduct.lift incA0 redAlg (fun _ _ => mul_comm _ _)
  have hφ_tmul : ∀ (a₀ : A₀) (x : E), φ (a₀ ⊗ₜ[A] x) =
      (pdEnvelope r G).structureMap.toRingHom a₀ * reduction N r x := fun a₀ x =>
    Algebra.TensorProduct.lift_tmul incA0 redAlg _ a₀ x
  have hφ_one : ∀ x : E, φ ((1 : A₀) ⊗ₜ[A] x) = reduction N r x := fun x => by
    rw [hφ_tmul]
    change (pdEnvelope r G).structureMap.toRingHom (1 : Crystalline.botDPRing A₀) *
      reduction N r x = _
    rw [map_one, one_mul]
  have hφ_P0 : ∀ p : P₀, φ (algebraMap P₀ (A₀ ⊗[A] E) p) = algebraMap P₀ D p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a₀ =>
      change φ (MvPolynomial.eval₂Hom (algebraMap A₀ (A₀ ⊗[A] E)) _ (MvPolynomial.C a₀)) =
        (pdEnvelope r G).algebraMap.toRingHom (MvPolynomial.C a₀)
      rw [MvPolynomial.eval₂Hom_C, Algebra.TensorProduct.algebraMap_apply, hφ_tmul, map_one,
        mul_one]
      exact (RingHom.congr_fun (pdEnvelope r G).algebraMap_comp a₀).symm
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      change φ (MvPolynomial.eval₂Hom (algebraMap A₀ (A₀ ⊗[A] E)) _ (MvPolynomial.X i)) =
        (pdEnvelope r G).algebraMap.toRingHom (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X', hφ_one]
      have hX := RingHom.congr_fun (reduction_specialFibre N r).choose_spec.2 (MvPolynomial.X i)
      change reduction N r (algebraMap P E (MvPolynomial.X i)) =
        (pdEnvelope r G).algebraMap.toRingHom
          (MvPolynomial.map (Ideal.Quotient.mk G.I) (MvPolynomial.X i)) at hX
      rwa [MvPolynomial.map_X] at hX
  obtain ⟨e₀, he₀_comp, _⟩ := reduction_specialFibre N r
  have hI_ker : G.I.map cE ≤ RingHom.ker (Algebra.TensorProduct.includeRight (R := A) (A := A₀) (B := E)).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    change (1 : A₀) ⊗ₜ[A] (algebraMap A E a) = 0
    rw [← mul_one (algebraMap A E a), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    change Ideal.Quotient.mk G.I a ⊗ₜ[A] (1 : E) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul]
  let ψ : D →+* A₀ ⊗[A] E :=
    (Ideal.Quotient.lift (G.I.map cE)
      (Algebra.TensorProduct.includeRight (R := A) (A := A₀) (B := E)).toRingHom
      (fun _ hx => RingHom.mem_ker.mp (hI_ker hx))).comp e₀.symm.toRingHom
  have hψ_red : ∀ x : E, ψ (reduction N r x) = (1 : A₀) ⊗ₜ[A] x := by
    intro x
    dsimp only [ψ]
    rw [RingHom.comp_apply, ← he₀_comp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
    rfl
  have hleft : Function.LeftInverse ψ φ := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a₀ x =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
      rw [hφ_tmul, ← hred_cE a, ← map_mul, hψ_red]
      change (1 : A₀) ⊗ₜ[A] (algebraMap A E a * x) = Ideal.Quotient.mk G.I a ⊗ₜ[A] x
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : Function.RightInverse ψ φ := by
    intro d
    obtain ⟨q, hq⟩ := e₀.surjective d
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hdx : reduction N r x = d := (RingHom.congr_fun he₀_comp x).symm.trans hq
    rw [← hdx, hψ_red, hφ_one]
  let φP0 : (A₀ ⊗[A] E) →ₐ[P₀] D :=
    { toRingHom := φ.toRingHom
      commutes' := hφ_P0 }
  let e : (A₀ ⊗[A] E) ≃ₐ[P₀] D := AlgEquiv.ofBijective φP0 ⟨hleft.injective, hright.surjective⟩
  -- Now construct levels : ∀ n, (A₀ ⊗[A] H n) ≃ₗ[A₀] (J.level n)
  let H := factorialLevel N r
  let J := pdSystem (pdEnvelope r G).object.dividedPowers
  have htmul_surj : ∀ (M : Type u) [AddCommGroup M] [Module A M] (t : A₀ ⊗[A] M),
      ∃ m : M, t = (1 : A₀) ⊗ₜ[A] m := by
    intro M _ _ t
    induction t using TensorProduct.inductionOn with
    | tmul a₀ m =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
      refine ⟨a • m, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨m₁, rfl⟩ := h₁
      obtain ⟨m₂, rfl⟩ := h₂
      exact ⟨m₁ + m₂, (TensorProduct.tmul_add _ _ _).symm⟩
  have hlin : ∀ n : ℕ, ∃ f : (A₀ ⊗[A] H n) ≃ₗ[A₀] J.level n,
      ∀ x : A₀ ⊗[A] H n, e (((H n).subtype.restrictScalars A).lTensor A₀ x) = (f x).val := by
    intro n
    let g : (A₀ ⊗[A] H n) →ₗ[A₀] D :=
      { toFun := fun x => e (((H n).subtype.restrictScalars A).lTensor A₀ x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun a₀ x => by
          obtain ⟨m, rfl⟩ := htmul_surj (H n) x
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
            LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
          change φ (a₀ ⊗ₜ[A] m.val) = a₀ • φ ((1 : A₀) ⊗ₜ[A] m.val)
          rw [hφ_tmul, hφ_one]
          rfl }
    have hmem : ∀ x, g x ∈ J.level n := by
      intro x
      obtain ⟨m, rfl⟩ := htmul_surj (H n) x
      change e (((H n).subtype.restrictScalars A).lTensor A₀ ((1 : A₀) ⊗ₜ[A] m)) ∈ J.level n
      rw [LinearMap.lTensor_tmul]
      change φ ((1 : A₀) ⊗ₜ[A] m.val) ∈ J.level n
      rw [hφ_one, ← reduction_level_image N r n]
      exact Ideal.mem_map_of_mem _ m.2
    let g' : (A₀ ⊗[A] H n) →ₗ[A₀] J.level n :=
      { toFun := fun x => ⟨g x, hmem x⟩
        map_add' := fun x y => Subtype.ext (g.map_add x y)
        map_smul' := fun a₀ x => Subtype.ext (g.map_smul a₀ x) }
    have hinj : Function.Injective g' := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨m, rfl⟩ := htmul_surj (H n) x
      have hx0 : reduction N r m.val = 0 := by
        have h1 := congrArg Subtype.val hx
        change e (((H n).subtype.restrictScalars A).lTensor A₀ ((1 : A₀) ⊗ₜ[A] m)) = 0 at h1
        rw [LinearMap.lTensor_tmul] at h1
        exact (hφ_one m.val).symm.trans h1
      have hker_m : m.val ∈ H n ⊓ RingHom.ker (reduction N r) := ⟨m.2, hx0⟩
      rw [reduction_level_kernel N r n] at hker_m
      have hzero_of_mem : ∀ z ∈ (G.I.map cE) * H n, ∀ hz : z ∈ H n,
          (1 : A₀) ⊗ₜ[A] (⟨z, hz⟩ : H n) = 0 := by
        intro z hz
        refine Submodule.mul_induction_on' ?_ ?_ hz
        · intro u hu v hv hz'
          have h1 : ∀ u ∈ G.I.map cE, ∀ (v : E) (hv : v ∈ H n) (huv : u * v ∈ H n),
              (1 : A₀) ⊗ₜ[A] (⟨u * v, huv⟩ : H n) = 0 := by
            intro u hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨a, ha, rfl⟩ v hv huv
              have heq : (⟨cE a * v, huv⟩ : H n) = a • (⟨v, hv⟩ : H n) := rfl
              rw [heq, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
              change Ideal.Quotient.mk G.I a ⊗ₜ[A] (⟨v, hv⟩ : H n) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul]
            · intro v _ huv
              have heq : (⟨0 * v, huv⟩ : H n) = 0 := Subtype.ext (zero_mul v)
              rw [heq, TensorProduct.tmul_zero]
            · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂ v hv huv
              have h1' : u₁ * v ∈ H n := (H n).mul_mem_left u₁ hv
              have h2' : u₂ * v ∈ H n := (H n).mul_mem_left u₂ hv
              have heq : (⟨(u₁ + u₂) * v, huv⟩ : H n) = ⟨u₁ * v, h1'⟩ + ⟨u₂ * v, h2'⟩ :=
                Subtype.ext (add_mul u₁ u₂ v)
              rw [heq, TensorProduct.tmul_add, ih₁ v hv h1', ih₂ v hv h2', add_zero]
            · intro r₁ u₁ _ ih₁ v hv huv
              have hv' : r₁ * v ∈ H n := (H n).mul_mem_left r₁ hv
              have huv' : u₁ * (r₁ * v) ∈ H n := by
                have : u₁ * (r₁ * v) = (r₁ • u₁) * v := by simp only [smul_eq_mul]; ring
                rwa [this]
              have heq : (⟨(r₁ • u₁) * v, huv⟩ : H n) = ⟨u₁ * (r₁ * v), huv'⟩ :=
                Subtype.ext (by simp only [smul_eq_mul]; ring)
              rw [heq]
              exact ih₁ (r₁ * v) hv' huv'
          exact h1 u hu v hv hz'
        · intro z₁ hz₁ z₂ hz₂ ih₁ ih₂ hz12
          have h1' : z₁ ∈ H n := Ideal.mul_le_right hz₁
          have h2' : z₂ ∈ H n := Ideal.mul_le_right hz₂
          have heq : (⟨z₁ + z₂, hz12⟩ : H n) = ⟨z₁, h1'⟩ + ⟨z₂, h2'⟩ := rfl
          rw [heq, TensorProduct.tmul_add, ih₁ h1', ih₂ h2', add_zero]
      exact hzero_of_mem m.val hker_m m.2
    have hsurj : Function.Surjective g' := by
      rintro ⟨d, hd⟩
      rw [← reduction_level_image N r n] at hd
      have hex : ∀ d ∈ (H n).map (reduction N r), ∃ m : H n, reduction N r m.val = d := by
        intro d hd
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hd
        · rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
        · exact ⟨0, map_zero _⟩
        · rintro _ _ _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
          exact ⟨m₁ + m₂, map_add (reduction N r) m₁.val m₂.val⟩
        · rintro d₁ _ _ ⟨m, rfl⟩
          obtain ⟨q, hq⟩ := e₀.surjective d₁
          obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hdu : reduction N r u = d₁ := (RingHom.congr_fun he₀_comp u).symm.trans hq
          exact ⟨⟨u * m.val, (H n).mul_mem_left u m.2⟩, by rw [map_mul, hdu]; rfl⟩
      obtain ⟨m, hm⟩ := hex d hd
      refine ⟨(1 : A₀) ⊗ₜ[A] m, Subtype.ext ?_⟩
      change e (((H n).subtype.restrictScalars A).lTensor A₀ ((1 : A₀) ⊗ₜ[A] m)) = d
      rw [LinearMap.lTensor_tmul]
      exact (hφ_one m.val).trans hm
    exact ⟨LinearEquiv.ofBijective g' ⟨hinj, hsurj⟩, fun _ => rfl⟩
  choose levels hlevels using hlin
  refine ⟨e, levels, hφ_one, hlevels, fun n x => ?_⟩
  apply Subtype.ext
  rw [← hlevels n]
  change e (((H n).subtype.restrictScalars A).lTensor A₀
    (((Submodule.inclusion (factorialLevel_antitone N r (Nat.le_succ n))).restrictScalars A).lTensor A₀ x)) =
    (levels (n + 1) x).val
  rw [← hlevels (n + 1)]
  obtain ⟨m, rfl⟩ := htmul_surj (H (n + 1)) x
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  rfl

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. Each quotient has discrete derived reduction. -/
theorem derived_quotient (n : ℕ) :
    letI := RingHom.toAlgebra cE
    reductionDiscrete G (E ⧸ factorialLevel N r n) := by
  let _ := RingHom.toAlgebra cE
  refine reductionDiscrete_of_regular N (E ⧸ factorialLevel N r n) fun h hreg hspan x y hxy => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : h • (Ideal.Quotient.mk (factorialLevel N r n) (a - b)) = 0 := by
    rw [map_sub, smul_sub, sub_eq_zero]
    exact hxy
  have hmem : cE h * (a - b) ∈ factorialLevel N r n :=
    Ideal.Quotient.eq_zero_iff_mem.mp hsub
  have hab : a - b ∈ factorialLevel N r n :=
    cE_reg_on_factorialLevel_quotient N r n hreg hspan hmem
  rw [← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hab

/-- Paper: Complete Theorem II.1.4.2.1, p. 148. On degree zero the quotient isomorphism is
induced by the same reduction as the filtered inclusions. -/
theorem reduction_quotient (n : ℕ) :
    ∃ e : (E ⧸ (G.I.map cE ⊔ factorialLevel N r n)) ≃+* (D ⧸ Jfac n),
      e.toRingHom.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp (reduction N r) := by
  have hred : reduction N r = envToD N r :=
    (reduction_exists N r).unique (reduction_exists N r).exists.choose_spec
      (envToD_comp_algebraMap N r)
  let φ : E →+* D ⧸ Jfac n := (Ideal.Quotient.mk (Jfac n)).comp (reduction N r)
  have hsurj : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp (hred ▸ envToD_surjective N r)
  have hker : RingHom.ker φ = G.I.map cE ⊔ factorialLevel N r n := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        ← reduction_level_image N r n] at hx
      have hex : ∀ d ∈ (factorialLevel N r n).map (reduction N r),
          ∃ y ∈ factorialLevel N r n, reduction N r y = d := by
        intro d hd
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hd
        · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
        · exact ⟨0, Ideal.zero_mem _, map_zero _⟩
        · rintro _ _ _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
          exact ⟨y₁ + y₂, Ideal.add_mem _ hy₁ hy₂, map_add (reduction N r) y₁ y₂⟩
        · rintro d₁ _ _ ⟨y, hy, rfl⟩
          obtain ⟨u, rfl⟩ := (hred ▸ envToD_surjective N r) d₁
          exact ⟨u * y, Ideal.mul_mem_left _ u hy, map_mul (reduction N r) u y⟩
      obtain ⟨y, hy, hyx⟩ := hex _ hx
      have hdiff : x - y ∈ G.I.map cE := by
        rw [← ker_envToD N r, ← hred, RingHom.mem_ker, map_sub, hyx, sub_self]
      have hsum : x = (x - y) + y := (sub_add_cancel x y).symm
      rw [hsum]
      exact Submodule.add_mem_sup hdiff hy
    · refine sup_le ?_ ?_
      · rw [← ker_envToD N r, ← hred]
        intro x hx
        rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
      · intro x hx
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
          ← reduction_level_image N r n]
        exact Ideal.mem_map_of_mem _ hx
  let e1 : (E ⧸ (G.I.map cE ⊔ factorialLevel N r n)) ≃+* (E ⧸ RingHom.ker φ) :=
    Ideal.quotEquivOfEq hker.symm
  let e2 : (E ⧸ RingHom.ker φ) ≃+* (D ⧸ Jfac n) :=
    RingHom.quotientKerEquivOfSurjective hsurj
  refine ⟨e1.trans e2, ?_⟩
  ext x
  rfl

end Toric

section Cyclotomic
local notation "C" => PowerSeries ℤ
local notation "h" => (PowerSeries.X : C)
local notation "q" => (1 + h)
local notation "P₁" => MvPolynomial (Fin (↑(1 : ℕ+) : ℕ)) C

/-- Paper: Complete Lemma II.1.4.1.2 and Theorem II.1.4.2.1, pp. 147, 148. On the cyclotomic line the
order-four generator specializes to 24. The square of the coordinate lies in
level two and has nonzero reduction, while the coordinate itself lies outside. -/
theorem cyclotomic_factorial_witness :
    ∃ (G : GlobalPrism C) (N : Normalization G),
      G.I = Ideal.span {h} ∧ (∀ p, N.d p = QCrys.qInteger q p.val ∧
        ∀ a : C, G.phi p a = PowerSeries.subst (q ^ p.val - 1) a) ∧
      N.factorialGenerator 4 = (1 + q)^2 * (1 + q + q^2) * (1 + q^2) ∧
      PowerSeries.constantCoeff (N.factorialGenerator 4) = 24 ∧
      let K := RingHom.ker (Toric.augmentation 1 G)
      let E := N.envelope (Toric.lambdaAlgebra N 1) K
      let x := algebraMap P₁ E (MvPolynomial.X ⟨0, (1 : ℕ+).property⟩)
      x ^ 2 ∈ Toric.factorialLevel N 1 2 ∧ x ∉ Toric.factorialLevel N 1 2 ∧
        Toric.reduction N 1 (x ^ 2) ≠ 0 := by
  obtain ⟨G, hI, hreg, htf, hbdd, _, hprimes⟩ := cyclotomicGlobalPrism_exists
  have hadams_I : ∀ (n : ℕ) (hn : n ≠ 0), G.I.map (G.special.adamsRingHom hn) ≤ G.I := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst h1
        have hid : G.special.adamsRingHom hn = RingHom.id C := by
          ext a
          rw [G.special.coe_adamsRingHom, PreLambdaStructure.adams_one, AddMonoidHom.id_apply,
            RingHom.id_apply]
        rw [hid, Ideal.map_id]
      · let p : Nat.Primes := ⟨Nat.minFac n, Nat.minFac_prime (by omega)⟩
        have hp_dvd : p.val ∣ n := Nat.minFac_dvd n
        let m : ℕ := n / p.val
        have hpm : p.val * m = n := Nat.mul_div_cancel' hp_dvd
        have hm0 : m ≠ 0 := fun h0 => hn (by rw [← hpm, h0, mul_zero])
        have hmlt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) p.property.one_lt
        have hcomp : G.special.adamsRingHom hn =
            (G.phi p).comp (G.special.adamsRingHom hm0) := by
          ext a
          rw [RingHom.comp_apply, GlobalPrism.phi, G.special.coe_adamsRingHom,
            G.special.coe_adamsRingHom, G.special.coe_adamsRingHom,
            G.special.adams_adams, hpm]
        rw [hcomp, ← Ideal.map_map]
        refine (Ideal.map_mono (ih m hmlt hm0)).trans ?_
        rw [(hprimes p).2.2.1]
        exact Ideal.mul_le_left
  have hq_mk : Ideal.Quotient.mk G.I q = 1 := by
    rw [map_add, map_one,
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hI]; exact Ideal.subset_span rfl), add_zero]
  let N : Normalization G :=
    { bounded := hbdd
      noetherian := inferInstance
      complete := by rw [hI]; exact inferInstance
      principal := Or.inr ⟨h, hreg, hI⟩
      torsionFree := htf
      adams_I := hadams_I
      d := fun p => QCrys.qInteger q p.val
      generates := fun p => (hprimes p).1.symm
      residue := fun p => by rw [QCrys.map_qInteger, hq_mk, QCrys.qInteger_one_left] }
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hidx4 : factorialIndices 4 = {(p2, 0), (p3, 0), (p2, 1)} := by
    ext ⟨⟨p, hp⟩, j⟩
    rw [mem_factorialIndices]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp5, _, hpow⟩
      have hple : p ≤ 4 := by omega
      have hp2 : 2 ≤ p := hp.two_le
      interval_cases p
      · have hj : j < 2 := by
          by_contra hge
          have hle : 2 ^ 3 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        interval_cases j
        · left; rfl
        · right; right; rfl
      · have hj : j = 0 := by
          by_contra hne
          have hle : 3 ^ 2 ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        right; left; exact Prod.ext rfl hj
      · exact absurd hp (by decide)
    · rintro (h4 | h4 | h4)
      · have hp2 : p = 2 := congrArg (fun x => x.1.val) h4
        have hj0 : j = 0 := congrArg Prod.snd h4
        subst hp2 hj0; exact ⟨by omega, by omega, by norm_num⟩
      · have hp3 : p = 3 := congrArg (fun x => x.1.val) h4
        have hj0 : j = 0 := congrArg Prod.snd h4
        subst hp3 hj0; exact ⟨by omega, by omega, by norm_num⟩
      · have hp2 : p = 2 := congrArg (fun x => x.1.val) h4
        have hj1 : j = 1 := congrArg Prod.snd h4
        subst hp2 hj1; exact ⟨by omega, by omega, by norm_num⟩
  have hd20 : N.denom p2 0 = 1 + q := by
    change QCrys.qInteger q 2 = 1 + q
    simp only [QCrys.qInteger_eq_sum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, pow_one]
  have hd30 : N.denom p3 0 = 1 + q + q ^ 2 := by
    change QCrys.qInteger q 3 = 1 + q + q ^ 2
    simp only [QCrys.qInteger_eq_sum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, pow_one]
  have hd21 : N.denom p2 1 = 1 + q ^ 2 := by
    change G.phi p2 (QCrys.qInteger q 2) = 1 + q ^ 2
    have hq2 : QCrys.qInteger q 2 = PowerSeries.C (2 : ℤ) + h := by
      rw [show QCrys.qInteger q 2 = 1 + q from hd20,
        show (2 : ℤ) = 1 + 1 from rfl, map_add, map_one]
      ring
    have hhs : PowerSeries.HasSubst (q ^ 2 - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
          sub_self])
    rw [(hprimes p2).2.1, hq2, PowerSeries.subst_add hhs, PowerSeries.subst_C,
      PowerSeries.subst_X hhs]
    change PowerSeries.C (2 : ℤ) + (q ^ 2 - 1) = 1 + q ^ 2
    rw [show (2 : ℤ) = 1 + 1 from rfl, map_add, map_one]
    ring
  have hfac4 : N.factorialGenerator 4 = (1 + q) ^ 2 * (1 + q + q ^ 2) * (1 + q ^ 2) := by
    rw [Normalization.factorialGenerator, hidx4]
    have hne1 : (p2, (0 : ℕ)) ∉ ({(p3, 0), (p2, 1)} : Finset (Nat.Primes × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h4 | h4)
      · exact absurd (congrArg (fun x => x.1.val) h4) (by decide)
      · exact absurd (congrArg Prod.snd h4) (by decide)
    have hne2 : (p3, (0 : ℕ)) ∉ ({(p2, 1)} : Finset (Nat.Primes × ℕ)) := by
      simp only [Finset.mem_singleton]
      intro h4
      exact absurd (congrArg Prod.snd h4) (by decide)
    rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton]
    change N.denom p2 0 ^ (4 / 2 ^ 1) *
        (N.denom p3 0 ^ (4 / 3 ^ 1) * N.denom p2 1 ^ (4 / 2 ^ 2)) = _
    norm_num only
    rw [hd20, hd30, hd21, pow_one, pow_one, mul_assoc]
  have hconst4 : PowerSeries.constantCoeff (N.factorialGenerator 4) = 24 := by
    rw [hfac4]
    simp only [map_mul, map_pow, map_add, map_one, PowerSeries.constantCoeff_X]
    norm_num
  let i0 : Fin (↑(1 : ℕ+) : ℕ) := ⟨0, (1 : ℕ+).property⟩
  let K := RingHom.ker (Toric.augmentation 1 G)
  let L := Toric.lambdaAlgebra N 1
  let F := N.fractions L K
  let E := N.envelope L K
  let x : E := algebraMap P₁ E (MvPolynomial.X i0)
  let α1 : Fin (↑(1 : ℕ+) : ℕ) →₀ ℕ := Finsupp.single i0 1
  let α2 : Fin (↑(1 : ℕ+) : ℕ) →₀ ℕ := Finsupp.single i0 2
  have hfin1 : ∀ j : Fin (↑(1 : ℕ+) : ℕ), j = i0 := fun j =>
    Fin.ext (by
      have hlt : j.val < 1 := j.isLt
      change j.val = 0
      omega)
  have hmf1 : Toric.multiFacGen N 1 α1 = 1 := by
    dsimp only [Toric.multiFacGen]
    rw [Finset.prod_eq_single i0]
    · have hval : α1 i0 = 1 := Finsupp.single_eq_same
      rw [hval, Normalization.factorialGenerator]
      have hempty : factorialIndices 1 = ∅ := by
        ext ⟨⟨p, hp⟩, j⟩
        rw [mem_factorialIndices]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro _ _ hpow
        have : 2 ≤ p ^ (j + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
        omega
      rw [hempty, Finset.prod_empty]
    · intro j _ hj; exact absurd (hfin1 j) hj
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have hmf2 : Toric.multiFacGen N 1 α2 = N.factorialGenerator 2 := by
    dsimp only [Toric.multiFacGen]
    rw [Finset.prod_eq_single i0]
    · have hval : α2 i0 = 2 := Finsupp.single_eq_same
      rw [hval]
    · intro j _ hj; exact absurd (hfin1 j) hj
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have hx_eq : x = N.toEnvelope L K (Toric.fracGen N 1 α1) := by
    have h1 : Toric.cF N 1 (Toric.multiFacGen N 1 α1) * Toric.fracGen N 1 α1 =
        algebraMap P₁ F (MvPolynomial.monomial α1 1) :=
      Toric.cF_multiFacGen_mul_fracGen N 1 α1
    rw [hmf1, map_one, one_mul] at h1
    have hX : (MvPolynomial.X i0 : P₁) = MvPolynomial.monomial α1 1 := rfl
    dsimp only [x]
    rw [hX, ← AlgHom.commutes (N.toEnvelope L K) (MvPolynomial.monomial α1 1), ← h1]
  have hx2_eq : x ^ 2 = ((algebraMap P₁ E).comp (algebraMap C P₁)) (N.factorialGenerator 2) *
      N.toEnvelope L K (Toric.fracGen N 1 α2) := by
    have h2 : Toric.cF N 1 (Toric.multiFacGen N 1 α2) * Toric.fracGen N 1 α2 =
        algebraMap P₁ F (MvPolynomial.monomial α2 1) :=
      Toric.cF_multiFacGen_mul_fracGen N 1 α2
    rw [hmf2] at h2
    have hX2 : (MvPolynomial.X i0 : P₁) ^ 2 = MvPolynomial.monomial α2 1 := by
      change (MvPolynomial.monomial α1 (1 : C)) ^ 2 = MvPolynomial.monomial α2 1
      rw [MvPolynomial.monomial_pow, one_pow]
      dsimp only [α1, α2]
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    dsimp only [x]
    rw [← map_pow, hX2]
    change algebraMap P₁ E (MvPolynomial.monomial α2 1) =
      algebraMap P₁ E (MvPolynomial.C (N.factorialGenerator 2)) *
        N.toEnvelope L K (Toric.fracGen N 1 α2)
    rw [← Toric.toEnvelope_cF, ← map_mul, h2]
    exact (AlgHom.commutes (N.toEnvelope L K) _).symm
  have hcoeff_x2 : ∀ β : Fin (↑(1 : ℕ+) : ℕ) →₀ ℕ,
      Toric.envCoeff N 1 (x ^ 2) β = if α2 = β then N.factorialGenerator 2 else 0 := by
    intro β
    rw [hx2_eq, Toric.envCoeff_cE_mul, Toric.envCoeff_toEnvelope, Toric.fracCoord_fracGen]
    split_ifs <;> simp only [mul_one, mul_zero]
  have hα1_deg : α1.degree = 1 := by
    rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i0]
    · exact Finsupp.single_eq_same
    · intro j _ hj; exact absurd (hfin1 j) hj
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have hα2_deg : α2.degree = 2 := by
    rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i0]
    · exact Finsupp.single_eq_same
    · intro j _ hj; exact absurd (hfin1 j) hj
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have hx2_mem : x ^ 2 ∈ Toric.factorialLevel N 1 2 := by
    rw [Toric.mem_factorialLevel_iff]
    refine ⟨fun β hβ => ?_, fun β => ?_⟩
    · rw [hcoeff_x2]
      have hne : α2 ≠ β := fun heq => by subst heq; omega
      simp only [hne, ↓reduceIte]
    · rw [hcoeff_x2]
      split_ifs
      · exact dvd_refl _
      · exact dvd_zero _
  have hx_not_mem : x ∉ Toric.factorialLevel N 1 2 := by
    intro hxmem
    have h0 := ((Toric.mem_factorialLevel_iff N 1 2 x).mp hxmem).1 α1 (by omega)
    rw [hx_eq, Toric.envCoeff_toEnvelope, Toric.fracCoord_fracGen] at h0
    simp only [↓reduceIte] at h0
    exact one_ne_zero h0
  have hx2_red_ne : Toric.reduction N 1 (x ^ 2) ≠ 0 := by
    intro h0
    have hred : Toric.reduction N 1 = Toric.envToD N 1 :=
      (Toric.reduction_exists N 1).unique (Toric.reduction_exists N 1).exists.choose_spec
        (Toric.envToD_comp_algebraMap N 1)
    rw [hred] at h0
    change Toric.pdEnvelopeEquiv 1 G (Toric.envToPDPoly N 1 (x ^ 2)) = 0 at h0
    have hpd : Toric.envToPDPoly N 1 (x ^ 2) = 0 :=
      (Toric.pdEnvelopeEquiv 1 G).injective (h0.trans (map_zero _).symm)
    have hrepr : (PDPoly.basis (C ⧸ G.I) (↑(1 : ℕ+) : ℕ)).repr
        (Toric.envToPDPoly N 1 (x ^ 2)) α2 = 0 := by
      rw [hpd, map_zero, Finsupp.zero_apply]
    rw [Toric.envToPDPoly_repr, hcoeff_x2] at hrepr
    simp only [↓reduceIte] at hrepr
    rw [mk_factorialGenerator N 2] at hrepr
    have hmem : ((Nat.factorial 2 : ℕ) : C) ∈ G.I := by
      rw [← map_natCast (Ideal.Quotient.mk G.I)] at hrepr
      exact Ideal.Quotient.eq_zero_iff_mem.mp hrepr
    rw [hI, Ideal.mem_span_singleton] at hmem
    obtain ⟨f, hf⟩ := hmem
    have hc := congrArg PowerSeries.constantCoeff hf
    rw [map_natCast, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hc
    norm_num [Nat.factorial] at hc
  exact ⟨G, N, hI, fun p => ⟨rfl, (hprimes p).2.1⟩, hfac4, hconst4, hx2_mem, hx_not_mem, hx2_red_ne⟩
end Cyclotomic

end Masullo.ADIV
