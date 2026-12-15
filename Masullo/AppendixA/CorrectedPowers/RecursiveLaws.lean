module

public import Masullo.AppendixA.CorrectedPowers.Presentations
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Masullo.AppendixA.CorrectedPowers.RecursiveLaws_Imports

/-! Complete, Appendix A.

ADI v1, §2.3. Specialization, the rank-one difference and the three recursive laws. -/

public section
noncomputable section
namespace Masullo.ADI
open TauCeti Masullo.ADII
open scoped TensorProduct
local notation "S" => Polynomial ℤ

section Specialization
variable (A : Type*) [CommRing A] [Algebra S A]
local notation "L" => Localization (scalarDenoms A)
local notation "J" => Ideal.span {algebraMap A L (algebraMap S A h)}
local notation "A₀" => A ⧸ hIdeal A

section

private theorem quotient_qInt (n : ℕ) :
    Ideal.Quotient.mk (hIdeal A) (algebraMap S A (qInt n)) = (n : A₀) := by
  let f := (Ideal.Quotient.mk (hIdeal A)).comp (algebraMap S A)
  have hh : f h = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hq : f Polynomial.X = 1 := by
    simpa only [h, map_sub, map_one, sub_eq_zero] using hh
  show f (qInt n) = _
  simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_one]

end

/-- Paper: Complete Lemma A.2.3.8, p. 463. Reducing L modulo h inverts exactly the
positive integers in the special fibre. The isomorphism respects the maps from A. -/
theorem exists_fibreEquiv : ∃ e : (L ⧸ J) ≃+* (A₀ ⊗[ℤ] ℚ), ∀ x : A,
    e (Ideal.Quotient.mk J (algebraMap A L x)) = Ideal.Quotient.mk (hIdeal A) x ⊗ₜ[ℤ] 1 :=
  by
    let I := hIdeal A
    let M := Algebra.algebraMapSubmonoid A₀ (scalarDenoms A)
    let N := Algebra.algebraMapSubmonoid A₀ (Submonoid.pos ℤ)
    have hM : M = N := by
      change (scalarDenoms A).map (Ideal.Quotient.mk I).toMonoidHom = _
      rw [scalarDenoms, MonoidHom.map_mclosure, ← Set.range_comp]
      apply le_antisymm
      · apply Submonoid.closure_le.mpr
        rintro _ ⟨n, rfl⟩
        change (Ideal.Quotient.mk (hIdeal A) (algebraMap S A (qInt (n + 1)))) ∈ N
        rw [quotient_qInt]
        exact ⟨(n + 1 : ℕ), by change 0 < ((n + 1 : ℕ) : ℤ); exact_mod_cast Nat.succ_pos n, by simp only [eq_intCast, Int.cast_natCast]⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : 0 < z := hz
        have hn : 0 < z.toNat := by omega
        obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        refine Submonoid.subset_closure ⟨n, ?_⟩
        change Ideal.Quotient.mk (hIdeal A) (algebraMap S A (qInt (n + 1))) = algebraMap ℤ A₀ z
        rw [quotient_qInt, eq_intCast, ← Int.toNat_of_nonneg hz'.le, hn',
          Int.cast_natCast]
    have hJ : I.map (algebraMap A L) = J := by
      change (hIdeal A).map (algebraMap A L) = _
      rw [hIdeal, Ideal.map_span, Set.image_singleton]
    let : IsLocalization N (L ⧸ I.map (algebraMap A L)) := hM ▸
      (inferInstance : IsLocalization M (L ⧸ I.map (algebraMap A L)))
    let e := IsLocalization.algEquiv N (L ⧸ I.map (algebraMap A L)) (A₀ ⊗[ℤ] ℚ)
    rw [← hJ]
    refine ⟨e.toRingEquiv, fun x ↦ ?_⟩
    exact e.commutes (Ideal.Quotient.mk I x)

/-- Paper: Complete Lemma A.2.3.8, p. 463. Project the completed localization to precision one,
then identify the resulting ring with the rational special fibre. -/
@[expose] def specialize : AdicCompletion J L →+* (A₀ ⊗[ℤ] ℚ) :=
  (exists_fibreEquiv A).choose.toRingHom.comp (AdicCompletion.evalOneₐ J).toRingHom

/-- Paper: Complete Lemma A.2.3.8, p. 463. On original numerators specialization is ordinary reduction. -/
theorem specialize_numerator (x : A) :
    specialize A (algebraMap L _ (algebraMap A L x)) =
      Ideal.Quotient.mk (hIdeal A) x ⊗ₜ[ℤ] 1 := by
  rw [specialize, RingHom.comp_apply]
  have he := DFunLike.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk (I := J))
    (algebraMap A L x)
  rw [RingHom.comp_apply] at he
  rw [he]
  exact (exists_fibreEquiv A).choose_spec x

section

private theorem specialize_h : specialize A
    (algebraMap L _ (algebraMap A L (algebraMap S A h))) = 0 := by
  have hh : Ideal.Quotient.mk (hIdeal A) (algebraMap S A h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [specialize_numerator, hh, TensorProduct.zero_tmul]

private theorem specialize_qInt (n : ℕ) : specialize A
    (algebraMap L _ (algebraMap A L (algebraMap S A (qInt n)))) = n := by
  rw [specialize_numerator, quotient_qInt]
  let g : (A ⧸ hIdeal A) →ₐ[ℤ] (A ⧸ hIdeal A) ⊗[ℤ] ℚ :=
    Algebra.TensorProduct.includeLeft
  exact map_natCast g n

end

end Specialization

/-- Paper: Complete (A.2.3.14), p. 465. The factorial-normalized power in the rational fibre. -/
@[expose] def rationalGamma {T : Type*} [CommRing T] (k : ℕ) (x : T ⊗[ℤ] ℚ) : T ⊗[ℤ] ℚ :=
  x ^ k * ((1 : T) ⊗ₜ[ℤ] (k.factorial : ℚ)⁻¹)

namespace Presentation
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
  (U : Presentation A R)
local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L
local notation "hA" => algebraMap S A h
local notation "qA" => algebraMap S A Polynomial.X
local notation:max "Q" n:arg => ι (algebraMap S A (qInt n))
local notation:max "P" n:arg x:arg => U.power n (ι x)
local notation "I" => RingHom.ker U.ε.toRingHom

section

private theorem rationalGamma_succ {T : Type*} [CommRing T] (x : T ⊗[ℤ] ℚ) (n : ℕ) :
    (n + 1 : T ⊗[ℤ] ℚ) * rationalGamma (n + 1) x = x * rationalGamma n x := by
  let g : ℚ →+* T ⊗[ℤ] ℚ := Algebra.TensorProduct.includeRight.toRingHom
  have hcoeff : ((n : ℚ) + 1) * ((n + 1).factorial : ℚ)⁻¹ = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    simp only [mul_inv_rev, mul_left_comm ((n : ℚ) + 1), mul_inv_cancel₀ hn, mul_one]
  have hg := congrArg g hcoeff
  rw [map_mul, map_add, map_natCast, map_one] at hg
  show (_ + 1) * (x ^ (n + 1) * g _) = x * (x ^ n * g _)
  rw [pow_succ' x, ← hg]
  ring

end


section

private theorem specialize_of_rec (z : L) (b s : ℕ → L) (h₀ : s 0 = 1) (h₁ : b 1 = z)
    (hstep : ∀ n, Q (n + 1) * s (n + 1) =
      ∑ j ∈ Finset.Icc 1 (n + 1), ι hA ^ (j - 1) * b j * s (n + 1 - j))
    (k : ℕ) :
    specialize A (algebraMap L _ (s k)) =
      rationalGamma k (specialize A (algebraMap L _ z)) := by
  let f : L →+* (A ⧸ hIdeal A) ⊗[ℤ] ℚ := (specialize A).comp (algebraMap L _)
  show f (s k) = rationalGamma k (f z)
  induction k with
  | zero => rw [h₀, map_one, rationalGamma, pow_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, Algebra.TensorProduct.one_def]
  | succ n ih =>
    have hrec := congrArg f (hstep n)
    simp only [map_mul, map_sum, map_pow] at hrec
    have hq : f (Q (n + 1)) = (n : (A ⧸ hIdeal A) ⊗[ℤ] ℚ) + 1 :=
      (specialize_qInt A (n + 1)).trans (Nat.cast_succ n)
    have hh : f (ι hA) = 0 := specialize_h A
    rw [hq, Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩)] at hrec
    · simp only [Nat.sub_self, pow_zero, one_mul, h₁, Nat.add_sub_cancel] at hrec
      let g : ℚ →+* (A ⧸ hIdeal A) ⊗[ℤ] ℚ := Algebra.TensorProduct.includeRight.toRingHom
      have hu : IsUnit ((n : (A ⧸ hIdeal A) ⊗[ℤ] ℚ) + 1) := by
        have hg := (isUnit_iff_ne_zero.mpr (show (n : ℚ) + 1 ≠ 0 by positivity)).map g
        simpa only [map_add, map_natCast, map_one] using hg
      apply hu.mul_left_cancel
      rw [hrec, ih, rationalGamma_succ]
    · intro j hj hj1
      have hj0 : j - 1 ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [hh, zero_pow hj0, zero_mul]

end

/-- Paper: Complete Lemma A.2.3.8, p. 463. Pₖ(x) specializes to x̄ᵏ/k! in the rational special fibre. -/
theorem specialize_power (x : A) (_hx : x ∈ I) (k : ℕ) :
    specialize A (algebraMap L _ (P k x)) =
      rationalGamma k (Ideal.Quotient.mk (hIdeal A) x ⊗ₜ[ℤ] 1) := by
  rw [← specialize_numerator A x]
  refine specialize_of_rec (ι x) (fun j ↦ ι (U.lambda.lambda j x)) (fun j ↦ P j x)
    (U.power_zero _) (congrArg ι (U.lambda.lambda_one x)) (fun n ↦ ?_) k
  simpa only [map_mul, map_pow] using U.power_rec x _hx (Nat.succ_pos n)

section

private theorem powerInL'_add (k : ℕ) (x y : L) :
    U.powerInL' k (x + y) = ∑ i ∈ Finset.range (k + 1),
      U.powerInL' i x * U.powerInL' (k - i) y := by
  simp only [powerInL', map_add, add_mul, U.powerLambda.lambda_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' : i ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  rw [← Nat.add_sub_of_le hi', pow_add]
  rw [Nat.add_sub_cancel_left]
  ac_rfl

end


/-- Paper: Complete Lemma A.2.3.8, p. 463. The convolution formula takes place in L. -/
theorem power_add (x y : A) (_hx : x ∈ I) (_hy : y ∈ I) (k : ℕ) :
    P k (x + y) = ∑ i ∈ Finset.range (k + 1), P i x * P (k - i) y := by
  apply U.localization_injective
  simp only [map_add, map_sum, map_mul, U.power_spec]
  simpa only [map_add] using U.powerInL'_add k (ι x) (ι y)

section

private theorem qInt_unit (k : ℕ) (hk : 0 < k) : IsUnit (Q k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hn : algebraMap S A (qInt (n + 1)) ∈ scalarDenoms A :=
    Submonoid.subset_closure ⟨n, rfl⟩
  exact IsLocalization.map_units L ⟨_, hn⟩

private theorem qInt_two_local : Q 2 = ι hA + 2 := by
  simp only [qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, h, map_add, map_sub, map_one]
  ring

end

section

open MvPolynomial

private theorem lambda_line_mul {B : Type*} [CommRing B] (Λ : PreLambdaStructure B)
    (hΛ : Λ.IsSpecial) {a : B} (ha : Λ.IsLine a) (b : B) (n : ℕ) :
    Λ.lambda n (a * b) = a ^ n * Λ.lambda n b := by
  cases n with
  | zero => simp only [Λ.lambda_zero, pow_zero, one_mul]
  | succ n =>
    let g : ℕ ⊕ ℕ → MvPolynomial (ℕ ⊕ ℕ) ℤ :=
      Sum.elim (fun i ↦ if i = 0 then X (Sum.inl 0) else 0) (fun i ↦ X (Sum.inr i))
    have hp : aeval g (lambdaProductPoly (n + 1)) =
        X (Sum.inl 0) ^ (n + 1) * X (Sum.inr n) := by
      apply eq_of_forall_aeval_multiset_esymm_sumElim
      intro C _ s t
      let a₀ := s.esymm 1
      let e : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] C :=
        aeval (Sum.elim (fun i : ℕ ↦ s.esymm (i + 1)) (fun i : ℕ ↦ t.esymm (i + 1)))
      change e (aeval g _) = e (_ * _)
      have he : (fun i ↦ e (g i)) = Sum.elim
          (fun i : ℕ ↦ ({a₀} : Multiset C).esymm (i + 1))
          (fun i : ℕ ↦ t.esymm (i + 1)) := by
        funext i
        rcases i with (i | i)
        · cases i with
          | zero => simp [e, g, a₀, Multiset.esymm, Multiset.powersetCard_one]
          | succ i =>
            have hz : ({a₀} : Multiset C).esymm (i + 1 + 1) = 0 :=
              Multiset.esymm_of_card_lt (by simp)
            simp [e, g, hz]
        · simp [e, g]
      rw [comp_aeval_apply, he, aeval_lambdaProductPoly]
      simp only [map_mul, map_pow, e, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [← Multiset.cons_zero a₀]
      simp only [Multiset.cons_product, Multiset.zero_product,
        add_zero, Multiset.map_map, Function.comp_def, Multiset.esymm_map_mul, a₀]
    let e : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] B :=
      aeval (Sum.elim (fun i : ℕ ↦ Λ.lambda (i + 1) a) (fun i : ℕ ↦ Λ.lambda (i + 1) b))
    have he : (fun i ↦ e (g i)) = Sum.elim (fun i : ℕ ↦ Λ.lambda (i + 1) a)
        (fun i : ℕ ↦ Λ.lambda (i + 1) b) := by
      funext i
      rcases i with (i | i)
      · cases i with
        | zero => simp only [e, g, Sum.elim_inl, ite_true, aeval_X]
        | succ i => simp only [e, g, Sum.elim_inl, Nat.succ_ne_zero, ite_false, map_zero,
            ha.lambda_eq_zero (show 2 ≤ i + 1 + 1 by omega)]
      · simp only [e, g, Sum.elim_inr, aeval_X]
    have h := congrArg e hp
    rw [comp_aeval_apply, he, ← hΛ.lambda_mul] at h
    simpa only [e, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Λ.lambda_one] using h

private theorem lambda_line_add {B : Type*} [CommRing B] (Λ : PreLambdaStructure B)
    {a : B} (ha : Λ.IsLine a) (b : B) (n : ℕ) :
    Λ.lambda (n + 1) (a + b) = Λ.lambda (n + 1) b + a * Λ.lambda n b := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (Λ.totalSeries_add a b)
  simpa only [ha.totalSeries_eq, add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, Λ.coeff_totalSeries] using h

private theorem qInt_mul_parameter {B : Type*} [CommRing B] (f : S →+* B) (n : ℕ) :
    f (qInt n) * f h = f Polynomial.X ^ n - 1 := by
  have hq : qInt n * h = Polynomial.X ^ n - 1 := by
    rw [h, qInt_eq_sum, ← QCrys.qInteger_eq_sum, QCrys.qInteger_mul_sub_one]
  simpa only [map_mul, map_sub, map_pow, map_one] using congrArg f hq

private theorem factorial_succ (n : ℕ) : d (n + 1) = d n * qInt (n + 1) := by
  rw [d_eq_prod, Finset.prod_range_succ, ← d_eq_prod]

end


/-- Paper: Complete Lemma A.2.3.9, p. 463. The corrected power of Y−X has factors Y−qⁱX.
The q-factorial is a unit in L, so clearing it specifies the quotient. -/
theorem power_sub_lines (X Y : A) (_hX : U.lambda.IsLine X) (_hY : U.lambda.IsLine Y) (k : ℕ) :
    ι (algebraMap S A (d k)) * P k (Y - X) =
      ∏ i ∈ Finset.range k, ι (Y - qA ^ i * X) := by
  let L' := Localization (powerDenoms A)
  let ι' := algebraMap A L'
  let f := ι'.comp (algebraMap S A)
  let v := IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩
  let Λ := U.powerLambda
  let b := (ι' Y - ι' X) * v
  have hb : f h * b = ι' Y - ι' X := by
    have hv : ι' hA * v = 1 := by
      simpa only [map_one] using IsLocalization.mk'_spec' L' 1 ⟨hA, h_mem_powerDenoms A⟩
    show ι' hA * ((ι' Y - ι' X) * v) = _
    rw [mul_left_comm, hv, mul_one]
  have hparam : f Polynomial.X - 1 = f h := by rw [h, map_sub, map_one]
  have htranslate : ι' X + f Polynomial.X * b = ι' Y + b := by
    linear_combination hb + b * hparam
  have hq : Λ.IsLine (f Polynomial.X) := by
    exact (PreLambdaStructure.isLine_iff Λ).mpr fun n hn ↦
      (U.powerLambda_spec.2 n qA).trans (by rw [U.isLine_q.lambda_eq_zero hn, map_zero])
  have hx : Λ.IsLine (ι' X) := (PreLambdaStructure.isLine_iff Λ).mpr fun n hn ↦
    (U.powerLambda_spec.2 n X).trans (by rw [_hX.lambda_eq_zero hn, map_zero])
  have hy : Λ.IsLine (ι' Y) := (PreLambdaStructure.isLine_iff Λ).mpr fun n hn ↦
    (U.powerLambda_spec.2 n Y).trans (by rw [_hY.lambda_eq_zero hn, map_zero])
  have hstep (n : ℕ) :
      Q (n + 1) * P (n + 1) (Y - X) = ι (Y - qA ^ n * X) * P n (Y - X) := by
    apply U.localization_injective
    simp only [map_mul, U.power_spec, toPowerLocalization_numerator,
      powerInL', map_sub, map_pow]
    change f (qInt (n + 1)) * (f h ^ (n + 1) * Λ.lambda (n + 1) b) =
      (ι' Y - f Polynomial.X ^ n * ι' X) * (f h ^ n * Λ.lambda n b)
    have hcoef := congrArg (Λ.lambda (n + 1)) htranslate
    simp only [lambda_line_add Λ hx, lambda_line_add Λ hy, lambda_line_mul Λ U.powerLambda_spec.1 hq]
      at hcoef
    have hrec : (f Polynomial.X ^ (n + 1) - 1) * Λ.lambda (n + 1) b =
        (ι' Y - f Polynomial.X ^ n * ι' X) * Λ.lambda n b := by
      linear_combination hcoef
    calc
      _ = f h ^ n * ((f (qInt (n + 1)) * f h) * Λ.lambda (n + 1) b) := by rw [pow_succ]; ring
      _ = _ := by rw [qInt_mul_parameter, hrec]; ring
  induction k with
  | zero => simp only [d_zero, map_one, U.power_zero, mul_one, Finset.prod_range_zero]
  | succ n ih =>
    rw [factorial_succ, map_mul, map_mul, Finset.prod_range_succ]
    calc
      _ = ι (algebraMap S A (d n)) * (Q (n + 1) * P (n + 1) (Y - X)) := mul_assoc _ _ _
      _ = _ := by rw [hstep]; linear_combination ι (Y - qA ^ n * X) * ih

section

local notation "B" => MvPolynomial (Fin 2) S
local notation "X₀" => (MvPolynomial.X 0 : B)
local notation "X₁" => (MvPolynomial.X 1 : B)

private theorem diagonal_kernel :
    let ε : B →ₐ[S] Polynomial S := MvPolynomial.aeval (fun _ ↦ Polynomial.X)
    Function.Surjective ε ∧ Ideal.span {X₁ - X₀} = RingHom.ker ε.toRingHom := by
  intro ε
  let K : Ideal B := Ideal.span {X₁ - X₀}
  let η : Polynomial S →ₐ[S] B := Polynomial.aeval X₀
  have hε (i : Fin 2) : ε (MvPolynomial.X i) = Polynomial.X := MvPolynomial.aeval_X _ _
  have hright : ε.comp η = AlgHom.id S (Polynomial S) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, η, Polynomial.aeval_X, hε, AlgHom.id_apply]
  have hsame : Ideal.Quotient.mk K X₁ = Ideal.Quotient.mk K X₀ := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hfact : ((Ideal.Quotient.mkₐ S K).comp η).comp ε = Ideal.Quotient.mkₐ S K := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, hε, η, Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    fin_cases i
    · rfl
    · exact hsame.symm
  refine ⟨fun y ↦ ⟨η y, DFunLike.congr_fun hright y⟩, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    change ε (X₁ - X₀) = 0
    rw [map_sub, hε, hε, sub_self]
  · intro y hy
    have hz : ε y = 0 := hy
    show y ∈ K
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk S, ← hfact,
      AlgHom.comp_apply, hz, map_zero]

private theorem diagonal_presentation :
    ∃ U : Presentation B (Polynomial S),
      U.arity = 1 ∧ (∀ i, U.equation i = X₁ - X₀) ∧
      List.ofFn U.equation = [X₁ - X₀] ∧ U.RegularEquations ∧
      U.ε X₀ = Polynomial.X ∧ U.ε X₁ = Polynomial.X ∧ U.lambda.IsLine X₀ ∧ U.lambda.IsLine X₁ := by
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin 2)
  let ε : B →ₐ[S] Polynomial S := MvPolynomial.aeval (fun _ ↦ Polynomial.X)
  obtain ⟨honto, hker⟩ := diagonal_kernel
  let U : Presentation B (Polynomial S) :=
    { lambda := Λ
      special := hs
      adams_q := fun n hn ↦ hq.adams_eq_pow hn
      flat := by infer_instance
      finiteType := by infer_instance
      smooth := ⟨inferInstance, inferInstance⟩
      ε := ε
      onto := honto
      arity := 1
      equation := fun _ ↦ X₁ - X₀
      generates := by rw [Set.range_const]; exact hker }
  have hl : List.ofFn U.equation = [X₁ - X₀] := rfl
  refine ⟨U, rfl, fun _ ↦ rfl, hl, ?_, MvPolynomial.aeval_X _ _, MvPolynomial.aeval_X _ _,
    hline 0, hline 1⟩
  rw [RegularEquations, hl, RingTheory.Sequence.isRegular_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨(IsRegular.of_ne_zero ?_).isSMulRegular, ?_⟩
  · exact sub_ne_zero.mpr fun he ↦ (by decide : (1 : Fin 2) ≠ 0) (MvPolynomial.X_injective he)
  · rw [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, Ideal.smul_eq_mul, Ideal.mul_top, hker]
    exact (RingHom.ker_ne_top ε.toRingHom).symm

private theorem diagonal_rationalGamma_ne_zero :
    rationalGamma 2 (Ideal.Quotient.mk (hIdeal B) (X₁ - X₀) ⊗ₜ[ℤ] (1 : ℚ)) ≠ 0 := by
  let c : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  let ev : B →+* ℚ := MvPolynomial.eval₂Hom c (fun i ↦ if i = 0 then 0 else 1)
  have hq : c Polynomial.X = 1 := Polynomial.eval₂_X _ _
  have hh : ev (algebraMap S B h) = 0 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, h, map_sub, hq, map_one, sub_self]
  have hker : hIdeal B ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le]
    rintro _ (rfl : _ = _)
    exact hh
  let g : (B ⧸ hIdeal B) →+* ℚ := Ideal.Quotient.lift (hIdeal B) ev hker
  let gₐ : (B ⧸ hIdeal B) →ₐ[ℤ] ℚ :=
    { __ := g
      commutes' := fun z ↦ by
        show g (algebraMap ℤ (B ⧸ hIdeal B) z) = algebraMap ℤ ℚ z
        rw [eq_intCast, eq_intCast, map_intCast] }
  let e : (B ⧸ hIdeal B) ⊗[ℤ] ℚ →ₐ[ℤ] ℚ :=
    Algebra.TensorProduct.lift gₐ (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _)
  have heval (a : B ⧸ hIdeal B) (b : ℚ) : e (a ⊗ₜ[ℤ] b) = g a * b :=
    Algebra.TensorProduct.lift_tmul gₐ (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _) a b
  have hf : g (Ideal.Quotient.mk (hIdeal B) (X₁ - X₀)) = 1 := by
    have hg : g (Ideal.Quotient.mk (hIdeal B) (X₁ - X₀)) = ev (X₁ - X₀) :=
      Ideal.Quotient.lift_mk (hIdeal B) ev hker
    rw [hg, map_sub]
    simp [ev, MvPolynomial.eval₂Hom_X']
  intro hz
  have he := congrArg e hz
  have he₁ : e (Ideal.Quotient.mk (hIdeal B) (X₁ - X₀) ⊗ₜ[ℤ] (1 : ℚ)) = 1 := by
    rw [heval, hf, mul_one]
  have he₂ : e ((1 : B ⧸ hIdeal B) ⊗ₜ[ℤ] (((2 : ℕ).factorial : ℚ)⁻¹)) =
      (((2 : ℕ).factorial : ℚ)⁻¹) := by
    rw [heval, map_one, one_mul]
  simp only [rationalGamma, map_mul, map_pow, he₁, he₂, one_pow, one_mul, map_zero] at he
  exact (inv_ne_zero (by positivity)) he

end


/-- Paper: Complete Example A.2.3.10, p. 463. In toric coordinates the diagonal is a nonzero
regular equation, and its second corrected power has the displayed nonzero numerator. -/
theorem diagonal_witness :
    let B := MvPolynomial (Fin 2) S
    let X : B := MvPolynomial.X 0
    let Y : B := MvPolynomial.X 1
    let f := Y - X
    ∃ U : Presentation B (Polynomial S), List.ofFn U.equation = [f] ∧ U.RegularEquations ∧
      U.ε X = Polynomial.X ∧ U.ε Y = Polynomial.X ∧ U.lambda.IsLine X ∧ U.lambda.IsLine Y ∧
      U.lambda.lambda 2 f = -X * f ∧
      let i := algebraMap B (Localization (scalarDenoms B))
      i (algebraMap S B (qInt 2)) * U.power 2 (i f) =
        i (f ^ 2 - algebraMap S B h * X * f) ∧ U.powerInL' 2 (i f) ≠ 0 ∧
      U.power 2 (i f) ≠ 0 ∧ U.power 2 (i f) ≠ U.power 2 0 ∧
      (∃ n, U.mixed n = U.power 2 (i f)) ∧ U.power 2 (i f) ∈ U.mixedSpan ∧
      specialize B (algebraMap _ _ (U.power 2 (i f))) ≠ 0 :=
  by
    intro B X Y f
    obtain ⟨U, ha, heq, hl, hreg, hxε, hyε, hx, hy⟩ := diagonal_presentation
    let i := algebraMap B (Localization (scalarDenoms B))
    have hf : f ∈ RingHom.ker U.ε.toRingHom := by
      show U.ε (Y - X) = 0
      rw [map_sub, hxε, hyε, sub_self]
    have hlambda : U.lambda.lambda 2 f = -X * f := by
      have hs := lambda_line_add U.lambda hx f 1
      have ht : X + f = Y := by dsimp only [f]; ring
      rw [ht, hy.lambda_eq_zero (by decide), U.lambda.lambda_one] at hs
      linear_combination -hs
    have hd : d 2 = qInt 2 := by
      simp only [d_eq_prod, Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd,
        qInt_eq_sum 1, Finset.sum_range_one, pow_zero, one_mul]
    have hquad : i (algebraMap S B (qInt 2)) * U.power 2 (i f) =
        i (f ^ 2 - algebraMap S B h * X * f) := by
      have he : f * (Y - algebraMap S B Polynomial.X * X) = f ^ 2 - algebraMap S B h * X * f := by
        rw [h, map_sub, map_one]
        dsimp only [f]
        ring
      rw [← he, map_mul]
      have hs := U.power_sub_lines X Y hx hy 2
      simpa only [hd, Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul]
        using hs
    have hspec : specialize B (algebraMap _ _ (U.power 2 (i f))) ≠ 0 := by
      rw [U.specialize_power f hf]
      exact diagonal_rationalGamma_ne_zero
    have hp : U.power 2 (i f) ≠ 0 := by
      intro hp
      apply hspec
      rw [hp, map_zero, map_zero]
    have hp' : U.powerInL' 2 (i f) ≠ 0 := by
      intro hp'
      apply hp
      apply U.localization_injective
      rw [U.power_spec, hp', map_zero]
    have hzero : U.power 2 0 = 0 := by
      apply U.localization_injective
      simp only [U.power_spec, powerInL', map_zero, zero_mul,
        U.powerLambda.lambda_apply_zero_of_ne_zero (by decide : (2 : ℕ) ≠ 0), mul_zero]
    have hmix : U.mixed (fun _ ↦ 2) = U.power 2 (i f) := by
      let : Subsingleton (Fin U.arity) := by rw [ha]; infer_instance
      let j : Fin U.arity := ⟨0, by rw [ha]; decide⟩
      rw [mixed, Fintype.prod_subsingleton _ j, heq]
    exact ⟨U, hl, hreg, hxε, hyε, hx, hy, hlambda, hquad, hp', hp, fun he ↦ hp (he.trans hzero),
      ⟨_, hmix⟩, Submodule.subset_span ⟨_, hmix⟩, hspec⟩

section

open MvPolynomial

private theorem aeval_scaled_monomial {σ B : Type*} [CommRing B] [Algebra ℤ B] (w : σ → ℕ)
    (a : B) (g : σ → B) (d : σ →₀ ℕ) (r : ℤ) :
    aeval (fun i ↦ a ^ w i * g i) (monomial d r) =
      a ^ Finsupp.weight w d * aeval g (monomial d r) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    Nat.mul_comm (w _)]
  ac_rfl

private theorem homogeneous_of_scale_two {σ : Type*} (w : σ → ℕ)
    (p : MvPolynomial σ ℤ) (n : ℕ)
    (hs : aeval (fun i ↦ (2 : MvPolynomial σ ℤ) ^ w i * X i) p = C ((2 : ℤ) ^ n) * p) :
    p.IsWeightedHomogeneous w n := by
  classical
  intro d hd
  have hc (v : σ →₀ ℕ) :
      ((2 : MvPolynomial σ ℤ) ^ Finsupp.weight w v * monomial v (p.coeff v)).coeff d =
        (2 : ℤ) ^ Finsupp.weight w v * (monomial v (p.coeff v)).coeff d := by
    rw [← map_ofNat (C : ℤ →+* MvPolynomial σ ℤ) 2, ← map_pow, coeff_C_mul]
  have hcoeff :
      (aeval (fun i ↦ (2 : MvPolynomial σ ℤ) ^ w i * X i) p).coeff d =
        (2 : ℤ) ^ Finsupp.weight w d * p.coeff d := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, coeff_sum]
    rw [Finset.sum_eq_single_of_mem d (mem_support_iff.mpr hd)]
    · rw [aeval_scaled_monomial w 2 X, aeval_X_left_apply, hc, coeff_monomial, ite_eq_left rfl]
    · intro v _ hv
      rw [aeval_scaled_monomial w 2 X, aeval_X_left_apply, hc, coeff_monomial, ite_eq_right hv,
        mul_zero]
  rw [hs, coeff_C_mul] at hcoeff
  exact (pow_right_injective₀ (by decide : (0 : ℤ) < 2) (by decide))
    (mul_right_cancel₀ hd hcoeff.symm)

private theorem multiset_products_scale_left {B : Type*} [CommRing B] (a : B)
    (s t : Multiset B) :
    ((s.map (a * ·) ×ˢ t).map (fun x ↦ x.1 * x.2)) =
      ((s ×ˢ t).map (fun x ↦ x.1 * x.2)).map (a * ·) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.zero_product]
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.cons_product, Multiset.map_add, ih, Multiset.map_map,
      Function.comp_def, mul_assoc]

private theorem multiset_products_swap {B : Type*} [CommRing B] (s t : Multiset B) :
    (s ×ˢ t).map (fun x ↦ x.1 * x.2) = (t ×ˢ s).map (fun x ↦ x.1 * x.2) := by
  rw [← Multiset.map_swap_product s t, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ ↦ mul_comm _ _

end


/-- Paper: Complete Definition A.2.3.11, p. 463. The universal product polynomial has
weight n in each alphabet when exterior degree j has weight j. -/
theorem productPoly_weights (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun j : ℕ ↦ j + 1) (fun _ : ℕ ↦ 0))
      (lambdaProductPoly n) n ∧
    MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ : ℕ ↦ 0) (fun j : ℕ ↦ j + 1))
      (lambdaProductPoly n) n := by
  open MvPolynomial in
  constructor
  · apply homogeneous_of_scale_two
    apply eq_of_forall_aeval_multiset_esymm_sumElim
    intro B _ s t
    let e : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] B :=
      aeval (Sum.elim (fun i : ℕ ↦ s.esymm (i + 1)) (fun i : ℕ ↦ t.esymm (i + 1)))
    change e (aeval _ _) = e (C _ * _)
    rw [comp_aeval_apply, map_mul, aeval_C, map_pow, map_ofNat]
    have he : (fun i ↦ e ((2 : MvPolynomial (ℕ ⊕ ℕ) ℤ) ^
        Sum.elim (fun j : ℕ ↦ j + 1) (fun _ : ℕ ↦ 0) i * X i)) =
        Sum.elim (fun j : ℕ ↦ (s.map ((2 : B) * ·)).esymm (j + 1))
          (fun j : ℕ ↦ t.esymm (j + 1)) := by
      funext i
      cases i <;> simp only [e, Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_ofNat,
        aeval_X, Multiset.esymm_map_mul, pow_zero, one_mul]
    rw [he, aeval_lambdaProductPoly, multiset_products_scale_left, Multiset.esymm_map_mul]
    dsimp only [e]
    rw [aeval_lambdaProductPoly]
  · apply homogeneous_of_scale_two
    apply eq_of_forall_aeval_multiset_esymm_sumElim
    intro B _ s t
    let e : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] B :=
      aeval (Sum.elim (fun i : ℕ ↦ s.esymm (i + 1)) (fun i : ℕ ↦ t.esymm (i + 1)))
    change e (aeval _ _) = e (C _ * _)
    rw [comp_aeval_apply, map_mul, aeval_C, map_pow, map_ofNat]
    have he : (fun i ↦ e ((2 : MvPolynomial (ℕ ⊕ ℕ) ℤ) ^
        Sum.elim (fun _ : ℕ ↦ 0) (fun j : ℕ ↦ j + 1) i * X i)) =
        Sum.elim (fun j : ℕ ↦ s.esymm (j + 1))
          (fun j : ℕ ↦ (t.map ((2 : B) * ·)).esymm (j + 1)) := by
      funext i
      cases i <;> simp only [e, Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_ofNat,
        aeval_X, Multiset.esymm_map_mul, pow_zero, one_mul]
    rw [he, aeval_lambdaProductPoly, multiset_products_swap s, multiset_products_scale_left,
      Multiset.esymm_map_mul, multiset_products_swap t s]
    dsimp only [e]
    rw [aeval_lambdaProductPoly]

/-- Paper: Complete Definition A.2.3.11, p. 463. The iteration polynomial has weight rm. -/
theorem iterationPoly_weight (r m : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (fun j : ℕ ↦ j + 1) (lambdaIterationPoly r m) (r * m) :=
  by
    open MvPolynomial in
    apply homogeneous_of_scale_two
    apply eq_of_forall_aeval_multiset_esymm
    intro B _ s
    let e : MvPolynomial ℕ ℤ →ₐ[ℤ] B := aeval (fun i ↦ s.esymm (i + 1))
    change e (aeval _ _) = e (C _ * _)
    rw [comp_aeval_apply, map_mul, aeval_C, map_pow, map_ofNat]
    have he : (fun i : ℕ ↦ e ((2 : MvPolynomial ℕ ℤ) ^ (i + 1) * X i)) =
        fun i : ℕ ↦ (s.map ((2 : B) * ·)).esymm (i + 1) := by
      funext i
      simp only [e, map_mul, map_pow, map_ofNat, aeval_X, Multiset.esymm_map_mul]
    have hproducts : (((s.map ((2 : B) * ·)).powersetCard m).map Multiset.prod) =
        ((s.powersetCard m).map Multiset.prod).map ((2 : B) ^ m * ·) := by
      rw [Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro u hu
      change (u.map (fun a ↦ (fun _ : B ↦ (2 : B)) a * id a)).prod = 2 ^ m * u.prod
      rw [Multiset.prod_map_mul (f := fun _ : B ↦ (2 : B)) (g := id), Multiset.map_const',
        Multiset.prod_replicate, Multiset.map_id, (Multiset.mem_powersetCard.mp hu).2]
    rw [he, aeval_lambdaIterationPoly, hproducts, Multiset.esymm_map_mul, ← pow_mul,
      Nat.mul_comm m r]
    dsimp only [e]
    rw [aeval_lambdaIterationPoly]

section

local notation "L'" => Localization (powerDenoms A)
local notation "ι'" => algebraMap A L'
local notation "τ" => toPowerLocalization A
local notation "Λ'" => U.powerLambda

private theorem lambda_add_Icc {B : Type*} [CommRing B] (Λ : PreLambdaStructure B)
    (a b : B) (n : ℕ) :
    Λ.lambda n (a + b) =
      Λ.lambda n b + ∑ j ∈ Finset.Icc 1 n, Λ.lambda j a * Λ.lambda (n - j) b := by
  have hI : insert 0 (Finset.Icc 1 n) = Finset.range (n + 1) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  have h0 : 0 ∉ Finset.Icc 1 n := fun hj ↦ Nat.not_succ_le_zero _ (Finset.mem_Icc.mp hj).1
  rw [Λ.lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← hI, Finset.sum_insert h0]
  simp only [Λ.lambda_zero, Nat.sub_zero, one_mul]

private theorem lambda_line_pow {B : Type*} [CommRing B] (Λ : PreLambdaStructure B)
    (hΛ : Λ.IsSpecial) {a : B} (ha : Λ.IsLine a) (r : ℕ) : Λ.IsLine (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact hΛ.isLine_one
  | succ r ihr =>
    refine (PreLambdaStructure.isLine_iff Λ).mpr fun n hn ↦ ?_
    rw [pow_succ', lambda_line_mul Λ hΛ ha, ihr.lambda_eq_zero hn, mul_zero]

private theorem lambda_q_shift {B : Type*} [CommRing B] (Λ : PreLambdaStructure B)
    (hΛ : Λ.IsSpecial) (f : S →+* B) (hq : Λ.IsLine (f Polynomial.X)) (r n : ℕ)
    (a b : B) (hab : f Polynomial.X ^ r * b = a + b) :
    (f (qInt (r * n)) * f h) * Λ.lambda n b =
      ∑ j ∈ Finset.Icc 1 n, Λ.lambda j a * Λ.lambda (n - j) b := by
  have he := congrArg (Λ.lambda n) hab
  rw [lambda_line_mul Λ hΛ (lambda_line_pow Λ hΛ hq r), lambda_add_Icc, ← pow_mul] at he
  rw [qInt_mul_parameter]
  linear_combination he

private theorem lambda_parameter {B : Type*} [CommRing B] (Λ : PreLambdaStructure B)
    (hΛ : Λ.IsSpecial) (f : S →+* B) (hq : Λ.IsLine (f Polynomial.X)) {n : ℕ} (hn : 0 < n) :
    Λ.lambda n (f h) = f h * (-1 : B) ^ (n - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh : f h = f Polynomial.X + (-1) := by rw [h, map_sub, map_one, sub_eq_add_neg]
  rw [hh, lambda_line_add Λ hq, hΛ.isLine_one.lambda_neg, hΛ.isLine_one.lambda_neg,
    Nat.succ_sub_one, pow_succ]
  ring

private theorem powerLambda_q_line : (Λ').IsLine (ι' qA) := by
  let f : PreLambdaHom U.lambda Λ' := ⟨ι', fun n x ↦ (U.powerLambda_spec.2 n x).symm⟩
  exact f.map_isLine U.isLine_q

private theorem lambda_inverse_qInt_mem (r : ℕ) :
    let s : scalarDenoms A := ⟨algebraMap S A (qInt (r + 1)), Submonoid.subset_closure ⟨r, rfl⟩⟩
    ∀ n, (Λ').lambda n (τ (IsLocalization.mk' L 1 s)) ∈ (τ).range := by
  intro s n
  let f := (ι').comp (algebraMap S A)
  let b := τ (IsLocalization.mk' L 1 s)
  have hb₀ : Q (r + 1) * IsLocalization.mk' L 1 s = 1 := by
    simpa only [map_one] using IsLocalization.mk'_spec' L 1 s
  have hb : f (qInt (r + 1)) * b = 1 := by
    show ι' (algebraMap S A (qInt (r + 1))) * τ (IsLocalization.mk' L 1 s) = 1
    simpa only [map_mul, map_one, toPowerLocalization_numerator] using congrArg τ hb₀
  have ht : f Polynomial.X ^ (r + 1) * b = f h + b := by
    linear_combination -b * qInt_mul_parameter f (r + 1) + f h * hb
  have hu : IsUnit (f h) := IsLocalization.map_units (M := powerDenoms A) L' ⟨hA, h_mem_powerDenoms A⟩
  have hq : (Λ').IsLine (f Polynomial.X) := U.powerLambda_q_line
  change (Λ').lambda n b ∈ (τ).range
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, (Λ').lambda_zero]; exact one_mem _
    have hrec := lambda_q_shift Λ' U.powerLambda_spec.1 f hq (r + 1) n (f h) b ht
    let sum := ∑ j ∈ Finset.Icc 1 n, (-1 : L') ^ (j - 1) * (Λ').lambda (n - j) b
    have hsum : (∑ j ∈ Finset.Icc 1 n, (Λ').lambda j (f h) * (Λ').lambda (n - j) b) =
        f h * sum := by
      dsimp only [sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      rw [lambda_parameter Λ' U.powerLambda_spec.1 f hq (Finset.mem_Icc.mp hj).1, mul_assoc]
    rw [hsum, mul_assoc, mul_left_comm (f (qInt ((r + 1) * n))) (f h)] at hrec
    have hrec' := hu.mul_left_cancel hrec
    have hmem : sum ∈ (τ).range :=
      sum_mem fun j hj ↦ mul_mem (pow_mem (neg_mem (one_mem _)) _)
        (ih _ (by have := Finset.mem_Icc.mp hj; omega))
    obtain ⟨e, he⟩ := qInt_unit (A := A) ((r + 1) * n) (Nat.mul_pos (Nat.succ_pos r) (Nat.pos_of_ne_zero hn))
    have hinv : τ (↑e⁻¹ : L) * f (qInt ((r + 1) * n)) = 1 := by
      change τ (↑e⁻¹ : L) * ι' (algebraMap S A (qInt ((r + 1) * n))) = 1
      rw [← toPowerLocalization_numerator, ← map_mul, ← he, Units.inv_mul, map_one]
    have heq : τ (↑e⁻¹ : L) * sum = (Λ').lambda n b := by
      rw [← hrec', ← mul_assoc, hinv, one_mul]
    rw [← heq]
    exact mul_mem ⟨_, rfl⟩ hmem

private theorem powerLambda_mem_scalar (n : ℕ) (z : L) :
    (Λ').lambda n (τ z) ∈ (τ).range := by
  let Good (x : L) : Prop := ∀ k, (Λ').lambda k (τ x) ∈ (τ).range
  have hnum (x : A) : Good (ι x) := by
    intro k
    refine ⟨ι (U.lambda.lambda k x), ?_⟩
    rw [toPowerLocalization_numerator, toPowerLocalization_numerator, U.powerLambda_spec.2]
  have hmul (x y : L) (hx : Good x) (hy : Good y) : Good (x * y) := by
    intro k
    let : Algebra ℤ L' := Ring.toIntAlgebra L'
    rw [map_mul, U.powerLambda_spec.1.lambda_mul, MvPolynomial.aeval_def]
    refine MvPolynomial.eval₂_mem (fun v _ ↦ ?_) (fun i ↦ ?_)
    · rw [eq_intCast]; exact intCast_mem _ _
    · rcases i with (i | i)
      · exact hx (i + 1)
      · exact hy (i + 1)
  have hinv (s : scalarDenoms A) : Good (IsLocalization.mk' L 1 s) := by
    obtain ⟨s, hs⟩ := s
    refine Submonoid.closure_induction
      (motive := fun a ha ↦ Good (IsLocalization.mk' L 1 (⟨a, ha⟩ : scalarDenoms A))) ?_ ?_ ?_ hs
    · rintro _ ⟨r, rfl⟩
      exact U.lambda_inverse_qInt_mem r
    · change Good (IsLocalization.mk' L 1 (1 : scalarDenoms A))
      rw [IsLocalization.mk'_one]
      exact hnum 1
    · intro a b ha hb h₁ h₂
      have he : (⟨a * b, mul_mem ha hb⟩ : scalarDenoms A) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [he, ← one_mul (1 : A), IsLocalization.mk'_mul]
      exact hmul _ _ h₁ h₂
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (scalarDenoms A) z
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact hmul _ _ (hnum x) (hinv s) n

private theorem exists_scalarLambda_map : ∃ Λ : PreLambdaStructure L, Λ.IsSpecial ∧
    ∀ n z, τ (Λ.lambda n z) = (Λ').lambda n (τ z) := by
  classical
  let op n z := (U.powerLambda_mem_scalar n z).choose
  have hop n z : τ (op n z) = (Λ').lambda n (τ z) :=
    (U.powerLambda_mem_scalar n z).choose_spec
  let Λ : PreLambdaStructure L :=
    { lambda := op
      lambda_zero := fun z ↦ U.localization_injective (by rw [hop, (Λ').lambda_zero, map_one])
      lambda_one := fun z ↦ U.localization_injective (by rw [hop, (Λ').lambda_one])
      lambda_add := fun n x y ↦ U.localization_injective (by
        simp only [hop, map_add, map_sum, map_mul, (Λ').lambda_add]) }
  let f : PreLambdaHom Λ Λ' := ⟨τ, hop⟩
  exact ⟨Λ, U.powerLambda_spec.1.of_injective f U.localization_injective, hop⟩

private theorem eq_scalarLambda {Λ₁ Λ₂ : PreLambdaStructure L}
    (h₁ : Λ₁.IsSpecial) (h₂ : Λ₂.IsSpecial)
    (h₁' : ∀ n a, Λ₁.lambda n (ι a) = ι (U.lambda.lambda n a))
    (h₂' : ∀ n a, Λ₂.lambda n (ι a) = ι (U.lambda.lambda n a)) :
    Λ₁ = Λ₂ := by
  let f₁ : PreLambdaHom U.lambda Λ₁ := ⟨ι, fun n a ↦ (h₁' n a).symm⟩
  let f₂ : PreLambdaHom U.lambda Λ₂ := ⟨ι, fun n a ↦ (h₂' n a).symm⟩
  have hψ (n : ℕ) (z : L) : Λ₁.adams n z = Λ₂.adams n z := by
    by_cases hn : n = 0
    · rw [hn, Λ₁.adams_zero, Λ₂.adams_zero]
    have he : h₁.adamsRingHom hn = h₂.adamsRingHom hn := by
      apply IsLocalization.ringHom_ext (scalarDenoms A)
      ext a
      simpa only [RingHom.comp_apply, h₁.coe_adamsRingHom, h₂.coe_adamsRingHom, f₁, f₂,
        PreLambdaHom.coe_mk] using
        (f₁.map_adams n a).symm.trans (f₂.map_adams n a)
    simpa only [h₁.coe_adamsRingHom, h₂.coe_adamsRingHom] using DFunLike.congr_fun he z
  ext n z
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, Λ₁.lambda_zero, Λ₂.lambda_zero]
    have hs : (∑ i ∈ Finset.Ico 1 n, (-1 : L) ^ (i + 1) * Λ₁.lambda i z * Λ₁.adams (n - i) z) =
        ∑ i ∈ Finset.Ico 1 n, (-1 : L) ^ (i + 1) * Λ₂.lambda i z * Λ₂.adams (n - i) z := by
      exact Finset.sum_congr rfl (fun i hi ↦ by rw [ih i (Finset.mem_Ico.mp hi).2, hψ])
    have hrec₁ := Λ₁.adams_eq_sum n z
    have hrec₂ := Λ₂.adams_eq_sum n z
    rw [hψ, hs] at hrec₁
    have he := add_left_cancel (hrec₁.symm.trans hrec₂)
    simp only [mul_assoc] at he
    have hmul := (isUnit_neg_one.pow (n + 1)).mul_left_cancel he
    let : Module.Flat S A := U.flat
    have hreg := Module.Flat.isSMulRegular_of_isRegular (M := L)
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hn : (n : S) ≠ 0))
    exact hreg (by simpa only [Algebra.smul_def, map_natCast] using hmul)

end


/-- Paper: Complete Proposition A.2.3.12, p. 464. The smaller localization also carries the
special λ-structure extending A. -/
theorem existsUnique_scalarLambda : ∃! Λ : PreLambdaStructure L, Λ.IsSpecial ∧
    ∀ j x, Λ.lambda j (ι x) = ι (U.lambda.lambda j x) := by
  obtain ⟨Λ, hs, hmap⟩ := U.exists_scalarLambda_map
  have hext (n : ℕ) (a : A) : Λ.lambda n (ι a) = ι (U.lambda.lambda n a) := by
    apply U.localization_injective
    rw [hmap, toPowerLocalization_numerator, toPowerLocalization_numerator, U.powerLambda_spec.2]
  exact ⟨Λ, ⟨hs, hext⟩, fun Λ' hΛ' ↦ U.eq_scalarLambda hΛ'.1 hs hΛ'.2 hext⟩

section

private theorem qInt_mul_qInt_power (r j : ℕ) :
    qInt r * QCrys.qInteger (Polynomial.X ^ r : S) j = qInt (r * j) := by
  have hh : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hbase (k : ℕ) : qInt k * h = Polynomial.X ^ k - 1 :=
    qInt_mul_parameter (RingHom.id S) k
  apply mul_right_cancel₀ hh
  calc
    _ = QCrys.qInteger (Polynomial.X ^ r : S) j * (qInt r * h) := by ac_rfl
    _ = _ := by rw [hbase, QCrys.qInteger_mul_sub_one, ← pow_mul, hbase]

end


/-- Paper: Complete Proposition A.2.3.12, p. 464. Adams operations send [j]q to
[rj]q/[r]q in the localization of the positive q-integers. -/
theorem adams_qInt {r j : ℕ} (_hr : 0 < r) (_hj : 0 < j) :
    Q r * U.existsUnique_scalarLambda.exists.choose.adams r (Q j) = Q (r * j) := by
  let Λ := U.existsUnique_scalarLambda.exists.choose
  have hs := U.existsUnique_scalarLambda.exists.choose_spec
  let f : PreLambdaHom U.lambda Λ := ⟨ι, fun n a ↦ (hs.2 n a).symm⟩
  have hmap : ι (U.lambda.adams r (algebraMap S A (qInt j))) = Λ.adams r (Q j) := by
    simpa only [f, PreLambdaHom.coe_mk] using f.map_adams r (algebraMap S A (qInt j))
  have hadams : U.lambda.adams r (algebraMap S A (qInt j)) =
      algebraMap S A (QCrys.qInteger (Polynomial.X ^ r : S) j) := by
    rw [← U.special.coe_adamsRingHom _hr.ne', qInt_eq_sum, QCrys.qInteger_eq_sum]
    simp only [map_sum, map_pow, U.special.coe_adamsRingHom, U.adams_q r _hr.ne']
  change Q r * Λ.adams r (Q j) = _
  rw [← hmap, hadams, ← map_mul, ← map_mul, qInt_mul_qInt_power]

section

private theorem scalarLambda_maps (n : ℕ) (z : L) :
    toPowerLocalization A (U.existsUnique_scalarLambda.exists.choose.lambda n z) =
      U.powerLambda.lambda n (toPowerLocalization A z) := by
  obtain ⟨Λ, hs, hmap⟩ := U.exists_scalarLambda_map
  have hext (k : ℕ) (a : A) : Λ.lambda k (ι a) = ι (U.lambda.lambda k a) := by
    apply U.localization_injective
    rw [hmap, toPowerLocalization_numerator, toPowerLocalization_numerator, U.powerLambda_spec.2]
  have hchoose := U.existsUnique_scalarLambda.exists.choose_spec
  have he := U.eq_scalarLambda hchoose.1 hs hchoose.2 hext
  rw [he, hmap]

end


/-- Paper: Complete Proposition A.2.3.12, p. 464. The recursion may be applied to any z ∈ L,
in particular a corrected power. -/
theorem power_rec_localized (z : L) {k : ℕ} (_hk : 0 < k) :
    let Λ := U.existsUnique_scalarLambda.exists.choose
    Q k * U.power k z =
      ∑ j ∈ Finset.Icc 1 k, ι hA ^ (j - 1) * Λ.lambda j z * U.power (k - j) z := by
  dsimp only
  let L' := Localization (powerDenoms A)
  let ι' := algebraMap A L'
  let f := ι'.comp (algebraMap S A)
  let τ := toPowerLocalization A
  let v := IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩
  let Λ := U.powerLambda
  let b := τ z * v
  have hv : f h * v = 1 := by
    show (algebraMap A L') hA * IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩ = 1
    simpa only [map_one] using IsLocalization.mk'_spec' L' 1 ⟨hA, h_mem_powerDenoms A⟩
  have hparam : f Polynomial.X = f h + 1 := by rw [h, map_sub, map_one, sub_add_cancel]
  have hb : f Polynomial.X ^ 1 * b = τ z + b := by
    rw [pow_one, hparam, add_mul, one_mul]
    congr 1
    show f h * (τ z * v) = τ z
    rw [mul_left_comm, hv, mul_one]
  have hrec := lambda_q_shift Λ U.powerLambda_spec.1 f U.powerLambda_q_line 1 k (τ z) b hb
  rw [Nat.one_mul] at hrec
  apply U.localization_injective
  simp only [map_mul, map_pow, map_sum, toPowerLocalization_numerator, U.scalarLambda_maps,
    U.power_spec, powerInL']
  change f (qInt k) * (f h ^ k * Λ.lambda k b) =
    ∑ j ∈ Finset.Icc 1 k, f h ^ (j - 1) * Λ.lambda j (τ z) * (f h ^ (k - j) * Λ.lambda (k - j) b)
  have hpow : f h ^ k = f h ^ (k - 1) * f h := by
    rw [← pow_succ, Nat.sub_add_cancel _hk]
  calc
    _ = f h ^ (k - 1) * ((f (qInt k) * f h) * Λ.lambda k b) := by rw [hpow]; ring
    _ = _ := by
      rw [hrec, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hdeg : j - 1 + (k - j) = k - 1 := by have := Finset.mem_Icc.mp hj; omega
      rw [← hdeg, pow_add]
      ac_rfl

/-- Paper: Complete (A.2.3.14), p. 465. Specialization of the actual operation on L
also applies when z is itself a corrected power. -/
theorem specialize_power_localized (z : L) (k : ℕ) :
    specialize A (algebraMap L _ (U.power k z)) =
      rationalGamma k (specialize A (algebraMap L _ z)) := by
  let Λ := U.existsUnique_scalarLambda.exists.choose
  refine specialize_of_rec z (fun j ↦ Λ.lambda j z) (fun j ↦ U.power j z)
    (U.power_zero z) (Λ.lambda_one z) (fun n ↦ ?_) k
  exact U.power_rec_localized z (Nat.succ_pos n)

section

private theorem aeval_int {σ B : Type*} [CommRing B] [Algebra ℤ B]
    (g : σ → B) (p : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g p = MvPolynomial.eval₂ (Int.castRingHom B) g p := by
  rw [MvPolynomial.aeval_def, RingHom.ext_int (algebraMap ℤ B) (Int.castRingHom B)]

private theorem map_aeval_int {σ B C : Type*} [CommRing B] [CommRing C]
    [Algebra ℤ B] [Algebra ℤ C]
    (f : B →+* C) (g : σ → B) (p : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i ↦ f (g i)) p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)]
  rfl

private theorem aeval_weighted_scaling {σ B : Type*} [CommRing B] [Algebra ℤ B]
    {w : σ → ℕ} {p : MvPolynomial σ ℤ} {n : ℕ} (hp : p.IsWeightedHomogeneous w n)
    (a : B) (g : σ → B) :
    MvPolynomial.aeval (fun i ↦ a ^ w i * g i) p = a ^ n * MvPolynomial.aeval g p := by
  calc
    _ = ∑ d ∈ p.support, MvPolynomial.aeval (fun i ↦ a ^ w i * g i)
        (MvPolynomial.monomial d (p.coeff d)) := by rw [← map_sum, ← p.as_sum]
    _ = ∑ d ∈ p.support, a ^ n * MvPolynomial.aeval g (MvPolynomial.monomial d (p.coeff d)) := by
      refine Finset.sum_congr rfl (fun d hd ↦ ?_)
      rw [aeval_scaled_monomial, hp (MvPolynomial.mem_support_iff.mp hd)]
    _ = _ := by rw [← Finset.mul_sum, ← map_sum, ← p.as_sum]

end


/-- Paper: Complete Proposition A.2.3.12, p. 464. The scalar identity evaluates the universal
product polynomial. Tau Ceti variable r stands for exterior degree r+1. -/
theorem power_scalar (x : A) (_hx : x ∈ I) (c : A) (n : ℕ) :
    P n (c * x) = MvPolynomial.aeval
      (Sum.elim (fun r ↦ ι (U.lambda.lambda (r + 1) c)) (fun r ↦ P (r + 1) x))
      (lambdaProductPoly n) := by
  let L' := Localization (powerDenoms A)
  let τ := toPowerLocalization A
  let ι' := algebraMap A L'
  let Λ := U.powerLambda
  let t := ι' hA
  let v := IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩
  let b := ι' x * v
  let w := Sum.elim (fun _ : ℕ ↦ 0) (fun i : ℕ ↦ i + 1)
  let g := Sum.elim (fun i : ℕ ↦ Λ.lambda (i + 1) (ι' c)) (fun i : ℕ ↦ Λ.lambda (i + 1) b)
  have he : (fun i ↦ τ (Sum.elim (fun r ↦ ι (U.lambda.lambda (r + 1) c))
      (fun r ↦ P (r + 1) x) i)) = fun i ↦ t ^ w i * g i := by
    funext i
    rcases i with (i | i)
    · simp only [w, g, Sum.elim_inl, pow_zero, one_mul]
      rw [toPowerLocalization_numerator, U.powerLambda_spec.2]
    · simp only [τ, w, g, Sum.elim_inr, U.power_spec, powerInL', toPowerLocalization_numerator]
      rfl
  apply U.localization_injective
  rw [map_aeval_int, he, aeval_weighted_scaling (productPoly_weights n).2]
  simp only [U.power_spec, powerInL', toPowerLocalization_numerator, map_mul]
  show t ^ n * Λ.lambda n (ι' c * ι' x * v) = t ^ n * MvPolynomial.aeval g _
  rw [mul_assoc, U.powerLambda_spec.1.lambda_mul]
  simp only [aeval_int, g, Λ, b]

section

private theorem power_rec_split (x : A) (hx : x ∈ I) (k : ℕ) (hk : 1 ≤ k) :
    Q k * P k x = ι x * P (k - 1) x +
      ∑ j ∈ Finset.Icc 2 k, ι (hA ^ (j - 1) * U.lambda.lambda j x) * P (k - j) x := by
  have hi : insert 1 (Finset.Icc 2 k) = Finset.Icc 1 k :=
    Finset.insert_Icc_succ_left_eq_Icc hk
  have hnot : 1 ∉ Finset.Icc 2 k := fun hmem ↦ Nat.not_ofNat_le_one (Finset.mem_Icc.mp hmem).1
  rw [U.power_rec x hx hk, ← hi, Finset.sum_insert hnot]
  simp only [Nat.sub_self, pow_zero, one_mul, U.lambda.lambda_one]

end


/-- Paper: Complete Proposition A.2.3.12, p. 464. Product recurrence, with both correction sums
starting at two and the second subtracted. -/
theorem power_product (x : A) (_hx : x ∈ I) (m n : ℕ) (_hm : 1 ≤ m) :
    let s := fun j ↦ P j x
    Q m * s m * s n = Q (n + 1) * s (m - 1) * s (n + 1) +
      (∑ j ∈ Finset.Icc 2 m, ι (hA ^ (j - 1) * U.lambda.lambda j x) * s (m - j) * s n) -
      ∑ j ∈ Finset.Icc 2 (n + 1), ι (hA ^ (j - 1) * U.lambda.lambda j x) * s (m - 1) * s (n + 1 - j) :=
  by
  dsimp only
  have hm := congrArg (fun z : L ↦ z * P n x) (U.power_rec_split x _hx m _hm)
  have hn := congrArg (fun z : L ↦ P (m - 1) x * z)
    (U.power_rec_split x _hx (n + 1) (Nat.succ_pos n))
  simp only [add_mul, Finset.sum_mul] at hm
  simp only [mul_add, Finset.mul_sum, Nat.add_sub_cancel] at hn
  rw [hm]
  have hleft : P (m - 1) x * (ι x * P n x) = ι x * P (m - 1) x * P n x := by ring
  have hright : P (m - 1) x * (Q (n + 1) * P (n + 1) x) =
      Q (n + 1) * P (m - 1) x * P (n + 1) x := by ring
  simp only [hleft, hright] at hn
  have hs : (∑ j ∈ Finset.Icc 2 (n + 1),
      P (m - 1) x * (ι (hA ^ (j - 1) * U.lambda.lambda j x) * P (n + 1 - j) x)) =
      ∑ j ∈ Finset.Icc 2 (n + 1),
        ι (hA ^ (j - 1) * U.lambda.lambda j x) * P (m - 1) x * P (n + 1 - j) x := by
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hs] at hn
  rw [hn]
  abel

section

private theorem eval_iteration_power (x : A) (r m : ℕ) :
    let L' := Localization (powerDenoms A)
    let t := algebraMap A L' hA
    let b := algebraMap A L' x * IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩
    toPowerLocalization A (MvPolynomial.aeval (fun i ↦ P (i + 1) x) (lambdaIterationPoly r m)) =
      t ^ (r * m) * U.powerLambda.lambda r (U.powerLambda.lambda m b) := by
  dsimp only
  rw [map_aeval_int]
  simp only [U.power_spec, powerInL', toPowerLocalization_numerator]
  rw [aeval_weighted_scaling (iterationPoly_weight r m), U.powerLambda_spec.1.lambda_lambda]
  simp only [aeval_int]

end


/-- Paper: Complete Proposition A.2.3.12, p. 464. The h-prefactor in the composition law has
exponent n(m−1). The iteration polynomial takes the actual corrected powers as inputs. -/
theorem power_comp (x : A) (_hx : x ∈ I) (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    ι hA ^ (n * (m - 1)) * U.power n (P m x) =
      MvPolynomial.aeval (Sum.elim (fun r ↦ ι (U.lambda.lambda (r + 1) (hA ^ (m - 1))))
        (fun r ↦ MvPolynomial.aeval (fun i ↦ P (i + 1) x) (lambdaIterationPoly (r + 1) m)))
        (lambdaProductPoly n) := by
  let L' := Localization (powerDenoms A)
  let τ := toPowerLocalization A
  let ι' := algebraMap A L'
  let t := ι' hA
  let v := IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩
  let b := ι' x * v
  let Λ := U.powerLambda
  let a := ι' (hA ^ (m - 1))
  let w := Sum.elim (fun _ : ℕ ↦ 0) (fun i : ℕ ↦ i + 1)
  let g := Sum.elim (fun i : ℕ ↦ Λ.lambda (i + 1) a)
    (fun i : ℕ ↦ Λ.lambda (i + 1) (Λ.lambda m b))
  have he : (fun i ↦ τ (Sum.elim (fun r ↦ ι (U.lambda.lambda (r + 1) (hA ^ (m - 1))))
      (fun r ↦ MvPolynomial.aeval (fun j ↦ P (j + 1) x)
        (lambdaIterationPoly (r + 1) m)) i)) = fun i ↦ (t ^ m) ^ w i * g i := by
    funext i
    rcases i with (i | i)
    · simp only [w, g, Sum.elim_inl, pow_zero, one_mul]
      rw [toPowerLocalization_numerator, U.powerLambda_spec.2]
    · simp only [τ, w, g, Sum.elim_inr, U.eval_iteration_power, ← pow_mul, Nat.mul_comm (i + 1) m]
      rfl
  have htv : t * v = 1 := by
    simpa only [map_one] using IsLocalization.mk'_spec' L' 1 ⟨hA, h_mem_powerDenoms A⟩
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel _hm
  have ha : a = t ^ (m - 1) := map_pow ι' _ _
  have hz : (t ^ m * Λ.lambda m b) * v = a * Λ.lambda m b := by
    conv_lhs => enter [1, 1, 2]; rw [← hm]
    rw [ha, pow_succ]
    calc
      _ = (t ^ (m - 1) * Λ.lambda m b) * (t * v) := by ring
      _ = _ := by rw [htv, mul_one]
  have hdeg : n * (m - 1) + n = m * n := by
    calc
      _ = n * (m - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [hm, Nat.mul_comm]
  apply U.localization_injective
  rw [map_aeval_int, he, aeval_weighted_scaling (productPoly_weights n).2]
  simp only [map_mul, map_pow, toPowerLocalization_numerator, U.power_spec, powerInL']
  show t ^ (n * (m - 1)) * (t ^ n * Λ.lambda n ((t ^ m * Λ.lambda m b) * v)) =
    (t ^ m) ^ n * MvPolynomial.aeval g (lambdaProductPoly n)
  rw [hz, ← mul_assoc (t ^ (n * (m - 1))), ← pow_add, hdeg, ← pow_mul,
    U.powerLambda_spec.1.lambda_mul]
  simp only [aeval_int, g, Λ]

/-- Paper: Complete Lemma A.2.3.13, p. 464. The quadratic corrected power has the positive hlambda² term. -/
theorem power_two (x : A) (_hx : x ∈ I) :
    Q 2 * P 2 x = ι (x ^ 2 + hA * U.lambda.lambda 2 x) := by
  have h := U.power_rec_split x _hx 2 (by decide)
  have hi : Finset.Icc (2 : ℕ) 2 = {2} := Finset.Icc_self 2
  rw [hi, Finset.sum_singleton] at h
  simp only [Nat.reduceSub, U.power_one, U.power_zero, pow_one, mul_one,
    pow_two, map_add, map_mul] at h ⊢
  exact h


/-- Paper: Complete Lemma A.2.3.13, p. 464. The quadratic scalar law includes the second Adams operation. -/
theorem power_two_scalar (x : A) (_hx : x ∈ I) (c : A) :
    P 2 (c * x) = ι (U.lambda.adams 2 c) * P 2 x + ι (U.lambda.lambda 2 c * x ^ 2) := by
  have hcx : c * x ∈ I := Ideal.mul_mem_left _ c _hx
  apply (qInt_unit (A := A) 2 (by decide)).mul_left_cancel
  rw [U.power_two (c * x) hcx, mul_add, mul_left_comm (Q 2), U.power_two x _hx]
  rw [U.lambda.adams_two, U.special.lambda_mul, lambdaProductPoly_two]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
    Sum.elim_inl, Sum.elim_inr, Nat.zero_add, Nat.reduceAdd, U.lambda.lambda_one]
  rw [qInt_two_local]
  ring

/-- Paper: Complete Lemma A.2.3.13, p. 464. The cubic numerator after multiplication by [3]q!. -/
theorem power_three (x : A) (_hx : x ∈ I) :
    ι (algebraMap S A (d 3)) * P 3 x = ι (x ^ 3) +
      (1 + Q 2) * ι (hA * x * U.lambda.lambda 2 x) + Q 2 * ι (hA ^ 2 * U.lambda.lambda 3 x) :=
  by
  have h := U.power_rec_split x _hx 3 (by decide)
  have hi : Finset.Icc (2 : ℕ) 3 = insert 2 {3} := by decide
  rw [hi, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [Nat.reduceSub, U.power_one, U.power_zero, pow_one, mul_one, map_mul] at h
  have hd : d 3 = qInt 2 * qInt 3 := by
    simp only [d_eq_prod, Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd,
      qInt_eq_sum 1, Finset.sum_range_one, pow_zero, one_mul]
  rw [hd, map_mul, map_mul, mul_assoc, h]
  simp only [map_pow, map_mul, mul_add, add_mul]
  have htwo := U.power_two x _hx
  simp only [map_add, map_mul, map_pow] at htwo
  linear_combination (ι x) * htwo

end Presentation

section Rational
variable {T : Type*} [CommRing T]

/-- Paper: Complete (A.2.3.14), p. 465. Scalar law in the rational special fibre. -/
theorem rationalGamma_scalar (c x : T ⊗[ℤ] ℚ) (n : ℕ) :
    rationalGamma n (c * x) = c ^ n * rationalGamma n x := by
  simp only [rationalGamma, mul_pow, mul_assoc]

/-- Paper: Complete (A.2.3.14), p. 465. Product law in the rational special fibre. -/
theorem rationalGamma_mul (x : T ⊗[ℤ] ℚ) (m n : ℕ) :
    rationalGamma m x * rationalGamma n x = (m + n).choose m * rationalGamma (m + n) x := by
  let f : ℚ →+* T ⊗[ℤ] ℚ := Algebra.TensorProduct.includeRight.toRingHom
  have hchoose : ((m + n).choose m : ℚ) * (m.factorial : ℚ) * (n.factorial : ℚ) =
      ((m + n).factorial : ℚ) := by
    simpa only [Nat.add_comm, mul_right_comm] using
      (show (((n + m).choose m : ℕ) : ℚ) * (n.factorial : ℚ) * (m.factorial : ℚ) =
        ((n + m).factorial : ℚ) by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n m)
  have hf : (m.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ =
      ((m + n).choose m : ℚ) * ((m + n).factorial : ℚ)⁻¹ := by
    field_simp
    linear_combination -hchoose
  have he := congrArg f hf
  simp only [map_mul, map_natCast] at he
  show (x ^ m * f _) * (x ^ n * f _) = _ * (x ^ (m + n) * f _)
  rw [pow_add]
  calc
    _ = x ^ m * x ^ n * (f (m.factorial : ℚ)⁻¹ * f (n.factorial : ℚ)⁻¹) := by ring
    _ = _ := by rw [he]; ring

/-- Paper: Complete (A.2.3.14), p. 465. Iteration in the rational fibre, with the factorial
coefficient computed in ℚ. -/
theorem rationalGamma_comp (x : T ⊗[ℤ] ℚ) (m n : ℕ) :
    rationalGamma n (rationalGamma m x) =
      ((1 : T) ⊗ₜ[ℤ] ((m * n).factorial / ((n.factorial : ℚ) * (m.factorial : ℚ) ^ n))) *
        rationalGamma (m * n) x := by
  let f : ℚ →+* T ⊗[ℤ] ℚ := Algebra.TensorProduct.includeRight.toRingHom
  have hf : f (m.factorial : ℚ)⁻¹ ^ n * f (n.factorial : ℚ)⁻¹ =
      f ((m * n).factorial / ((n.factorial : ℚ) * (m.factorial : ℚ) ^ n)) *
        f ((m * n).factorial : ℚ)⁻¹ := by
    rw [← map_pow, ← map_mul, ← map_mul]
    congr 1
    rw [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    have hn : ((m * n).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hn]
  show (x ^ m * f (m.factorial : ℚ)⁻¹) ^ n * f (n.factorial : ℚ)⁻¹ =
    f ((m * n).factorial / ((n.factorial : ℚ) * (m.factorial : ℚ) ^ n)) *
      (x ^ (m * n) * f ((m * n).factorial : ℚ)⁻¹)
  rw [mul_pow, ← pow_mul, mul_assoc, hf]
  ring

/-- Paper: Complete (A.2.3.14), p. 465. The quadratic operation on the rational fibre of
the base vanishes on zero and takes one to the nonzero element 1/2. -/
theorem rationalGamma_witness :
    rationalGamma (T := ℤ) 2 0 = 0 ∧ 2 * rationalGamma (T := ℤ) 2 1 = 1 ∧
      rationalGamma (T := ℤ) 2 1 ≠ 0 := by
  have hzero : rationalGamma (T := ℤ) 2 0 = 0 := by
    rw [rationalGamma, zero_pow (by decide), zero_mul]
  have hone : 2 * rationalGamma (T := ℤ) 2 1 = 1 := by
    have hs := Presentation.rationalGamma_succ (T := ℤ) 1 1
    have hγ : rationalGamma (T := ℤ) 1 1 = 1 := by
      rw [rationalGamma, one_pow, one_mul, Nat.factorial_one, Nat.cast_one, inv_one,
        Algebra.TensorProduct.one_def]
    simpa only [Nat.cast_one, one_add_one_eq_two, one_mul, hγ] using hs
  refine ⟨hzero, hone, fun he ↦ ?_⟩
  rw [he, mul_zero] at hone
  let e := Algebra.TensorProduct.lid ℤ ℚ
  exact zero_ne_one (show (0 : ℚ) = 1 by simpa only [map_zero, map_one] using congrArg e hone)

end Rational
end Masullo.ADI
