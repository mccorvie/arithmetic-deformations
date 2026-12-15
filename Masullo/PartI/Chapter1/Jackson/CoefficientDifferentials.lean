module

public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
public import TauCeti.Algebra.Ring.QInteger
import Masullo.PartI.Chapter1.Jackson.CoefficientDifferentials_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §5.1. Jackson differentiation in a fixed polynomial coordinate. -/

public section
noncomputable section
namespace Masullo.ADII

local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S

variable {e : ℕ}

/-- Paper: Complete §I.1.5.1. In toric coordinates each prime Adams operation raises
each variable to its prime power. Its action on q is part of the ambient data. -/
@[expose] def Ambient.IsToric (L : Ambient P[e]) : Prop :=
  ∀ (p : Nat.Primes) (i : Fin e), L.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val

/-- Paper: Complete §I.1.5.1. Scale the chosen variable by q and fix all other variables and S. -/
@[expose] def jacksonShift (i : Fin e) : P[e] →ₐ[S] P[e] :=
  MvPolynomial.aeval fun j => if j = i then MvPolynomial.C Polynomial.X * MvPolynomial.X j
    else MvPolynomial.X j

/-- Paper: Complete §I.1.5.1. Lower the chosen exponent and multiply by its q-integer.
The q-integer of zero kills monomials independent of the variable. -/
@[expose] def jacksonPolynomial (i : Fin e) : P[e] →ₗ[S] P[e] :=
  (Finsupp.lsum S fun m : Fin e →₀ ℕ =>
    qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv S).toLinearMap

section

private theorem jacksonPolynomial_monomial (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a := by
  exact Finsupp.lsum_single S (fun d : Fin e →₀ ℕ =>
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem jacksonShift_C (i : Fin e) (a : S) :
    jacksonShift i (MvPolynomial.C a) = MvPolynomial.C a :=
  (jacksonShift i).commutes a

private theorem jacksonShift_X (i j : Fin e) :
    jacksonShift i (MvPolynomial.X j) =
      if j = i then MvPolynomial.C Polynomial.X * MvPolynomial.X j else MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

private theorem jacksonShift_monomial (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    jacksonShift i (MvPolynomial.monomial m a) =
      MvPolynomial.C (Polynomial.X ^ m i) * MvPolynomial.monomial m a := by
  classical
  conv_lhs => rw [MvPolynomial.monomial_eq, map_mul, jacksonShift_C, Finsupp.prod, map_prod]
  have hp (j : Fin e) : jacksonShift i (MvPolynomial.X j) ^ m j =
      (if j = i then MvPolynomial.C (Polynomial.X ^ m j) else 1) *
        (MvPolynomial.X j : P[e]) ^ m j := by
    by_cases hj : j = i
    · simp only [jacksonShift_X, hj, ite_true, mul_pow, map_pow]
    · simp only [jacksonShift_X, hj, ite_false, one_mul]
  simp_rw [map_pow, hp]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', MvPolynomial.prod_X_pow_eq_monomial]
  have hi : (if i ∈ m.support then MvPolynomial.C (Polynomial.X ^ m i) else 1) =
      (MvPolynomial.C (Polynomial.X ^ m i) : P[e]) := by
    by_cases hs : i ∈ m.support
    · simp only [hs, ite_true]
    · simp only [hs, ite_false, Finsupp.notMem_support_iff.mp hs, pow_zero, map_one]
  rw [hi, MvPolynomial.monomial_eq, Finsupp.prod, MvPolynomial.prod_X_pow_eq_monomial]
  rw [← map_pow]
  calc
    _ = (MvPolynomial.C a * MvPolynomial.monomial m 1) *
        MvPolynomial.C (Polynomial.X ^ m i) := by rw [MvPolynomial.C_1, one_mul]; ring
    _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one, mul_comm]

end

/-- Paper: Complete §I.1.5.1. Multiplication by hTᵢ recovers the coordinate difference. -/
theorem jacksonPolynomial_difference (i : Fin e) (b : P[e]) :
    MvPolynomial.C h * MvPolynomial.X i * jacksonPolynomial i b = jacksonShift i b - b := by
  induction b using MvPolynomial.induction_on' with
  | add b c hb hc =>
    rw [map_add, mul_add, hb, hc, map_add, add_sub_add_comm]
  | monomial m a =>
    rw [jacksonPolynomial_monomial, jacksonShift_monomial]
    have hq : qInt (m i) * h = Polynomial.X ^ m i - 1 :=
      by rw [qInt_eq_sum, ← TauCeti.QCrys.qInteger_eq_sum, h, TauCeti.QCrys.qInteger_mul_sub_one]
    rw [show MvPolynomial.C (Polynomial.X ^ m i) * MvPolynomial.monomial m a -
        MvPolynomial.monomial m a =
        MvPolynomial.C (Polynomial.X ^ m i - 1) * MvPolynomial.monomial m a by
      rw [map_sub, sub_mul, map_one, one_mul], ← hq]
    by_cases hz : m i = 0
    · simp only [hz, show qInt 0 = 0 by rw [qInt_eq_sum, Finset.range_zero, Finset.sum_empty], zero_smul,
        zero_mul, map_zero, mul_zero]
    · have hm : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hz)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
      calc
        _ = MvPolynomial.C (qInt (m i)) * MvPolynomial.C h *
              (MvPolynomial.monomial (m - Finsupp.single i 1) a * MvPolynomial.X i) := by ring
        _ = _ := by rw [← pow_one (MvPolynomial.X i : P[e]), ← MvPolynomial.monomial_add_single,
          tsub_add_cancel_of_le hm]

section

private theorem jackson_factor_ne_zero (i : Fin e) :
    MvPolynomial.C h * (MvPolynomial.X i : P[e]) ≠ 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  exact mul_ne_zero (fun he => hh ((MvPolynomial.C_injective _ _) (he.trans (map_zero _).symm)))
    (MvPolynomial.X_ne_zero i)

end

/-- Paper: Complete §I.1.5.1. The shift acts on the first factor in the twisted Leibniz rule. -/
theorem jacksonPolynomial_mul (i : Fin e) (b c : P[e]) :
    jacksonPolynomial i (b * c) = jacksonPolynomial i b * c + jacksonShift i b * jacksonPolynomial i c := by
  apply mul_left_cancel₀ (jackson_factor_ne_zero i)
  rw [jacksonPolynomial_difference, map_mul, mul_add,
    ← mul_assoc, jacksonPolynomial_difference]
  rw [mul_left_comm, jacksonPolynomial_difference]
  ring

/-- Paper: Complete §I.1.5.1. The derivative of the n-th power is [n]q times the
preceding power, including the constant at n = 0. -/
theorem jacksonPolynomial_X_pow (i : Fin e) (n : ℕ) :
    jacksonPolynomial i (MvPolynomial.X i ^ n) =
      MvPolynomial.C (qInt n) * MvPolynomial.X i ^ (n - 1) := by
  simp only [MvPolynomial.X_pow_eq_monomial, jacksonPolynomial_monomial,
    Finsupp.single_eq_same, ← Finsupp.single_tsub, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The toric Adams operation commutes with the shift
because it raises both q and each coordinate to their p-th powers. -/
theorem jacksonShift_adams (L : Ambient P[e]) (toric : L.IsToric) (p : Nat.Primes) (i : Fin e) :
    Function.Commute (jacksonShift i) (L.lambda.adams p.val) := by
  let A := L.special.adamsRingHom p.property.ne_zero
  have hA (x : P[e]) : A x = L.lambda.adams p.val x :=
    congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x
  have hq : A (MvPolynomial.C Polynomial.X) = (MvPolynomial.C Polynomial.X : P[e]) ^ p.val :=
    (hA _).trans (L.adams_q p.val p.property.ne_zero)
  have hx (j : Fin e) : A (MvPolynomial.X j) = MvPolynomial.X j ^ p.val :=
    (hA _).trans (toric p j)
  have he : (jacksonShift i).toRingHom.comp A = A.comp (jacksonShift i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · have hc : ((jacksonShift i).toRingHom.comp A).comp MvPolynomial.C =
          (A.comp (jacksonShift i).toRingHom).comp MvPolynomial.C := by
        apply Polynomial.ringHom_ext
        · intro z
          have hz : Polynomial.C z = (z : S) := map_intCast Polynomial.C z
          rw [hz, map_intCast, map_intCast]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            hq, jacksonShift_C, map_pow]
      exact DFunLike.congr_fun hc
    · intro j
      by_cases hj : j = i <;>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hx,
          map_pow, jacksonShift_X, hj, ite_true, ite_false, map_mul, hq, mul_pow]
  intro b
  rw [← hA, ← hA]
  exact DFunLike.congr_fun he b

/-- Paper: Complete Equation (I.1.5.1.2), p. 40. The chain rule for toric prime Adams operations. -/
theorem jacksonPolynomial_adams (L : Ambient P[e]) (toric : L.IsToric)
    (p : Nat.Primes) (i : Fin e) (b : P[e]) :
    jacksonPolynomial i (L.lambda.adams p.val b) =
      MvPolynomial.C (qInt p.val) * MvPolynomial.X i ^ (p.val - 1) *
        L.lambda.adams p.val (jacksonPolynomial i b) := by
  let A := L.special.adamsRingHom p.property.ne_zero
  have hA : (A : P[e] → P[e]) = L.lambda.adams p.val :=
    L.special.coe_adamsRingHom p.property.ne_zero
  rw [← hA]
  have hq : A (MvPolynomial.C Polynomial.X) = (MvPolynomial.C Polynomial.X : P[e]) ^ p.val :=
    (congrFun hA _).trans (L.adams_q p.val p.property.ne_zero)
  have hX : A (MvPolynomial.X i) = MvPolynomial.X i ^ p.val :=
    (congrFun hA _).trans (toric p i)
  have hh : A (MvPolynomial.C h) = MvPolynomial.C h * MvPolynomial.C (qInt p.val) := by
    have hgeom : h * qInt p.val = Polynomial.X ^ p.val - 1 := by
      rw [qInt_eq_sum, h, mul_geom_sum]
    rw [← map_mul MvPolynomial.C, hgeom]
    simp only [h, map_sub, map_pow, map_one, hq]
  have hdiff := congrArg A (jacksonPolynomial_difference i b)
  rw [map_mul, map_mul, map_sub, hh, hX] at hdiff
  have hcomm := jacksonShift_adams L toric p i b
  rw [← hA] at hcomm
  apply mul_left_cancel₀ (jackson_factor_ne_zero i)
  rw [jacksonPolynomial_difference, hcomm, ← hdiff]
  have hp : p.val = p.val - 1 + 1 := (Nat.sub_add_cancel p.property.one_lt.le).symm
  have hxpow : (MvPolynomial.X i : P[e]) ^ p.val =
      MvPolynomial.X i ^ (p.val - 1) * MvPolynomial.X i := by
    conv_lhs => rw [hp, pow_succ]
  rw [hxpow]
  ring

section Fractions

variable (L : Ambient P[e])

section

private theorem jackson_adams_scalar (p : Nat.Primes) (a : S) :
    ∃ b : S, L.lambda.adams p.val (MvPolynomial.C a) = MvPolynomial.C b := by
  let A := L.special.adamsRingHom p.property.ne_zero
  let F : S →+* S := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ p.val)
  have he : A.comp MvPolynomial.C = MvPolynomial.C.comp F := by
    apply Polynomial.ringHom_ext
    · intro z
      rw [show Polynomial.C z = (z : S) from map_intCast Polynomial.C z, map_intCast, map_intCast]
    · have hFX : F Polynomial.X = Polynomial.X ^ p.val := Polynomial.eval₂_X _ _
      simp only [RingHom.comp_apply, hFX, map_pow]
      exact (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) _).trans
        (L.adams_q p.val p.property.ne_zero)
  exact ⟨F a, (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) _).symm.trans
    (DFunLike.congr_fun he a)⟩

private theorem jackson_denoms_scalar (p : Nat.Primes) (x : L.denoms p) :
    ∃ a : S, x.val = MvPolynomial.C a := by
  let M := MonoidHom.mrange (MvPolynomial.C : S →+* P[e]).toMonoidHom
  have hs : L.denoms p ≤ M := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, _, rfl⟩
      exact ⟨(z : S), map_intCast MvPolynomial.C z⟩
    · rintro _ ⟨j, rfl⟩
      change ∃ a : S, MvPolynomial.C a =
        (L.lambda.adams p.val)^[j] (MvPolynomial.C (qInt p.val))
      induction j with
      | zero => exact ⟨_, rfl⟩
      | succ j ih =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨b, hb⟩ := jackson_adams_scalar L p a
        exact ⟨b, by rw [Function.iterate_succ_apply', ← ha, hb]⟩
  obtain ⟨a, ha⟩ := hs x.property
  exact ⟨a, ha.symm⟩

private theorem jackson_denoms_mul (p : Nat.Primes) (i : Fin e) (s : L.denoms p) (a : P[e]) :
    jacksonPolynomial i (s.val * a) = s.val * jacksonPolynomial i a := by
  obtain ⟨r, hr⟩ := jackson_denoms_scalar L p s
  rw [hr, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, Algebra.smul_def]

end

/-- Paper: Complete §I.1.5.1. On the rational localization at the scalar cyclotomic
denominators one differentiates the numerator of every fraction. -/
theorem Ambient.exists_jacksonLocalization (p : Nat.Primes) (i : Fin e) :
    letI := Algebra.compHom (Localization (L.denoms p)) (algebraMap S P[e])
    ∃! f : Localization (L.denoms p) →ₗ[S] Localization (L.denoms p),
      ∀ (b : P[e]) (s : L.denoms p), f (Localization.mk b s) = Localization.mk (jacksonPolynomial i b) s := by
  let := Algebra.compHom (Localization (L.denoms p)) (algebraMap S P[e])
  have hrel {a b : P[e]} {s t : L.denoms p}
      (h : Localization.r (L.denoms p) (a, s) (b, t)) :
      Localization.mk (jacksonPolynomial i a) s = Localization.mk (jacksonPolynomial i b) t := by
    obtain ⟨u, hu⟩ := Localization.r_iff_exists.mp h
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_iff_exists.mpr
    refine ⟨u, ?_⟩
    have hd := congrArg (jacksonPolynomial i) hu
    simpa only [jackson_denoms_mul] using hd
  let f (x : Localization (L.denoms p)) : Localization (L.denoms p) := Localization.liftOn x (fun a s => Localization.mk (jacksonPolynomial i a) s)
    (fun h => hrel h)
  have hf (a : P[e]) (s : L.denoms p) :
      f (Localization.mk a s) = Localization.mk (jacksonPolynomial i a) s :=
    Localization.liftOn_mk _ _ _ _
  let F : Localization (L.denoms p) →ₗ[S] Localization (L.denoms p) :=
    { toFun := f
      map_add' := fun x y => by
        induction x using Localization.induction_on with
        | H x =>
          induction y using Localization.induction_on with
          | H y =>
            simp only [Localization.add_mk, hf, map_add, jackson_denoms_mul]
      map_smul' := fun r x => by
        induction x using Localization.induction_on with
        | H x =>
          obtain ⟨a, s⟩ := x
          simp only [RingHom.id_apply, Localization.smul_mk, hf, map_smul] }
  refine ⟨F, hf, fun G hG => ?_⟩
  ext x
  induction x using Localization.induction_on with
  | H x => exact (hG x.1 x.2).trans (hf x.1 x.2).symm

/-- Paper: Complete §I.1.5.1. The S-linear extension to fractions with scalar denominators. -/
@[expose] def Ambient.jacksonLocalization (p : Nat.Primes) (i : Fin e) :=
  (L.exists_jacksonLocalization p i).exists.choose

section

private theorem jacksonLocalization_mk (p : Nat.Primes) (i : Fin e) (b : P[e]) (s : L.denoms p) :
    L.jacksonLocalization p i (Localization.mk b s) = Localization.mk (jacksonPolynomial i b) s :=
  (L.exists_jacksonLocalization p i).exists.choose_spec b s

private theorem jacksonLocalization_shift_mk (p : Nat.Primes) (i : Fin e)
    (b : P[e]) (s : L.denoms p) :
    Localization.mk b s +
        algebraMap P[e] (Localization (L.denoms p)) (MvPolynomial.C h * MvPolynomial.X i) *
          L.jacksonLocalization p i (Localization.mk b s) =
      Localization.mk (jacksonShift i b) s := by
  rw [jacksonLocalization_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
    one_mul, Localization.add_mk_self, jacksonPolynomial_difference, add_sub_cancel]

end

/-- Paper: Complete §I.1.5.1. The twisted product rule persists after inverting the
scalar denominators, with the shift expressed by the coordinate difference. -/
theorem Ambient.jacksonLocalization_mul (p : Nat.Primes) (i : Fin e) (a b : Localization (L.denoms p)) :
    let deriv := L.jacksonLocalization p i
    let ht := algebraMap P[e] (Localization (L.denoms p)) (MvPolynomial.C h * MvPolynomial.X i)
    deriv (a * b) = deriv a * b + (a + ht * deriv a) * deriv b := by
  dsimp only
  induction a using Localization.induction_on with
  | H a =>
    induction b using Localization.induction_on with
    | H b =>
      rw [jacksonLocalization_shift_mk, Localization.mk_mul, jacksonLocalization_mk,
        jacksonLocalization_mk, jacksonLocalization_mk, Localization.mk_mul, Localization.mk_mul,
        Localization.add_mk_self, jacksonPolynomial_mul]

/-- Paper: Complete Equation (I.1.5.1.2), p. 40. Differentiation of the first adjoined fraction
cancels its entire q-integer denominator. -/
theorem Ambient.jackson_fraction (toric : L.IsToric) (p : Nat.Primes) (i : Fin e) (x : P[e]) :
    L.jacksonLocalization p i (L.fraction p x) = algebraMap P[e] (Localization (L.denoms p))
      (MvPolynomial.X i ^ (p.val - 1) * L.lambda.adams p.val (jacksonPolynomial i x)) := by
  rw [Ambient.fraction, jacksonLocalization_mk, jacksonPolynomial_adams L toric,
    Localization.mk_eq_mk'_apply]
  have hm : (⟨algebraMap S P[e] (qInt p.val), by
      apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
      exact Submonoid.subset_closure ⟨0, rfl⟩⟩ : L.denoms p).val =
      MvPolynomial.C (qInt p.val) := rfl
  rw [mul_assoc, ← hm, IsLocalization.mk'_mul_cancel_left]

section

private theorem jackson_binomial (p : Nat.Primes) {K : Type*} [CommRing K] (b k w : K) :
    (b + k * w) ^ p.val - b ^ p.val =
      k * (k ^ (p.val - 1) * w ^ p.val + (p.val : K) *
        ∑ j ∈ Finset.Ico 1 p.val, (↑(p.val.choose j / p.val) : K) *
          b ^ (p.val - j) * k ^ (j - 1) * w ^ j) := by
  have hpow : ∀ j : ℕ, 0 < j → (k * w) ^ j = k * (k ^ (j - 1) * w ^ j) := by
    intro j hj
    have hk : k ^ j = k ^ (j - 1) * k := by
      conv_lhs => rw [show j = j - 1 + 1 from (Nat.sub_add_cancel hj).symm, pow_succ]
    rw [mul_pow, hk]
    ring
  rw [add_comm, add_pow, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ p.property.pos]
  simp only [pow_zero, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  have hsum : (∑ j ∈ Finset.Ico 1 p.val, (k * w) ^ j * b ^ (p.val - j) * (p.val.choose j : K)) =
      k * ((p.val : K) * ∑ j ∈ Finset.Ico 1 p.val, (↑(p.val.choose j / p.val) : K) *
        b ^ (p.val - j) * k ^ (j - 1) * w ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    have hdiv := p.property.dvd_choose_self (show j ≠ 0 by omega) hj₂
    have hc : (p.val : K) * (↑(p.val.choose j / p.val) : K) = (p.val.choose j : K) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv]
    rw [hpow j (by omega), ← hc]
    ring
  rw [hsum, hpow p.val p.property.pos]
  ring


private theorem jackson_qInt_mod_prime (p : Nat.Primes) :
    ∃ c : S, (p.val : S) * c = qInt p.val - h ^ (p.val - 1) := by
  let c : S := ∑ j ∈ Finset.Ico 1 p.val, (↑(p.val.choose j / p.val) : S) * h ^ (j - 1)
  refine ⟨c, ?_⟩
  have hx : (1 : S) + h = Polynomial.X := by rw [add_comm, h, sub_add_cancel]
  have he := jackson_binomial p (1 : S) h 1
  simp only [mul_one, hx, one_pow] at he
  have hg : h * qInt p.val = Polynomial.X ^ p.val - 1 := by
    rw [h, qInt_eq_sum, mul_geom_sum]
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  exact eq_sub_of_add_eq (by
    rw [add_comm]
    exact (mul_left_cancel₀ hh (hg.trans he)).symm)

private theorem jackson_loc_denoms_regular (toric : L.IsToric) (p : Nat.Primes) :
    L.denoms p ≤ nonZeroDivisors P[e] := by
  let A := L.special.adamsRingHom p.property.ne_zero
  have hA : (A : P[e] → P[e]) = L.lambda.adams p.val :=
    L.special.coe_adamsRingHom p.property.ne_zero
  let E := (Polynomial.evalRingHom (1 : ℤ)).comp
    (MvPolynomial.aeval (R := S) fun _ : Fin e => (1 : S)).toRingHom
  have hC (a : S) : E (MvPolynomial.C a) = a.eval 1 := by
    change Polynomial.eval (1 : ℤ) ((MvPolynomial.aeval (R := S) fun _ : Fin e => (1 : S)) (MvPolynomial.C a)) = _
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  have hX (j : Fin e) : E (MvPolynomial.X j) = 1 := by
    change Polynomial.eval (1 : ℤ) ((MvPolynomial.aeval (R := S) fun _ : Fin e => (1 : S)) (MvPolynomial.X j)) = _
    rw [MvPolynomial.aeval_X, Polynomial.eval_one]
  have he : E.comp A = E := by
    apply MvPolynomial.ringHom_ext
    · have hc : (E.comp A).comp MvPolynomial.C = E.comp MvPolynomial.C := by
        apply Polynomial.ringHom_ext
        · intro z
          rw [show Polynomial.C z = (z : S) from map_intCast Polynomial.C z, map_intCast, map_intCast]
        · have hq : A (MvPolynomial.C Polynomial.X) = (MvPolynomial.C Polynomial.X : P[e]) ^ p.val :=
            (congrFun hA _).trans (L.adams_q p.val p.property.ne_zero)
          simp only [RingHom.comp_apply, hq, map_pow, hC, Polynomial.eval_X, one_pow]
      exact DFunLike.congr_fun hc
    · intro j
      have hj := (congrFun hA (MvPolynomial.X j)).trans (toric p j)
      simp only [RingHom.comp_apply, hj, map_pow, hX, one_pow]
  rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz))
  · rintro _ ⟨j, rfl⟩
    have hev : E ((L.lambda.adams p.val)^[j] (algebraMap S P[e] (qInt p.val))) = (p.val : ℤ) := by
      rw [← hA]
      induction j with
      | zero =>
        rw [Function.iterate_zero_apply, MvPolynomial.algebraMap_eq, hC, qInt_eq_sum]
        change (Polynomial.evalRingHom (1 : ℤ)) (∑ i ∈ Finset.range p.val, Polynomial.X ^ i) = _
        simp only [map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, Finset.sum_const,
          Finset.card_range, nsmul_one]
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (DFunLike.congr_fun he _).trans ih
    refine mem_nonZeroDivisors_of_ne_zero (fun hz => (Nat.cast_ne_zero.mpr p.property.ne_zero) (hev.symm.trans ?_))
    exact (congrArg E hz).trans (map_zero E)

private theorem jackson_localization_pow (p : Nat.Primes) (i : Fin e)
    (b : Localization (L.denoms p)) (n : ℕ) :
    let ht := algebraMap P[e] (Localization (L.denoms p)) (MvPolynomial.C h * MvPolynomial.X i)
    ht * L.jacksonLocalization p i (b ^ n) = (b + ht * L.jacksonLocalization p i b) ^ n - b ^ n := by
  dsimp only
  induction b using Localization.induction_on with
  | H b =>
    rw [jacksonLocalization_shift_mk]
    apply eq_sub_of_add_eq
    simp only [Localization.mk_pow, ← map_pow (jacksonShift i)]
    rw [add_comm, jacksonLocalization_shift_mk]

private theorem jackson_localization_frobenius (toric : L.IsToric) (p : Nat.Primes) (i : Fin e)
    (b : Localization (L.denoms p)) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI := L.localizationDelta p
    L.jacksonLocalization p i (TauCeti.DeltaRing.frobenius p.val _ b) =
      algebraMap P[e] (Localization (L.denoms p))
        (MvPolynomial.C (qInt p.val) * MvPolynomial.X i ^ (p.val - 1)) *
        TauCeti.DeltaRing.frobenius p.val _ (L.jacksonLocalization p i b) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  have hf (a : P[e]) : TauCeti.DeltaRing.frobenius p.val P[e] a = L.lambda.adams p.val a :=
    L.frobenius_deltaRing p a
  induction b using Localization.induction_on with
  | H b =>
    rw [L.frobenius_localizationDelta_mk, jacksonLocalization_mk, jacksonLocalization_mk,
      L.frobenius_localizationDelta_mk]
    simp only [hf b.1, hf (jacksonPolynomial i b.1), jacksonPolynomial_adams L toric]
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]

end

/-- Paper: Complete Equation (I.1.5.1.3), p. 40. In the prime localization the derivative
of δₚ(b) has integral coefficients. The scalar c is the exact quotient of
[p]q − h ^ (p−1) by p. The binomial sum runs from 1 through p−1. -/
theorem Ambient.jackson_delta (toric : L.IsToric) (p : Nat.Primes) (i : Fin e)
    (b : Localization (L.denoms p)) :
    let inc := algebraMap P[e] (Localization (L.denoms p))
    let t := inc (MvPolynomial.X i)
    let w := L.jacksonLocalization p i b
    let δ := (L.localizationDelta p).delta
    ∃ c : S, (p.val : S) * c = qInt p.val - h ^ (p.val - 1) ∧
      L.jacksonLocalization p i (δ b) =
        t ^ (p.val - 1) * (inc (MvPolynomial.C (qInt p.val)) * δ w + inc (MvPolynomial.C c) * w ^ p.val) -
        ∑ j ∈ Finset.Ico 1 p.val, (↑(p.val.choose j / p.val) : Localization (L.denoms p)) *
          b ^ (p.val - j) * (inc (MvPolynomial.C h) * t) ^ (j - 1) * w ^ j := by
  dsimp only
  let Q := Localization (L.denoms p)
  let inc := algebraMap P[e] Q
  let t := inc (MvPolynomial.X i)
  let a := inc (MvPolynomial.C h)
  let w := L.jacksonLocalization p i b
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.localizationDelta p
  let δ := TauCeti.DeltaRing.delta (p := p.val) (A := Q)
  let φ := TauCeti.DeltaRing.frobenius p.val Q
  obtain ⟨c, hc⟩ := jackson_qInt_mod_prime p
  refine ⟨c, hc, ?_⟩
  have hreg := jackson_loc_denoms_regular L toric p
  let : IsDomain Q := IsLocalization.isDomain_of_le_nonZeroDivisors _ hreg
  have hk : a * t ≠ 0 := by
    change inc (MvPolynomial.C h) * inc (MvPolynomial.X i) ≠ 0
    rw [← map_mul]
    exact fun hzero => jackson_factor_ne_zero i ((IsLocalization.injective _ hreg)
      (hzero.trans (map_zero inc).symm))
  have hp : (p.val : Q) ≠ 0 := by
    rw [← map_natCast inc]
    exact fun hzero => (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : P[e]) ≠ 0)
      ((IsLocalization.injective _ hreg) (hzero.trans (map_zero inc).symm))
  have hδ (x : Q) : (p.val : Q) * δ x = φ x - x ^ p.val := by
    rw [TauCeti.DeltaRing.frobenius_apply]
    ring
  have hD := congrArg (L.jacksonLocalization p i) (hδ b)
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, map_sub] at hD
  have hφ := jackson_localization_frobenius L toric p i b
  have hb := jackson_localization_pow L p i b p.val
  simp only [map_mul, map_pow] at hφ hb
  change L.jacksonLocalization p i (φ b) = inc (MvPolynomial.C (qInt p.val)) *
    t ^ (p.val - 1) * φ w at hφ
  change a * t * L.jacksonLocalization p i (b ^ p.val) =
    (b + a * t * w) ^ p.val - b ^ p.val at hb
  have hb' := hb.trans (jackson_binomial p b (a * t) w)
  have hc' := congrArg (fun x : S => inc (MvPolynomial.C x)) hc
  simp only [map_mul, map_natCast, map_sub, map_pow] at hc'
  change (p.val : Q) * inc (MvPolynomial.C c) = inc (MvPolynomial.C (qInt p.val)) - a ^ (p.val - 1) at hc'
  change L.jacksonLocalization p i (δ b) =
    t ^ (p.val - 1) * (inc (MvPolynomial.C (qInt p.val)) * δ w + inc (MvPolynomial.C c) * w ^ p.val) -
      ∑ j ∈ Finset.Ico 1 p.val, (↑(p.val.choose j / p.val) : Q) *
        b ^ (p.val - j) * (a * t) ^ (j - 1) * w ^ j
  apply mul_left_cancel₀ hp
  rw [hD, hφ, mul_left_cancel₀ hk hb']
  have hpow : (a * t) ^ (p.val - 1) = a ^ (p.val - 1) * t ^ (p.val - 1) := mul_pow _ _ _
  conv_lhs => rw [hpow]
  have hφw := (eq_sub_iff_add_eq.mp (hδ w)).symm
  have hc'' := (eq_sub_iff_add_eq.mp hc').symm
  rw [hφw, hc'']
  ring

section

private theorem jacksonPolynomial_C (i : Fin e) (a : S) : jacksonPolynomial i (MvPolynomial.C a) = 0 := by
  apply mul_left_cancel₀ (jackson_factor_ne_zero i)
  rw [mul_zero, jacksonPolynomial_difference, jacksonShift_C, sub_self]

private theorem jacksonLocalization_coeff (p : Nat.Primes) (i : Fin e) (b : P[e]) :
    L.jacksonLocalization p i (algebraMap P[e] (Localization (L.denoms p)) b) =
      algebraMap P[e] (Localization (L.denoms p)) (jacksonPolynomial i b) := by
  rw [← Localization.mk_one_eq_algebraMap, jacksonLocalization_mk, Localization.mk_one_eq_algebraMap]

private theorem jackson_fractionIterate_mem (toric : L.IsToric) (J : Ideal P[e])
    (p : Nat.Primes) (i : Fin e) (x : P[e]) (hx : x ∈ J) (n : ℕ) :
    L.jacksonLocalization p i (L.fractionIterate p x n) ∈ L.Ef J p := by
  let A := L.Ef J p
  let inc := algebraMap P[e] (Localization (L.denoms p))
  induction n with
  | zero =>
    change L.jacksonLocalization p i (L.fraction p x) ∈ A
    rw [L.jackson_fraction toric]
    exact A.algebraMap_mem _
  | succ n ih =>
    let b := L.fractionIterate p x n
    have hb : b ∈ A := Algebra.subset_adjoin ⟨x, hx, n, rfl⟩
    have hi : L.jacksonLocalization p i b ∈ A := ih
    have hstep : L.fractionIterate p x (n + 1) = (L.localizationDelta p).delta b :=
      Function.iterate_succ_apply' _ n _
    rw [hstep]
    obtain ⟨c, _, hderiv⟩ := L.jackson_delta toric p i b
    rw [hderiv]
    refine A.sub_mem (A.mul_mem (A.pow_mem (A.algebraMap_mem _) _) (A.add_mem
      (A.mul_mem (A.algebraMap_mem _) (L.delta_mem_Ef J p _ hi))
      (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hi _)))) ?_
    exact A.sum_mem (fun j _ => A.mul_mem (A.mul_mem
      (A.mul_mem (A.natCast_mem _) (A.pow_mem hb _))
      (A.pow_mem (A.mul_mem (A.algebraMap_mem _) (A.algebraMap_mem _)) _)) (A.pow_mem hi _))

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The same prime factor contains the derivative of
every element of the subalgebra generated by the fractions and their δₚ-iterates. -/
theorem Ambient.jackson_mem_Ef (toric : L.IsToric) (J : Ideal P[e]) (p : Nat.Primes) (i : Fin e) :
    Set.MapsTo (L.jacksonLocalization p i) (L.Ef J p : Set _) (L.Ef J p : Set _) := by
  intro b hb
  let A := L.Ef J p
  change b ∈ Algebra.adjoin P[e] {z | ∃ x ∈ J, ∃ j, L.fractionIterate p x j = z} at hb
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨x, hx, n, rfl⟩ := hb
    exact jackson_fractionIterate_mem L toric J p i x hx n
  | algebraMap b =>
    rw [jacksonLocalization_coeff]
    exact A.algebraMap_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact A.add_mem ha hb
  | mul a b ha hb hda hdb =>
    rw [L.jacksonLocalization_mul]
    exact A.add_mem (A.mul_mem hda hb) (A.mul_mem
      (A.add_mem ha (A.mul_mem (A.algebraMap_mem _) hda)) hdb)

end Fractions

/-- Paper: Complete §I.1.5.1. Coefficient rings over the polynomial presentation
carry the S-action through its structure map. -/
@[expose, instance_reducible] def jacksonBase (A : CommAlgCat.{0} P[e]) : Algebra S A :=
  Algebra.compHom A (algebraMap S P[e])

attribute [local instance] jacksonBase

variable {R : Type*} [CommRing R] [Algebra S R] {U : Presentation P[e] R}
variable {B : CommAlgCat.{0} P[e]} {X : OrderRing U B} {Y : OrderRing U (completed B)}

section

open scoped TensorProduct

private theorem jackson_rational_injective (K : Type*) [CommRing K] [IsAddTorsionFree K] :
    Function.Injective (Algebra.TensorProduct.includeRight : K →ₐ[ℤ] ℚ ⊗[ℤ] K) := by
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight _ _
  refine IsLocalization.injective (ℚ ⊗[ℤ] K) (M := M) ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (ne_of_gt hn)).mp (by
    simpa only [zsmul_eq_mul, eq_intCast, mul_comm, mul_zero] using hx)

private theorem jackson_quotient_torsionFree (K : Type*) [CommRing K] (t : K)
    (ht : Function.Injective (t * ·)) (h₁ : IsAddTorsionFree (K ⧸ level t 1)) (m : ℕ) :
    IsAddTorsionFree (K ⧸ level t m) := by
  have hmem : ∀ n (l : ℕ), l ≠ 0 → ∀ x : K, (l : K) * x ∈ level t n → x ∈ level t n := by
    intro n
    induction n with
    | zero =>
      intro l hl x hx
      rw [level, pow_zero, Ideal.one_eq_top]
      trivial
    | succ n ih =>
      intro l hl x hx
      let π := Ideal.Quotient.mk (level t 1)
      have hxm : π ((l : K) * x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.pow_le_pow_right (by omega : 1 ≤ n + 1) hx)
      have hx0 : π x = 0 := by
        have := h₁
        apply (nsmul_eq_zero_iff_right hl).mp
        simpa only [map_mul, map_natCast, nsmul_eq_mul] using hxm
      have hx₁ := Ideal.Quotient.eq_zero_iff_mem.mp hx0
      rw [level, pow_one] at hx₁
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx₁
      rw [level, Ideal.span_singleton_pow] at hx
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
      have hz' : (l : K) * y = t ^ n * z := by
        apply ht
        calc
          t * ((l : K) * y) = (l : K) * x := by rw [hy]; ring
          _ = t * (t ^ n * z) := by rw [hz, pow_succ', mul_assoc]
      have hym : y ∈ level t n := ih l hl y (by
        rw [level, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨z, hz'⟩)
      rw [level, Ideal.span_singleton_pow] at hym ⊢
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hym
      exact Ideal.mem_span_singleton.mpr ⟨w, by rw [hy, hw, pow_succ', mul_assoc]⟩
  refine ⟨fun l hl u v _ huv => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
  apply Ideal.Quotient.eq.mpr
  apply hmem m l hl
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul, map_natCast, map_sub, mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, huv, sub_self]

private theorem jackson_fiber_torsionFree {K A : Type*} [CommRing K] [CommRing A]
    (f : K →+* ℚ ⊗[ℤ] A) (hf : Function.Injective f) : IsAddTorsionFree K := by
  refine ⟨fun n hn x y _ hxy => hf ?_⟩
  apply (smul_right_injective (ℚ ⊗[ℤ] A) (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0))
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using congrArg f hxy

private theorem jackson_completion_regular (c : CompletionPair X Y) :
    Function.Injective (parameter (completed B) * ·) := by
  cases c with
  | regular V => exact h_regular_D V
  | localPolynomial _ poly => exact local_h_regular_D U poly

private theorem jackson_completion_fiber (c : CompletionPair X Y) :
    ∃ E : trunc (completed B) 1 ≃ₐ[P[e]] U.C,
      Y.rho = E.toRingHom.comp (reduction (completed B) 1) := by
  cases c with
  | regular V => exact V.rho_factors
  | localPolynomial _ poly => exact U.localRho_factors poly

private theorem jackson_fiber_embedding (c : CompletionPair X Y) :
    ∃ f : U.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P[e] P[e]) 1,
      Function.Injective f ∧
      f.comp (algebraMap P[e] U.C) =
        Algebra.TensorProduct.includeRight.toRingHom.comp
          (algebraMap P[e] (trunc (CommAlgCat.of P[e] P[e]) 1)) := by
  cases c with
  | regular V => exact integral_fiber_embedding V
  | localPolynomial _ poly => exact local_integral_fiber_embedding U poly

private theorem jackson_completion_trunc_torsionFree (c : CompletionPair X Y) (m : ℕ) :
    IsAddTorsionFree (trunc (completed B) m) := by
  obtain ⟨E, _⟩ := jackson_completion_fiber c
  obtain ⟨f, hf, _⟩ := jackson_fiber_embedding c
  have hf' := jackson_fiber_torsionFree (f.comp E.toRingHom) (hf.comp E.injective)
  exact jackson_quotient_torsionFree (completed B) (parameter (completed B))
    (jackson_completion_regular c) hf' m


private theorem jackson_completion_ext {a b : completed B}
    (he : ∀ m : ℕ+, reduction (completed B) m a = reduction (completed B) m b) : a = b := by
  let I : Ideal B := Ideal.span {parameter B}
  apply AdicCompletion.ext_evalₐ (I := I)
  intro m
  let π := AdicCompletion.evalₐ I m
  let mm : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  have hab := Ideal.Quotient.eq.mp (he mm)
  have hm : a - b ∈ level (parameter (completed B)) m :=
    Ideal.pow_le_pow_right (Nat.le_succ m) hab
  rw [level, Ideal.span_singleton_pow] at hm
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hm
  have ht : parameter (completed B) = toCompletion B (parameter B) :=
    ((toCompletion B).commutes (algebraMap S P[e] h)).symm
  have hparam : π (parameter (completed B)) ^ m = 0 := by
    have ht' : π (parameter (completed B)) = Ideal.Quotient.mk (I ^ m) (parameter B) :=
      (congrArg (fun x : completed B => π x) ht).trans (AdicCompletion.evalₐ_of I m _)
    rw [ht', ← map_pow (Ideal.Quotient.mk (I ^ m))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      change parameter B ^ m ∈ (Ideal.span {parameter B}) ^ m
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _)
  let a' : AdicCompletion I B := a
  let b' : AdicCompletion I B := b
  let z' : AdicCompletion I B := z
  let t : AdicCompletion I B := parameter (completed B)
  have hπ := congrArg π (show a' - b' = t ^ m * z' from hz)
  have hparam' : π t ^ m = 0 := hparam
  rw [map_sub, map_mul, map_pow, hparam', zero_mul] at hπ
  exact sub_eq_zero.mp hπ

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The rational residues at all positive h-precisions
jointly detect equality on D. Via the rational truncation equivalences of §2
these are the compatible residues in (P/hᵐP) over ℚ. -/
theorem CompletionPair.rationalResidues_injective (c : CompletionPair X Y) :
    Function.Injective (fun a : completed B => fun m : ℕ+ =>
      Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (reduction (completed B) m a)) := by
  intro a b hab
  apply jackson_completion_ext
  intro m
  let := jackson_completion_trunc_torsionFree c m.val
  exact jackson_rational_injective _ (congrFun hab m)

section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

private def jacksonHom {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K) (k : K)
    (D : A →+ K) (h₁ : D 1 = 0)
    (hmul : ∀ x y, D (x * y) = D x * f y + (f x + k * D x) * D y) :
    A →+* QuadraticAlgebra K 0 k where
  toFun x := ⟨f x, D x⟩
  map_zero' := by ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_one' := by ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, h₁]
  map_add' x y := by ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    ext
    · simp only [QuadraticAlgebra.re_mul, zero_mul, add_zero, map_mul]
    · simp only [QuadraticAlgebra.im_mul, hmul]
      ring

private theorem jacksonBf_exists (V : Presentation P[e] R) (toric : V.toAmbient.IsToric) (i : Fin e) :
    ∃ f : V.toAmbient.Bf V.J →ₗ[S] V.toAmbient.Bf V.J,
      ∀ b : P[e], f (algebraMap P[e] _ b) = algebraMap P[e] _ (jacksonPolynomial i b) := by
  let L := V.toAmbient
  let K := L.Bf V.J
  let k := algebraMap P[e] K (MvPolynomial.C h * MvPolynomial.X i)
  let F (p : Nat.Primes) := CommAlgCat.of P[e] (L.Ef V.J p)
  let Q := QuadraticAlgebra K 0 k
  let inc : P[e] →+* K := algebraMap P[e] K
  have hmul (b c : P[e]) : inc (jacksonPolynomial i (b * c)) =
      inc (jacksonPolynomial i b) * inc c + (inc b + k * inc (jacksonPolynomial i b)) *
        inc (jacksonPolynomial i c) := by
    have hs : inc (jacksonShift i b) = inc b + k * inc (jacksonPolynomial i b) := by
      rw [show k = inc (MvPolynomial.C h * MvPolynomial.X i) from rfl, ← map_mul, ← map_add,
        jacksonPolynomial_difference, add_sub_cancel]
    rw [jacksonPolynomial_mul, map_add, map_mul, map_mul, hs]
  let α : P[e] →+* Q := jacksonHom inc (k := k)
    (inc.toAddMonoidHom.comp (jacksonPolynomial i).toAddMonoidHom)
    (by
      change inc (jacksonPolynomial i 1) = 0
      rw [← MvPolynomial.C_1, jacksonPolynomial_C, map_zero]) hmul
  let := α.toAlgebra
  let ι (p : Nat.Primes) := L.includeFraction V.J p
  let d (p : Nat.Primes) : F p →+ F p :=
    { toFun := fun x => ⟨L.jacksonLocalization p i x.val, L.jackson_mem_Ef toric V.J p i x.property⟩
      map_zero' := Subtype.ext (map_zero (L.jacksonLocalization p i))
      map_add' := fun x y => Subtype.ext (map_add (L.jacksonLocalization p i) x.val y.val) }
  have dcoeff (p : Nat.Primes) (b : P[e]) :
      d p (algebraMap P[e] (F p) b) = algebraMap P[e] (F p) (jacksonPolynomial i b) :=
    Subtype.ext (jacksonLocalization_coeff L p i b)
  have h₁ (p : Nat.Primes) : (ι p) (d p 1) = 0 := by
    rw [← map_one (algebraMap P[e] (F p)), dcoeff, ← MvPolynomial.C_1, jacksonPolynomial_C,
      map_zero, map_zero]
  have hδ (p : Nat.Primes) (x y : F p) :
      d p (x * y) = d p x * y + (x + algebraMap P[e] (F p) (MvPolynomial.C h * MvPolynomial.X i) *
        d p x) * d p y := Subtype.ext (L.jacksonLocalization_mul p i x.val y.val)
  have hmul' (p : Nat.Primes) (x y : F p) :
      ι p (d p (x * y)) = ι p (d p x) * ι p y + (ι p x + k * ι p (d p x)) * ι p (d p y) := by
    rw [hδ, map_add, map_mul, map_mul, map_add, map_mul, AlgHom.commutes]
  let jet (p : Nat.Primes) : F p →+* Q :=
    jacksonHom (ι p).toRingHom k ((ι p).toRingHom.toAddMonoidHom.comp (d p)) (h₁ p) (hmul' p)
  let j (p : Nat.Primes) : F p ⟶ CommAlgCat.of P[e] Q :=
    CommAlgCat.ofHom
      { jet p with
        commutes' b := by
          change (⟨ι p (algebraMap P[e] (F p) b), ι p (d p (algebraMap P[e] (F p) b))⟩ : Q) =
            ⟨inc b, inc (jacksonPolynomial i b)⟩
          rw [dcoeff, AlgHom.commutes, AlgHom.commutes] }
  let g : K →ₐ[P[e]] Q := (Sigma.desc j).hom
  have hcomm (b : P[e]) : g (algebraMap P[e] K b) = α b := g.commutes b
  have hscalar (s : S) :
      g (algebraMap P[e] K (MvPolynomial.C s)) = ⟨inc (MvPolynomial.C s), 0⟩ := by
    rw [hcomm]
    change (⟨inc (MvPolynomial.C s), inc (jacksonPolynomial i (MvPolynomial.C s))⟩ : Q) = _
    rw [jacksonPolynomial_C, map_zero]
  let f : K →ₗ[S] K :=
    { toFun := fun x => (g x).im
      map_add' := fun x y => by rw [map_add, QuadraticAlgebra.im_add]
      map_smul' := fun s x => by
        have hs (z : K) : s • z = inc (MvPolynomial.C s) * z := Algebra.smul_def s z
        rw [RingHom.id_apply, hs, hs, map_mul, hscalar]
        change inc (MvPolynomial.C s) * (g x).im + 0 * (g x).re + k * 0 * (g x).im = _
        rw [zero_mul, mul_zero, zero_mul, add_zero, add_zero] }
  exact ⟨f, fun b => congrArg QuadraticAlgebra.im (hcomm b)⟩

private theorem jackson_linear_level {K : Type*} [CommRing K] [Algebra S K]
    (f : K →ₗ[S] K) (m : ℕ) {a : K}
    (ha : a ∈ level (algebraMap S K h) m) : f a ∈ level (algebraMap S K h) m := by
  rw [level, Ideal.span_singleton_pow, ← map_pow] at ha ⊢
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp ha
  exact Ideal.mem_span_singleton.mpr ⟨f x,
    by rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]⟩

private theorem jackson_completion_linear (T : CommAlgCat.{0} P[e]) (f : T →ₗ[S] T) :
    ∃ g : completed T →ₗ[S] completed T,
      ∀ x : T, g (toCompletion T x) = toCompletion T (f x) := by
  let I : Ideal T := Ideal.span {parameter T}
  let A := AdicCompletion I T
  let J (n : ℕ) : Submodule T T := I ^ n • ⊤
  have hstable (n : ℕ) : ∀ x ∈ J n, f x ∈ J n := by
    intro x hx
    have hJ : J n = level (algebraMap S T h) n := by
      change (I ^ n • ⊤ : Ideal T) = I ^ n
      rw [smul_eq_mul, Ideal.mul_top]
    rw [hJ] at hx ⊢
    exact jackson_linear_level f n hx
  let D (n : ℕ) : (T ⧸ J n) →ₗ[S] T ⧸ J n :=
    ((J n).restrictScalars S).mapQ ((J n).restrictScalars S) f (hstable n)
  have hD (n : ℕ) (x : T) : D n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
    rfl
  have compatible {m n : ℕ} (hmn : m ≤ n) (x : T ⧸ J n) :
      AdicCompletion.transitionMap I T hmn (D n x) =
        D m (AdicCompletion.transitionMap I T hmn x) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (J n) x
    change AdicCompletion.transitionMap I T hmn (D n (Submodule.Quotient.mk x)) =
      D m (Submodule.Quotient.mk x)
    rw [hD, hD]
    rfl
  let G (x : A) : A := ⟨fun n => D n (x.val n), fun hmn =>
    (compatible hmn _).trans (congrArg _ (x.property hmn))⟩
  have hG (a : A) (n : ℕ) : (G a).val n = D n (a.val n) := rfl
  have hscalar (r : S) (x : A) (n : ℕ) :
      (AdicCompletion.of I T (algebraMap S T r) * x).val n = r • x.val n := by
    change Submodule.Quotient.mk (algebraMap S T r) * x.val n = r • x.val n
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (J n) (x.val n)
    rw [← hy]
    exact congrArg Submodule.Quotient.mk (Algebra.smul_def r y).symm
  let g : completed T →ₗ[S] completed T :=
    { toFun := G
      map_add' := fun x y => AdicCompletion.ext fun n =>
        map_add (D n) ((show A from x).val n) ((show A from y).val n)
      map_smul' := fun r x => AdicCompletion.ext fun n => by
        let x' : A := x
        let a : A := AdicCompletion.of I T (algebraMap S T r)
        have ha : algebraMap S (completed T) r = toCompletion T (algebraMap S T r) :=
          ((toCompletion T).commutes (algebraMap S P[e] r)).symm
        have hr (y : completed T) : r • y = a * (show A from y) :=
          (Algebra.smul_def r y).trans (congrArg (· * y) ha)
        have h₁ : (G (r • x)).val n = (G (a * x')).val n :=
          congrArg (fun y : completed T => (G y).val n) (hr x)
        have h₂ : (G (a * x')).val n = r • (G x').val n := by rw [hG, hscalar, map_smul, hG]
        have h₃ : (show A from r • (show completed T from G x)).val n = r • (G x').val n :=
          (congrArg (fun y : A => y.val n) (hr (G x))).trans (hscalar r (G x) n)
        exact h₁.trans (h₂.trans h₃.symm) }
  exact ⟨g, fun x => AdicCompletion.ext fun n => hD n x⟩

open TauCeti

private theorem jackson_primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] jackson_primeFact

private theorem jackson_qInt_mem_denoms (L : Ambient P[e]) (p : Nat.Primes) :
    algebraMap S P[e] (qInt p.val) ∈ L.denoms p := by
  apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
  exact Submonoid.subset_closure ⟨0, rfl⟩

private theorem jackson_mul_fraction (L : Ambient P[e]) (p : Nat.Primes) (x : P[e]) :
    algebraMap P[e] (Localization (L.denoms p)) (algebraMap S P[e] (qInt p.val)) * L.fraction p x =
      algebraMap P[e] (Localization (L.denoms p)) (L.lambda.adams p.val x) := by
  let d : L.denoms p := ⟨_, jackson_qInt_mem_denoms L p⟩
  exact (congrArg (algebraMap P[e] (Localization (L.denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
      (IsLocalization.mk'_spec' _ _ d)

private theorem jackson_fraction_mem_span (L : Ambient P[e]) (p : Nat.Primes)
    (A : Subalgebra P[e] (Localization (L.denoms p))) {s : Set P[e]}
    (hs : ∀ x ∈ s, L.fraction p x ∈ A) {x : P[e]} (hx : x ∈ Ideal.span s) :
    L.fraction p x ∈ A := by
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  let inc := algebraMap P[e] (Localization (L.denoms p))
  have hadams (a : P[e]) : L.lambda.adams p.val a = φ a :=
    (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a).symm
  have hunit := IsLocalization.map_units (Localization (L.denoms p))
    (⟨_, jackson_qInt_mem_denoms L p⟩ : L.denoms p)
  have hmul (a) : inc (algebraMap S P[e] (qInt p.val)) * L.fraction p a = inc (φ a) :=
    (jackson_mul_fraction L p a).trans (congrArg inc (hadams a))
  induction hx using Submodule.span_induction with
  | mem a ha => exact hs a ha
  | zero =>
    have hz : L.fraction p 0 = 0 := hunit.mul_left_cancel (by rw [hmul, map_zero, map_zero, mul_zero])
    rw [hz]
    exact A.zero_mem
  | add a b _ _ ha hb =>
    have hab : L.fraction p (a + b) = L.fraction p a + L.fraction p b :=
      hunit.mul_left_cancel (by rw [hmul, mul_add, hmul, hmul, map_add, map_add])
    rw [hab]
    exact A.add_mem ha hb
  | smul a b _ hb =>
    have hab : L.fraction p (a * b) = inc (φ a) * L.fraction p b :=
      hunit.mul_left_cancel (by rw [hmul, mul_left_comm, hmul, map_mul, map_mul])
    simpa only [smul_eq_mul, hab] using A.mul_mem (A.algebraMap_mem (φ a)) hb

private theorem jackson_exists_deltaFactorComparison (U : Setup P[e] R) (p : Nat.Primes) :
    ∃ f : U.E p →ₐ[P[e]] U.toAmbient.Ef U.toPresentation.J p,
      DeltaRing.IsDeltaMap p.val f.toRingHom ∧
      ∀ s : U.indices, (f (U.generator p s)).val = U.toAmbient.fraction p (U.x s) := by
  let L := U.toAmbient
  let J := U.toPresentation.J
  let A := L.Ef J p
  let := L.deltaRing p
  let := L.localizationDelta p
  have hx (s : U.indices) : U.x s ∈ J := by
    rw [show J = Ideal.span (Set.range U.x) from U.generates.symm]
    exact Ideal.subset_span ⟨s, rfl⟩
  let u (s : U.indices) : A := L.fractionGenerator J p (U.x s) (hx s) 0
  have hc : DeltaRing.IsDeltaMap p.val (algebraMap P[e] A) :=
    (L.localizationCoeff_isDeltaMap p).codRestrict A.toSubring
      (L.delta_mem_Ef J p) (fun x => A.algebraMap_mem x)
  obtain ⟨f, ⟨hf, hfu⟩, _⟩ := U.existsUnique_deltaLift p A hc u fun s =>
    Subtype.ext (jackson_mul_fraction L p (U.x s))
  exact ⟨f, hf, fun s => congrArg Subtype.val (hfu s)⟩

private theorem jackson_factorComparison_iterate (U : Setup P[e] R) (p : Nat.Primes)
    (f : U.E p →ₐ[P[e]] U.toAmbient.Ef U.toPresentation.J p)
    (hf : DeltaRing.IsDeltaMap p.val f.toRingHom)
    (hs : ∀ s : U.indices, (f (U.generator p s)).val = U.toAmbient.fraction p (U.x s))
    (s : U.indices) (j : ℕ) :
    (f ((DeltaRing.delta p.val)^[j] (U.generator p s))).val =
      U.toAmbient.fractionIterate p (U.x s) j := by
  let L := U.toAmbient
  let J := U.toPresentation.J
  let := L.localizationDelta p
  let inc := (L.Ef J p).val.toRingHom
  have hinc : DeltaRing.IsDeltaMap p.val inc :=
    DeltaRing.isDeltaMap_subtype_subring (L.Ef J p).toSubring (L.delta_mem_Ef J p)
  have hcomm : Function.Semiconj (inc.comp f.toRingHom) (DeltaRing.delta p.val)
      (DeltaRing.delta p.val) := (hinc.comp hf).map_delta
  exact (hcomm.iterate_right j (U.generator p s)).trans
    (congrArg ((L.localizationDelta p).delta^[j]) (hs s))

private theorem jackson_factorComparison_surjective (U : Setup P[e] R) (p : Nat.Primes) :
    Function.Surjective (U.exists_factorComparison p).exists.choose := by
  let L := U.toAmbient
  let J := U.toPresentation.J
  let A := L.Ef J p
  obtain ⟨f, hf, hs⟩ := jackson_exists_deltaFactorComparison U p
  have he : f = (U.exists_factorComparison p).exists.choose :=
    (U.exists_factorComparison p).unique (jackson_factorComparison_iterate U p f hf hs)
      (U.exists_factorComparison p).exists.choose_spec
  rw [← he]
  let g := A.val.comp f
  have hle : A ≤ g.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, j, rfl⟩
    have hm : L.fraction p x ∈ g.range := by
      apply jackson_fraction_mem_span L p g.range _
        (show x ∈ Ideal.span (Set.range U.x) from U.generates.symm ▸ hx)
      rintro _ ⟨s, rfl⟩
      exact ⟨U.generator p s, hs s⟩
    let := L.localizationDelta p
    have hinc : DeltaRing.IsDeltaMap p.val A.val.toRingHom :=
      DeltaRing.isDeltaMap_subtype_subring A.toSubring (L.delta_mem_Ef J p)
    have hg : DeltaRing.IsDeltaMap p.val g.toRingHom := hinc.comp hf
    induction j with
    | zero => exact hm
    | succ j ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨DeltaRing.delta p.val y, ?_⟩
      exact (hg.map_delta y).trans
        ((congrArg (DeltaRing.delta p.val) hy).trans (Function.iterate_succ_apply' _ _ _).symm)
  intro x
  obtain ⟨y, hy⟩ := hle x.property
  exact ⟨y, Subtype.ext hy⟩

open CategoryTheory in
private theorem jackson_fractionComparison_surjective (U : Setup P[e] R) :
    Function.Surjective U.fractionComparison := by
  let Bf := U.toAmbient.Bf U.toPresentation.J
  let F (p : Nat.Primes) := CommAlgCat.of P[e] (U.toAmbient.Ef U.toPresentation.J p)
  let A := U.fractionComparison.range
  have hmem (p : Nat.Primes) (x : F p) : (Sigma.ι F p).hom x ∈ A := by
    obtain ⟨y, hy⟩ := jackson_factorComparison_surjective U p x
    let G (p : Nat.Primes) := CommAlgCat.of P[e] (U.E p)
    refine ⟨(Sigma.ι G p).hom y, ?_⟩
    have he := congrArg (fun f : G p ⟶ Bf => f.hom y)
      (Sigma.ι_comp_desc (f := G) (fun p => CommAlgCat.ofHom
        ((U.toAmbient.includeFraction U.toPresentation.J p).comp
          (U.exists_factorComparison p).exists.choose)) p)
    exact he.trans (congrArg (Sigma.ι F p).hom hy)
  let ι (p : Nat.Primes) : F p ⟶ CommAlgCat.of P[e] A :=
    CommAlgCat.ofHom ((Sigma.ι F p).hom.codRestrict A (hmem p))
  let i : CommAlgCat.of P[e] A ⟶ Bf := CommAlgCat.ofHom A.val
  have he : Sigma.desc ι ≫ i = 𝟙 Bf := by
    apply Sigma.hom_ext
    intro p
    rw [← CategoryTheory.Category.assoc, Sigma.ι_comp_desc]
    exact (show ι p ≫ i = Sigma.ι F p from rfl).trans
      (CategoryTheory.Category.comp_id (Sigma.ι F p)).symm
  intro x
  have hx := congrArg (fun f : Bf ⟶ Bf => f.hom x) he
  change ((Sigma.desc ι).hom x).val = x at hx
  obtain ⟨y, hy⟩ := ((Sigma.desc ι).hom x).property
  exact ⟨y, hy.trans hx⟩

private theorem jackson_completed_operator (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) :
    ∃ f : completed B →ₗ[S] completed B,
      (∀ b : P[e], f (algebraMap P[e] (completed B) b) =
        algebraMap P[e] (completed B) (jacksonPolynomial i b)) ∧
      Set.MapsTo f (Set.range (toCompletion B)) (Set.range (toCompletion B)) := by
  cases c with
  | regular V =>
    let E := V.fractionEquiv
    obtain ⟨d, hd⟩ := jacksonBf_exists V.toPresentation toric i
    obtain ⟨g, hg⟩ := jackson_completion_linear _ d
    let E' : V.D →ₗ[S] completed (V.toAmbient.Bf V.toPresentation.J) :=
      { E.toRingHom.toAddMonoidHom with
        map_smul' := fun r x => by
          change E (r • x) = r • E x
          rw [Algebra.smul_def, map_mul, Algebra.smul_def]
          exact congrArg (· * E x) (E.commutes (algebraMap S P[e] r)) }
    let E'' : completed (V.toAmbient.Bf V.toPresentation.J) →ₗ[S] V.D :=
      { E.symm.toRingHom.toAddMonoidHom with
        map_smul' := fun r x => by
          change E.symm (r • x) = r • E.symm x
          rw [Algebra.smul_def, map_mul, Algebra.smul_def]
          exact congrArg (· * E.symm x) (E.symm.commutes (algebraMap S P[e] r)) }
    refine ⟨E''.comp (g.comp E'), ?_, ?_⟩
    · intro b
      have hcoeff (b : P[e]) : algebraMap P[e] (completed (V.toAmbient.Bf V.toPresentation.J)) b =
          toCompletion _ (algebraMap P[e] (V.toAmbient.Bf V.toPresentation.J) b) :=
        ((toCompletion _).commutes b).symm
      change E.symm (g (E (algebraMap P[e] V.D b))) = _
      rw [E.commutes, hcoeff, hg, hd, AlgHom.commutes, E.symm.commutes]
      rfl
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := jackson_fractionComparison_surjective V (d (V.fractionComparison x))
      refine ⟨y, ?_⟩
      have he (z : V.B) : E (toCompletion V.B z) = toCompletion _ (V.fractionComparison z) :=
        DFunLike.congr_fun V.fractionEquiv_spec z
      change toCompletion V.B y = E.symm (g (E (toCompletion V.B x)))
      apply E.injective
      rw [E.apply_symm_apply, he, he, hg, hy]
  | localPolynomial _ poly =>
    obtain ⟨d, hd⟩ := jacksonBf_exists U toric i
    obtain ⟨g, hg⟩ := jackson_completion_linear _ d
    refine ⟨g, ?_, ?_⟩
    · intro b
      rw [← (toCompletion _).commutes b, hg, hd, AlgHom.commutes]
    · rintro _ ⟨x, rfl⟩
      exact ⟨d x, (hg x).symm⟩


private theorem rationalMap_includeRight_eq {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : K) :
    rationalMap f (Algebra.TensorProduct.includeRight x) =
      Algebra.TensorProduct.includeRight (f x) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

private theorem positive_denominator {K : Type*} [CommRing K]
    (m : Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)) :
    ∃ n : ℕ+, m.val = n.val := by
  obtain ⟨z, hz, hz'⟩ := m.property
  have hp : 0 < z := hz
  lift z to ℕ using hp.le
  refine ⟨⟨z, by exact_mod_cast hp⟩, ?_⟩
  change m.val = (z : K)
  simpa only [Int.cast_natCast, eq_intCast] using hz'.symm

private theorem rational_polynomial_representative {T : CommAlgCat.{0} P[e]} (m : ℕ)
    (surj : Function.Surjective (rationalMap
      (truncMap (T := CommAlgCat.of P[e] P[e]) (T' := T) (Algebra.ofId _ _) m).toRingHom))
    (a : T) : ∃ (n : ℕ+) (b : P[e]),
      reduction T m (n.val • a) = reduction T m (algebraMap P[e] T b) := by
  let K := trunc (CommAlgCat.of P[e] P[e]) m
  let L := trunc T m
  let q := (truncMap (T := CommAlgCat.of P[e] P[e]) (T' := T) (Algebra.ofId _ _) m).toRingHom
  let ιK := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := K)
  let ιL := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := L)
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let : Algebra L (ℚ ⊗[ℤ] L) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  let N := Algebra.algebraMapSubmonoid L (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight ℚ (Submonoid.pos ℤ)
  have : IsLocalization N (ℚ ⊗[ℤ] L) := IsLocalization.tensorRight ℚ (Submonoid.pos ℤ)
  obtain ⟨r, hr⟩ := surj (ιL (reduction T m a))
  obtain ⟨⟨x, d⟩, hd⟩ := IsLocalization.surj M r
  obtain ⟨n, hn⟩ := positive_denominator d
  have hx : r * ιK d.val = ιK x := hd
  rw [hn, map_natCast] at hx
  have hr' : rationalMap q r = ιL (reduction T m a) := hr
  have hq := congrArg (rationalMap q) hx
  rw [map_mul, hr', map_natCast, show rationalMap q (ιK x) = ιL (q x)
    from rationalMap_includeRight_eq q x] at hq
  have hrel : ιL (n.val • reduction T m a) = ιL (q x) := by
    rw [map_nsmul, nsmul_eq_mul, mul_comm]
    exact hq
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists N (ℚ ⊗[ℤ] L)).mp hrel
  obtain ⟨l, hl⟩ := positive_denominator c
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (parameter (CommAlgCat.of P[e] P[e])) m) x
  have hb : q (Ideal.Quotient.mk (level (parameter (CommAlgCat.of P[e] P[e])) m) b) =
      reduction T m (algebraMap P[e] T b) := rfl
  refine ⟨l * n, l.val • b, ?_⟩
  rw [hl, ← nsmul_eq_mul, ← nsmul_eq_mul, smul_smul, hb] at hc
  simpa only [PNat.mul_coe, map_nsmul] using hc

private theorem CompletionPair.jackson_representative (c : CompletionPair X Y)
    (m : ℕ+) (a : completed B) : ∃ (n : ℕ+) (b : P[e]),
      reduction (completed B) m (n.val • a) =
        reduction (completed B) m (algebraMap P[e] (completed B) b) := by
  have hm : (m.val - 1) + 1 = m.val := Nat.sub_add_cancel m.pos
  cases c with
  | regular V =>
    have h := (rational_trunc V (m.val - 1)).surjective
    rw [hm] at h
    exact rational_polynomial_representative m h a
  | localPolynomial _ poly =>
    have h := (local_rational_trunc U poly (m.val - 1)).surjective
    rw [hm] at h
    exact rational_polynomial_representative m h a


end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. At each h-precision a rational polynomial
representative can be differentiated with its integer denominator fixed.
These residues specify a unique S-linear operator on D. -/
theorem CompletionPair.exists_jacksonD (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) :
    ∃! f : completed B →ₗ[S] completed B, ∀ (m : ℕ+) (n : ℕ+) (a : completed B) (b : P[e]),
      reduction (completed B) m (n.val • a) = reduction (completed B) m (algebraMap P[e] (completed B) b) →
      reduction (completed B) m (n.val • f a) =
        reduction (completed B) m (algebraMap P[e] (completed B) (jacksonPolynomial i b)) := by
  obtain ⟨f, hf, _⟩ := jackson_completed_operator c toric i
  refine ⟨f, ?_, ?_⟩
  · intro m n a b hab
    have hm := Ideal.Quotient.eq.mp hab
    have hdiff := jackson_linear_level f m.val hm
    rw [map_sub, map_nsmul, hf] at hdiff
    exact Ideal.Quotient.eq.mpr hdiff
  · intro g hg
    ext a
    apply jackson_completion_ext
    intro m
    obtain ⟨n, b, hb⟩ := c.jackson_representative m a
    have hm := Ideal.Quotient.eq.mp hb
    have hdiff := jackson_linear_level f m.val hm
    rw [map_sub, map_nsmul, hf] at hdiff
    have hf' : reduction (completed B) m (n.val • f a) =
        reduction (completed B) m (algebraMap P[e] (completed B) (jacksonPolynomial i b)) :=
      Ideal.Quotient.eq.mpr hdiff
    have he := (hg m n a b hb).trans hf'.symm
    rw [map_nsmul, map_nsmul] at he
    let := jackson_completion_trunc_torsionFree c m.val
    exact eq_of_nsmul_eq_nsmul_of_addCommute n.ne_zero (AddCommute.all _ _) he

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The Jackson operator on the h-adic completion D. -/
@[expose] def CompletionPair.jacksonD (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) :=
  (c.exists_jacksonD toric i).exists.choose

section

private theorem jacksonD_reduction (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (m n : ℕ+) (a : completed B) (b : P[e])
    (hab : reduction (completed B) m (n.val • a) = reduction (completed B) m (algebraMap P[e] (completed B) b)) :
    reduction (completed B) m (n.val • c.jacksonD toric i a) =
      reduction (completed B) m (algebraMap P[e] (completed B) (jacksonPolynomial i b)) :=
  (c.exists_jacksonD toric i).exists.choose_spec m n a b hab

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The operator on D extends polynomial differentiation. -/
theorem CompletionPair.jacksonD_coeff (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (b : P[e]) :
    c.jacksonD toric i (algebraMap P[e] (completed B) b) =
      algebraMap P[e] (completed B) (jacksonPolynomial i b) := by
  apply jackson_completion_ext
  intro m
  let q := reduction (completed B) m
  have h₁ (a : completed B) : (1 : ℕ+).val • a = a := one_nsmul a
  have hd := jacksonD_reduction c toric i m 1 (algebraMap P[e] (completed B) b) b
    (congrArg q (h₁ (algebraMap P[e] (completed B) b)))
  exact (congrArg q (h₁ _)).symm.trans hd

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The twisted product rule holds on D. -/
theorem CompletionPair.jacksonD_mul (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (a b : completed B) :
    let deriv := c.jacksonD toric i
    let ht := algebraMap P[e] (completed B) (MvPolynomial.C h * MvPolynomial.X i)
    deriv (a * b) = deriv a * b + (a + ht * deriv a) * deriv b := by
  dsimp only
  apply jackson_completion_ext
  intro m
  let A := completed B
  let D := c.jacksonD toric i
  let inc := algebraMap P[e] A
  let q := reduction A m
  let k := inc (MvPolynomial.C h * MvPolynomial.X i)
  obtain ⟨n, u, hu⟩ := c.jackson_representative m a
  obtain ⟨l, v, hv⟩ := c.jackson_representative m b
  have huv : q ((n * l).val • (a * b)) = q (inc (u * v)) := by
    have hr : q ((n * l).val • (a * b)) = q (n.val • a) * q (l.val • b) := by
      simp only [map_mul, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]
      ring
    rw [hr, hu, hv, map_mul, map_mul]
  have hdu := jacksonD_reduction c toric i m n a u hu
  have hdv := jacksonD_reduction c toric i m l b v hv
  have hd := jacksonD_reduction c toric i m (n * l) (a * b) (u * v) huv
  have hk : inc (jacksonShift i u) = inc u + k * inc (jacksonPolynomial i u) := by
    change inc (jacksonShift i u) = inc u + inc (MvPolynomial.C h * MvPolynomial.X i) * inc (jacksonPolynomial i u)
    rw [← map_mul, ← map_add, jacksonPolynomial_difference, add_sub_cancel]
  have hr : q ((n * l).val • (D a * b + (a + k * D a) * D b)) =
      q (n.val • D a) * q (l.val • b) +
        (q (n.val • a) + q k * q (n.val • D a)) * q (l.val • D b) := by
    simp only [map_mul, map_add, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]
    ring
  change q (n.val • a) = q (inc u) at hu
  change q (l.val • b) = q (inc v) at hv
  change q (n.val • D a) = q (inc (jacksonPolynomial i u)) at hdu
  change q (l.val • D b) = q (inc (jacksonPolynomial i v)) at hdv
  have hprod : q (inc (jacksonPolynomial i (u * v))) =
      q (inc (jacksonPolynomial i u)) * q (inc v) +
        (q (inc u) + q k * q (inc (jacksonPolynomial i u))) * q (inc (jacksonPolynomial i v)) := by
    simp only [jacksonPolynomial_mul, map_add inc, map_mul inc, hk, map_add q, map_mul q]
  rw [hdu, hdv, hu, hv, ← hprod] at hr
  have he := hd.trans hr.symm
  rw [map_nsmul, map_nsmul] at he
  let := jackson_completion_trunc_torsionFree c m.val
  exact eq_of_nsmul_eq_nsmul_of_addCommute (n * l).ne_zero (AddCommute.all _ _) he

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The operator on D preserves the image of the
ordinary tensor product B before h-completion. -/
theorem CompletionPair.jacksonD_image (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) :
    Set.MapsTo (c.jacksonD toric i) (Set.range (toCompletion B)) (Set.range (toCompletion B)) := by
  obtain ⟨f, hf, hmem⟩ := jackson_completed_operator c toric i
  have he : f = c.jacksonD toric i :=
    (c.exists_jacksonD toric i).unique (fun m n a b hab => by
      have hm := Ideal.Quotient.eq.mp hab
      have hdiff := jackson_linear_level f m.val hm
      rw [map_sub, map_nsmul, hf] at hdiff
      exact Ideal.Quotient.eq.mpr hdiff)
      (jacksonD_reduction c toric i)
  rw [← he]
  exact hmem

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The shift fixes polynomials modulo h and thus
preserves the ideal (h,J). -/
theorem Presentation.jacksonShift_a (V : Presentation P[e] R) (i : Fin e) :
    Set.MapsTo (jacksonShift i) (V.a : Set P[e]) (V.a : Set P[e]) := by
  intro b hb
  have hh : (MvPolynomial.C h : P[e]) ∈ V.a := by
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hd : jacksonShift i b - b ∈ V.a := by
    rw [← jacksonPolynomial_difference]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hh)
  exact (sub_add_cancel (jacksonShift i b) b) ▸ V.a.add_mem hd hb

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The twisted product rule lowers ordinary
(h,J)-adic order of a polynomial by at most one. -/
theorem Presentation.jacksonPolynomial_a_pow (V : Presentation P[e] R) (i : Fin e) (r : ℕ) :
    Set.MapsTo (jacksonPolynomial i) (↑(V.a ^ (r + 1)) : Set P[e]) (↑(V.a ^ r) : Set P[e]) := by
  induction r with
  | zero =>
    intro b hb
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  | succ r ih =>
    intro b hb
    rw [pow_succ'] at hb
    refine Submodule.mul_induction_on hb (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [jacksonPolynomial_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (by
        rw [pow_succ']
        exact Ideal.mul_mem_mul (V.jacksonShift_a i hx) (ih hy))
    · rw [map_add]
      exact Ideal.add_mem _ hx hy

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. Polynomial differentiation descends to a
rational linear map from T at order r + 1 to T at order r. -/
theorem Presentation.exists_jacksonTrunc (V : Presentation P[e] R) (i : Fin e) (r : ℕ) :
    ∃! f : V.T (r + 1) →ₗ[ℚ] V.T r, ∀ b : P[e], f (V.toT (r + 1) b) = V.toT r (jacksonPolynomial i b) := by
  let I := V.a ^ (r + 1)
  let J := V.a ^ r
  let D : P[e] →ₗ[ℤ] P[e] := (jacksonPolynomial i).restrictScalars ℤ
  let D' : (P[e] ⧸ I) →ₗ[ℤ] (P[e] ⧸ J) :=
    (I.restrictScalars ℤ).mapQ (J.restrictScalars ℤ) D (fun _ hx => V.jacksonPolynomial_a_pow i r hx)
  let f : V.T (r + 1) →ₗ[ℚ] V.T r := D'.baseChange ℚ
  have hf (b : P[e]) : f (V.toT (r + 1) b) = V.toT r (jacksonPolynomial i b) :=
    LinearMap.baseChange_tmul D' 1 (Ideal.Quotient.mk I b)
  refine ⟨f, hf, fun g hg => ?_⟩
  ext a
  induction a using TensorProduct.inductionOn with
  | tmul w a =>
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I) a
    have he : TensorProduct.tmul ℤ w a = w • V.toT (r + 1) b := by
      rw [← hb]
      change TensorProduct.tmul ℤ w (Ideal.Quotient.mk I b) =
        TensorProduct.tmul ℤ (w • (1 : ℚ)) (Ideal.Quotient.mk I b)
      rw [smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, hg, hf]
  | add a b ha hb =>
    exact (map_add g a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add f a b).symm)

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The truncated Jackson derivative on rational order quotients. -/
@[expose] def Presentation.jacksonTrunc (V : Presentation P[e] R) (i : Fin e) (r : ℕ) :=
  (V.exists_jacksonTrunc i r).exists.choose

section

open scoped TensorProduct

private theorem jackson_trunc_coeff (V : Presentation P[e] R) (i : Fin e) (r : ℕ) (b : P[e]) :
    V.jacksonTrunc i r (V.toT (r + 1) b) = V.toT r (jacksonPolynomial i b) :=
  (V.exists_jacksonTrunc i r).exists.choose_spec b

private theorem jackson_orderProjection_eq (V : Presentation P[e] R) (A : CommAlgCat.{0} P[e])
    (r : ℕ) (bij : Function.Bijective (rationalMap
      (truncMap (T := CommAlgCat.of P[e] P[e]) (T' := A) (Algebra.ofId _ _) r).toRingHom))
    {a b : A} (hab : reduction A r a = reduction A r b) :
    V.orderProjection A r bij a = V.orderProjection A r bij b := by
  let E := AlgEquiv.ofBijective _ bij
  let q : trunc (CommAlgCat.of P[e] P[e]) r →+* P[e] ⧸ V.a ^ r :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right r)
  exact congrArg (fun z : trunc A r => rationalMap q (E.symm (Algebra.TensorProduct.includeRight z))) hab

private theorem jackson_tau_eq (c : CompletionPair X Y) {r m : ℕ+} (hr : r.val ≤ m.val)
    {a b : completed B} (hab : reduction (completed B) m a = reduction (completed B) m b) :
    Y.tau r a = Y.tau r b := by
  have hab' : reduction (completed B) r a = reduction (completed B) r b :=
    Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right hr (Ideal.Quotient.eq.mp hab))
  obtain ⟨_ | k, hk⟩ := r
  · exact (Nat.lt_irrefl 0 hk).elim
  cases c with
  | regular V => exact jackson_orderProjection_eq V.toPresentation V.D (k + 1) (rational_trunc V k) hab'
  | localPolynomial _ poly => exact jackson_orderProjection_eq U _ (k + 1) (local_rational_trunc U poly k) hab'

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The truncated derivative computes each positive
rational order projection of the derivative on D. -/
theorem CompletionPair.jacksonD_tau (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (r : ℕ+) (a : completed B) :
    Y.tau r (c.jacksonD toric i a) = U.jacksonTrunc i r.val (Y.tau (r + 1) a) := by
  obtain ⟨n, b, hb⟩ := c.jackson_representative (r + 1) a
  have hτ := jackson_tau_eq c (r := r + 1) (m := r + 1) le_rfl hb
  have hδ := jackson_tau_eq c (r := r) (m := r + 1) (by simp only [PNat.add_coe, PNat.val_ofNat]; omega)
    (jacksonD_reduction c toric i (r + 1) n a b hb)
  rw [Y.tau_coeff, map_nsmul] at hτ hδ
  let d := U.jacksonTrunc i r.val
  have he : n.val • d (Y.tau (r + 1) a) = U.toT r.val (jacksonPolynomial i b) :=
    (map_nsmul d n.val (Y.tau (r + 1) a)).symm.trans
      ((congrArg d hτ).trans (jackson_trunc_coeff U i r.val b))
  have hn : (n.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  exact (smul_right_injective (U.T r.val) hn) (by
    simpa only [Nat.cast_smul_eq_nsmul] using hδ.trans he.symm)

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. Differentiation lowers rational order by at most one. -/
theorem CompletionPair.jacksonD_F (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) (r : ℕ) :
    Set.MapsTo (c.jacksonD toric i) (Y.F (r + 1) : Set _) (Y.F r : Set _) := by
  cases r with
  | zero =>
    intro a ha
    exact Submodule.mem_top
  | succ r =>
    intro a ha
    let k : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
    have ha' : Y.tau (k + 1) a = 0 := RingHom.mem_ker.mp ha
    exact RingHom.mem_ker.mpr (show Y.tau k (c.jacksonD toric i a) = 0 by
      rw [c.jacksonD_tau toric i k a, ha']
      exact map_zero (U.jacksonTrunc i k.val))

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. Differentiation lowers the q-factorial filtration
by at most one since dᵣ divides dᵣ₊₁. -/
theorem CompletionPair.jacksonD_G (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) (r : ℕ) :
    Set.MapsTo (c.jacksonD toric i) (Y.G (r + 1) : Set _) (Y.G r : Set _) := by
  open scoped Pointwise in
  cases r with
  | zero =>
    intro a ha
    exact Submodule.mem_top
  | succ r =>
    intro a ha
    let inc := algebraMap P[e] (completed B)
    let q := algebraMap S P[e]
    let k := r + 1
    have ha' : a ∈ inc (q (d (k + 1))) • Y.F (k + 1) := ha
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha'
    have hk : d (k + 1) = d k * qInt (k + 1) := by
      rw [d_eq_prod, Finset.prod_range_succ, ← d_eq_prod]
    have hv : c.jacksonD toric i b ∈ Y.F k := c.jacksonD_F toric i k hb
    have hmem : inc (q (qInt (k + 1))) * c.jacksonD toric i b ∈ Y.F k :=
      (Y.F k).mul_mem_left _ hv
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hmem, ?_⟩
    have hD : c.jacksonD toric i (d (k + 1) • b) = d (k + 1) • c.jacksonD toric i b :=
      map_smul (c.jacksonD toric i) _ _
    have hD' : c.jacksonD toric i (inc (q (d (k + 1))) * b) =
        inc (q (d (k + 1))) * c.jacksonD toric i b := by
      rw [Algebra.smul_def, Algebra.smul_def] at hD
      exact hD
    change inc (q (d k)) • (inc (q (qInt (k + 1))) * c.jacksonD toric i b) =
      c.jacksonD toric i (inc (q (d (k + 1))) • b)
    rw [smul_eq_mul, smul_eq_mul, hD', hk, map_mul q, map_mul inc, mul_assoc]

section

private theorem jacksonPolynomial_X (i j : Fin e) :
    jacksonPolynomial i (MvPolynomial.X j) = if j = i then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    simp only [ite_true]
    rw [← pow_one (MvPolynomial.X i : P[e]), jacksonPolynomial_X_pow]
    simp only [qInt_eq_sum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, map_one, mul_one]
  · simp only [hj, ite_false]
    rw [MvPolynomial.X, jacksonPolynomial_monomial,
      Finsupp.single_eq_of_ne' hj, qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]

private theorem jackson_polynomial_specialize {K : Type*} [CommRing K]
    (inc : P[e] →+* K) (hh : inc (MvPolynomial.C h) = 0) (i : Fin e) (b : P[e]) :
    inc (jacksonPolynomial i b) = inc (MvPolynomial.pderiv i b) := by
  have hs (b : P[e]) : inc (jacksonShift i b) = inc b := by
    have hb := congrArg inc (jacksonPolynomial_difference i b)
    simp only [map_mul, hh, zero_mul, map_sub] at hb
    exact sub_eq_zero.mp hb.symm
  induction b using MvPolynomial.induction_on with
  | C a => rw [jacksonPolynomial_C, MvPolynomial.pderiv_C]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a j ha =>
    have hx : jacksonPolynomial i (MvPolynomial.X j) = MvPolynomial.pderiv i (MvPolynomial.X j) := by
      rw [jacksonPolynomial_X]
      by_cases hj : j = i
      · subst j
        simp only [ite_true, MvPolynomial.pderiv_X_self]
      · simp only [hj, ite_false, MvPolynomial.pderiv_X_of_ne hj]
    rw [jacksonPolynomial_mul, MvPolynomial.pderiv_mul, map_add, map_add,
      map_mul, map_mul, map_mul, map_mul, ha, hs, hx]

private theorem jackson_rho_coeff (c : CompletionPair X Y) (b : P[e]) :
    Y.rho (algebraMap P[e] (completed B) b) = algebraMap P[e] U.C b := by
  obtain ⟨E, he⟩ := jackson_completion_fiber c
  rw [he, RingHom.comp_apply]
  exact E.commutes b

private theorem jackson_rho_parameter (c : CompletionPair X Y) : Y.rho (parameter (completed B)) = 0 := by
  obtain ⟨E, he⟩ := jackson_completion_fiber c
  have h0 : reduction (completed B) 1 (parameter (completed B)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
  rw [he, RingHom.comp_apply, h0, map_zero]


private theorem jackson_dpow_rule {K : Type*} [CommRing K] [IsAddTorsionFree K]
    {I : Ideal K} (γ : DividedPowers I) (δ : Derivation ℤ K K)
    {x : K} (hx : x ∈ I) (n : ℕ) :
    δ (γ.dpow (n + 1) x) = γ.dpow n x * δ x := by
  apply eq_of_nsmul_eq_nsmul_of_addCommute (Nat.factorial_ne_zero (n + 1)) (AddCommute.all _ _)
  rw [← map_nsmul δ, nsmul_eq_mul, γ.factorial_mul_dpow_eq_pow hx, δ.leibniz_pow,
    Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, ← γ.factorial_mul_dpow_eq_pow hx]
  ring

end

section

private theorem jackson_specialFiber_exists (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) :
    let γ : ℕ → U.C → U.C := U.specialEnvelope.object.dividedPowers.dpow
    ∃ δ : Derivation ℤ U.C U.C,
      (∀ a : completed B, δ (Y.rho a) = Y.rho (c.jacksonD toric i a)) ∧
      (∀ b : P[e], δ (algebraMap P[e] U.C b) = algebraMap P[e] U.C (MvPolynomial.pderiv i b)) ∧
      ∀ (x : U.C), x ∈ U.specialEnvelope.object.ideal → ∀ n : ℕ,
        δ (γ (n + 1) x) = γ n x * δ x := by
  dsimp only
  let A := completed B
  let D := c.jacksonD toric i
  let I := level (parameter A) 1
  obtain ⟨E, he⟩ := jackson_completion_fiber c
  let D' : A ⧸ I →ₗ[ℤ] A ⧸ I :=
    (I.restrictScalars ℤ).mapQ (I.restrictScalars ℤ) (D.restrictScalars ℤ)
      (fun _ hx => jackson_linear_level D 1 hx)
  let f : U.C →ₗ[ℤ] U.C :=
    E.toRingHom.toAddMonoidHom.toIntLinearMap.comp
      (D'.comp E.symm.toRingHom.toAddMonoidHom.toIntLinearMap)
  have hf (a : A) : f (Y.rho a) = Y.rho (D a) := by
    rw [he]
    exact congrArg (fun z : trunc (completed B) 1 => E (D' z))
      (E.symm_apply_apply (reduction (completed B) 1 a))
  have hs : Function.Surjective Y.rho := by
    rw [he]
    exact E.surjective.comp Ideal.Quotient.mk_surjective
  have hmul (a b : U.C) : f (a * b) = a • f b + b • f a := by
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    rw [← map_mul, hf, hf, hf, smul_eq_mul, smul_eq_mul]
    have hd := congrArg Y.rho (c.jacksonD_mul toric i a b)
    have hzero : Y.rho (algebraMap P[e] (completed B) (MvPolynomial.C h)) = 0 :=
      jackson_rho_parameter c
    simp only [map_add, map_mul, hzero, zero_mul, add_zero] at hd
    exact hd.trans (by
      change Y.rho (D a) * Y.rho b + Y.rho a * Y.rho (D b) = _
      rw [add_comm, mul_comm (Y.rho (D a))])
  let δ := Derivation.mk' f hmul
  refine ⟨δ, hf, ?_, ?_⟩
  · intro b
    have hh : algebraMap P[e] U.C (MvPolynomial.C h) = 0 :=
      (jackson_rho_coeff c (MvPolynomial.C h)).symm.trans (jackson_rho_parameter c)
    change f (algebraMap P[e] U.C b) = _
    rw [← jackson_rho_coeff c b, hf, c.jacksonD_coeff, jackson_rho_coeff c (jacksonPolynomial i b)]
    exact jackson_polynomial_specialize _ hh i b
  · intro x hx n
    let γ := U.specialEnvelope.object.dividedPowers
    obtain ⟨emb, hemb, _⟩ := jackson_fiber_embedding c
    have hfree : IsAddTorsionFree U.C := jackson_fiber_torsionFree emb hemb
    exact @jackson_dpow_rule U.C _ hfree _ γ δ x hx n

end

section

open scoped Pointwise

private theorem jackson_pd_word {K : Type*} [CommRing K] {I : Ideal K}
    (γ : DividedPowers I) (δ : Derivation ℤ K K)
    (hδ : ∀ x ∈ I, ∀ n : ℕ, δ (γ.dpow (n + 1) x) = γ.dpow n x * δ x)
    (l : List (ℕ × K)) (hl : ∀ p ∈ l, p.2 ∈ I) :
    δ (l.map (fun p => γ.dpow p.1 p.2)).prod ∈ γ.pdFiltration ((l.map Prod.fst).sum - 1) := by
  induction l with
  | nil =>
    change δ 1 ∈ γ.pdFiltration 0
    rw [δ.map_one_eq_zero]
    exact Ideal.zero_mem _
  | cons p l ih =>
    obtain ⟨n, x⟩ := p
    have hx : x ∈ I := hl _ List.mem_cons_self
    have htail : ∀ p ∈ l, p.2 ∈ I := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    let w := (l.map Prod.fst).sum
    let z := (l.map (fun p => γ.dpow p.1 p.2)).prod
    have hz : z ∈ γ.pdFiltration w := γ.list_prod_dpow_mem_pdFiltration l htail le_rfl
    have hdx : δ (γ.dpow n x) ∈ γ.pdFiltration (n - 1) := by
      cases n with
      | zero => rw [γ.dpow_zero hx, δ.map_one_eq_zero]; exact Ideal.zero_mem _
      | succ n =>
        rw [hδ x hx n]
        exact Ideal.mul_mem_right _ _ (γ.dpow_mem_pdFiltration hx)
    change δ (γ.dpow n x * z) ∈ γ.pdFiltration (n + w - 1)
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
    apply Ideal.add_mem
    · exact γ.pdFiltration_antitone (show n + w - 1 ≤ n + (w - 1) by omega)
        (γ.pdFiltration_mul_le n (w - 1) (Ideal.mul_mem_mul (γ.dpow_mem_pdFiltration hx) (ih htail)))
    · exact γ.pdFiltration_antitone (show n + w - 1 ≤ w + (n - 1) by omega)
        (γ.pdFiltration_mul_le w (n - 1) (Ideal.mul_mem_mul hz hdx))

private theorem jackson_pd_factorial {K : Type*} [CommRing K] {I : Ideal K}
    (γ : DividedPowers I) (δ : Derivation ℤ K K)
    (hδ : ∀ x ∈ I, ∀ n : ℕ, δ (γ.dpow (n + 1) x) = γ.dpow n x * δ x)
    (r : ℕ) : Set.MapsTo δ ((pdSystem γ).level (r + 1) : Set K) ((pdSystem γ).level r : Set K) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists
    x ((r + 1).factorial : K) (γ.pdFiltration (r + 1))).mp hx
  have hy' : δ y ∈ γ.pdFiltration r := by
    obtain ⟨n, a, l, hl, hw, rfl⟩ := γ.mem_pdFiltration_iff.mp hy
    rw [map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (γ.pdFiltration_antitone
      (show r ≤ ((l i).map Prod.fst).sum - 1 by have hi := hw i; omega)
      (jackson_pd_word γ δ hδ (l i) (hl i))))
      (Ideal.mul_mem_right _ _ (γ.list_prod_dpow_mem_pdFiltration (l i) (hl i) ((Nat.le_succ r).trans (hw i))))
  refine (Submodule.mem_smul_pointwise_iff_exists _ (r.factorial : K) (γ.pdFiltration r)).mpr
    ⟨(↑(r + 1) : K) * δ y, Ideal.mul_mem_left _ _ hy', ?_⟩
  have he := map_nsmul δ (r + 1).factorial y
  rw [nsmul_eq_mul, nsmul_eq_mul] at he
  simp only [smul_eq_mul]
  rw [he, Nat.factorial_succ, Nat.cast_mul]
  ring

end

section

private theorem jackson_H_image (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (r : ℕ) {a : completed B} (ha : a ∈ Y.H (3 * (r + 1))) :
    c.jacksonD toric i a ∈ Y.H r := by
  obtain ⟨δ, hρ, _, hδ⟩ := jackson_specialFiber_exists c toric i
  let γ := U.specialEnvelope.object.dividedPowers
  let PD : System U.C := pdSystem (R := U.C) γ
  have hPD (n : ℕ) (a : completed B) (ha : a ∈ Y.H n) (hn : n ≠ 0) : Y.rho a ∈ PD.level n := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact ha.2
  cases r with
  | zero => exact Submodule.mem_top
  | succ r =>
    have hG : c.jacksonD toric i a ∈ Y.G (r + 1) :=
      c.jacksonD_G toric i (r + 1) (Y.H_three_le_G (r + 1 + 1) ha)
    have hceil : (r + 1) ⌈/⌉ 3 ≤ r + 1 :=
      (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mpr (by omega)
    have hp : Y.rho a ∈ PD.level (r + 1 + 1) :=
      PD.anti (by omega) (hPD _ a ha (by omega))
    have hDP : δ (Y.rho a) ∈ PD.level (r + 1) :=
      jackson_pd_factorial (K := U.C) γ δ hδ (r + 1) hp
    have hDP' : Y.rho (c.jacksonD toric i a) ∈ PD.level (r + 1) := hρ a ▸ hDP
    exact ⟨Y.G_antitone hceil hG, hDP'⟩

private theorem jackson_H_compat (z : Y.HLimit) {r s : ℕ} (h : r ≤ s) {a : completed B}
    (ha : z.val s = Ideal.Quotient.mk _ a) : z.val r = Ideal.Quotient.mk _ a :=
  ((Y.HSystem.compat z h).symm.trans
    ((congrArg (Ideal.Quotient.factor (Y.H_antitone h)) ha).trans
      (Ideal.Quotient.factor_mk (Y.H_antitone h) a)))

private theorem jackson_H_smul (s : S) (z : Y.HLimit) (r : ℕ) {a : completed B}
    (ha : z.val r = Ideal.Quotient.mk _ a) : (s • z).val r = Ideal.Quotient.mk _ (s • a) := by
  have hs : s • z = algebraMap S Y.HLimit s * z := Algebra.smul_def s z
  have ht : s • a = algebraMap S (completed B) s * a := Algebra.smul_def s a
  rw [hs, ht]
  change Ideal.Quotient.mk (Y.HSystem.level r) (algebraMap S (completed B) s) * z.val r = _
  rw [ha, map_mul]

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The continuous extension to the H-limit is
determined on representatives. H at level 3(r + 1) lies in G at r + 1, and G at r
lies in H at r by §4. -/
theorem CompletionPair.exists_jacksonCcD (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) :
    ∃! f : Y.HLimit →ₗ[S] Y.HLimit, ∀ (z : Y.HLimit) (r : ℕ) (a : completed B),
      z.val (3 * (r + 1)) = Ideal.Quotient.mk _ a →
      (f z).val r = Ideal.Quotient.mk _ (c.jacksonD toric i a) := by
  let D := c.jacksonD toric i
  let φ (r : ℕ) := 3 * (r + 1)
  have hφ : Monotone φ := fun _ _ h => Nat.mul_le_mul_left 3 (Nat.succ_le_succ h)
  have hmem (r : ℕ) : ∀ a ∈ Y.H (φ r), D a ∈ Y.H r :=
    fun _ ha => jackson_H_image c toric i r ha
  let F (r : ℕ) : ((completed B) ⧸ Y.HSystem.level (φ r)) →ₗ[S] ((completed B) ⧸ Y.HSystem.level r) :=
    ((Y.HSystem.level (φ r)).restrictScalars S).mapQ ((Y.HSystem.level r).restrictScalars S) D (hmem r)
  have hF (r : ℕ) (a : completed B) :
      F r (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (D a) := rfl
  let f (z : Y.HLimit) : Y.HLimit := ⟨fun r => F r (z.val (φ r)), by
    change (fun r => F r (z.val (φ r))) ∈ TauCeti.ringTowerLimit Y.HSystem.step
    rw [TauCeti.mem_ringTowerLimit]
    intro r
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (φ (r + 1)))
    have hb := jackson_H_compat z (hφ (Nat.le_succ r)) ha.symm
    change Ideal.Quotient.factor (Y.HSystem.anti (Nat.le_succ r)) (F (r + 1) (z.val (φ (r + 1)))) =
      F r (z.val (φ r))
    rw [← ha, hb, hF, hF, Ideal.Quotient.factor_mk]⟩
  have hf (z : Y.HLimit) (r : ℕ) (a : completed B)
      (ha : z.val (φ r) = Ideal.Quotient.mk _ a) : (f z).val r = Ideal.Quotient.mk _ (D a) :=
    (congrArg (F r) ha).trans (hF r a)
  let g : Y.HLimit →ₗ[S] Y.HLimit :=
    { toFun := f
      map_add' := fun x y => Subtype.ext (funext fun r => by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (φ r))
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (φ r))
        have hab : (x + y).val (φ r) = Ideal.Quotient.mk _ (a + b) :=
          (congrArg₂ (· + ·) ha.symm hb.symm).trans (map_add _ _ _).symm
        change (f (x + y)).val r = (f x).val r + (f y).val r
        rw [hf _ _ _ hab, hf _ _ _ ha.symm, hf _ _ _ hb.symm, map_add D, map_add])
      map_smul' := fun s z => Subtype.ext (funext fun r => by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (φ r))
        change (f (s • z)).val r = (s • f z).val r
        rw [hf _ _ _ (jackson_H_smul s z (φ r) ha.symm), map_smul D,
          jackson_H_smul s (f z) r (hf z r a ha.symm)]) }
  refine ⟨g, hf, fun g' hg' => ?_⟩
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  funext r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (φ r))
  exact (hg' z r a ha.symm).trans (hf z r a ha.symm).symm

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The Jackson operator on the completed coefficient
algebra 𝓓, for either construction of the presentation. -/
@[expose] def CompletionPair.jacksonCcD (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) :=
  (c.exists_jacksonCcD toric i).exists.choose

section

private theorem jacksonCcD_reduction (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e)
    (z : Y.HLimit) (r : ℕ) (a : completed B)
    (ha : z.val (3 * (r + 1)) = Ideal.Quotient.mk _ a) :
    (c.jacksonCcD toric i z).val r = Ideal.Quotient.mk _ (c.jacksonD toric i a) :=
  (c.exists_jacksonCcD toric i).exists.choose_spec z r a ha

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. The diagonal map from D to 𝓓 intertwines their Jackson operators. -/
theorem CompletionPair.jacksonCcD_of (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (a : completed B) :
    c.jacksonCcD toric i (Y.HSystem.of a) = Y.HSystem.of (c.jacksonD toric i a) := by
  exact Subtype.ext (funext fun r => jacksonCcD_reduction c toric i (Y.HSystem.of a) r a rfl)

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. On completed coefficients the twisted Leibniz rule
uses σ(a) = a + hTᵢ∂ᵢ(a). -/
theorem CompletionPair.jacksonCcD_mul (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e)
    (a b : Y.HLimit) :
    let deriv := c.jacksonCcD toric i
    let ht := algebraMap P[e] Y.HLimit (MvPolynomial.C h * MvPolynomial.X i)
    deriv (a * b) = deriv a * b + (a + ht * deriv a) * deriv b := by
  dsimp only
  apply Subtype.ext
  funext r
  let k := 3 * (r + 1)
  let D := c.jacksonD toric i
  let E := c.jacksonCcD toric i
  let t := algebraMap P[e] (completed B) (MvPolynomial.C h * MvPolynomial.X i)
  let π := Ideal.Quotient.mk (Y.HSystem.level r)
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a.val k)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b.val k)
  have hxy : (a * b).val k = Ideal.Quotient.mk _ (x * y) :=
    (congrArg₂ (· * ·) hx.symm hy.symm).trans (map_mul _ _ _).symm
  have hx' := jackson_H_compat a (show r ≤ k by dsimp [k]; omega) hx.symm
  have hy' := jackson_H_compat b (show r ≤ k by dsimp [k]; omega) hy.symm
  change (E (a * b)).val r = (E a).val r * b.val r + (a.val r + π t * (E a).val r) * (E b).val r
  rw [jacksonCcD_reduction c toric i _ _ _ hxy, jacksonCcD_reduction c toric i _ _ _ hx.symm,
    jacksonCcD_reduction c toric i _ _ _ hy.symm, hx', hy']
  exact (congrArg π (c.jacksonD_mul toric i x y)).trans (by
    simp only [map_mul π, map_add π]
    rfl)

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. On the integral special fibre the induced
ordinary derivation differentiates polynomial coefficients at q = 1 and obeys
the divided-power rule on the distinguished PD ideal. -/
theorem CompletionPair.jackson_specialFiber (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i : Fin e) :
    let γ : ℕ → U.C → U.C := U.specialEnvelope.object.dividedPowers.dpow
    ∃ δ : Derivation ℤ U.C U.C,
      (∀ a : completed B, δ (Y.rho a) = Y.rho (c.jacksonD toric i a)) ∧
      (∀ b : P[e], δ (algebraMap P[e] U.C b) = algebraMap P[e] U.C (MvPolynomial.pderiv i b)) ∧
      ∀ (x : U.C), x ∈ U.specialEnvelope.object.ideal → ∀ n : ℕ,
        δ (γ (n + 1) x) = γ n x * δ x :=
  jackson_specialFiber_exists c toric i

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. Under (I.1.4.2.3) reduction of the completed
Jackson derivative is the factorial-continuous extension of the derivative on C.
One extra factorial level suffices to compute the output residue. -/
theorem CompletionPair.jackson_completedFiber (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (z : Y.HLimit) (r : ℕ) (a : U.C) :
    let δ := (c.jackson_specialFiber toric i).choose
    let red := fun b : Y.HLimit => Y.specialFiberEquiv (Ideal.Quotient.mk _ b)
    (red z).val (r + 1) = Ideal.Quotient.mk _ a →
      (red (c.jacksonCcD toric i z)).val r = Ideal.Quotient.mk _ (δ a) := by
  dsimp only
  intro hz
  let k := 3 * (r + 1)
  let δ := (c.jackson_specialFiber toric i).choose
  let γ := U.specialEnvelope.object.dividedPowers
  let F : System U.C := pdSystem (R := U.C) γ
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val k)
  have hb' := jackson_H_compat z (show r + 1 ≤ k by dsimp [k]; omega) hb.symm
  have hred := Y.exists_specialFiberEquiv.choose_spec
  have he : Ideal.Quotient.mk (F.level (r + 1)) (Y.rho b) = Ideal.Quotient.mk _ a :=
    (hred z (r + 1) b hb').symm.trans hz
  have hδ := (c.jackson_specialFiber toric i).choose_spec
  have hsub : Y.rho b - a ∈ F.level (r + 1) := Ideal.Quotient.eq.mp he
  have hm : δ (Y.rho b - a) ∈ F.level r :=
    jackson_pd_factorial (K := U.C) γ δ hδ.2.2 r hsub
  have hq : Ideal.Quotient.mk (F.level r) (δ (Y.rho b)) = Ideal.Quotient.mk _ (δ a) :=
    Ideal.Quotient.eq.mpr (map_sub δ (Y.rho b) a ▸ hm)
  have hd := jacksonCcD_reduction c toric i z r b hb.symm
  exact (hred _ r _ hd).trans ((congrArg (Ideal.Quotient.mk (F.level r)) (hδ.1 b)).symm.trans hq)

section

open TauCeti MvPolynomial PreLambdaStructure
open scoped TensorProduct

-- Newton's recurrence determines each λ-coordinate on an additively torsion-free ring.
private theorem jackson_adamsPolynomial_coordinates {A : Type*} [CommRing A] [IsAddTorsionFree A]
    {a b : ℕ → A}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) :
    a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hn := h (k + 1) (Nat.succ_ne_zero k)
    rw [lambdaAdamsPoly_eq_sum, map_add, map_add, map_sum, map_sum] at hn
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      Nat.add_sub_cancel] at hn
    have hs : ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (k + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (k + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      rw [ih (i - 1) (by omega), h (k + 1 - i) (by omega)]
    rw [hs, add_right_inj, mul_assoc, mul_assoc] at hn
    have hunit : IsUnit ((-1 : A) ^ (k + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hunit.mul_left_cancel hn)

private theorem jackson_iterationPolynomial_zero_order (j : ℕ) :
    lambdaIterationPoly (j + 1) 0 = if j = 0 then 1 else 0 := by
  symm
  apply eq_lambdaIterationPoly
  intro B _ s
  rw [Multiset.powersetCard_zero_left, Multiset.map_singleton, Multiset.prod_zero]
  cases j with
  | zero => simp only [ite_true, map_one, Nat.zero_add, Multiset.esymm_one, Multiset.sum_singleton]
  | succ j =>
    have hp : ({(1 : B)} : Multiset B).powersetCard (j + 1 + 1) = 0 :=
      Multiset.powersetCard_eq_empty _ (by simp only [Multiset.card_singleton]; omega)
    simp only [Nat.succ_ne_zero, ite_false, map_zero, Multiset.esymm, hp,
      Multiset.map_zero, Multiset.sum_zero]

-- Compare the universal λ-identities through their Adams polynomials.
private theorem jackson_special_of_adams {A : Type*} [CommRing A] [IsAddTorsionFree A]
    (L : PreLambdaStructure A) (hline : L.IsLine 1) (ψ : ℕ → A →+* A)
    (hψ : ∀ n, n ≠ 0 → ∀ x, L.adams n x = ψ n x)
    (hcomp : ∀ n m x, ψ n (ψ m x) = ψ (n * m) x) : L.IsSpecial where
  isLine_one := hline
  lambda_mul n x y := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaProductPoly_zero, map_one]
    | succ n =>
      apply congrFun (jackson_adamsPolynomial_coordinates ?_) n
      intro k hk
      rw [← L.adams_eq_aeval_lambdaAdamsPoly, ← comp_aeval_apply,
        aeval_lambdaProductPoly_lambdaAdamsPoly]
      simp only [map_mul, aeval_rename,
        Sum.elim_comp_inl, Sum.elim_comp_inr, ← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk, map_mul]
  lambda_lambda n m x := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaIterationPoly_zero_left, map_one]
    | succ n =>
      cases m with
      | zero =>
        rw [L.lambda_zero, jackson_iterationPolynomial_zero_order]
        cases n with
        | zero => simp only [ite_true, map_one, L.lambda_one]
        | succ n => simpa only [Nat.succ_ne_zero, ite_false, map_zero] using
            hline.lambda_eq_zero (n := n + 1 + 1) (by omega)
      | succ m =>
        let a : ℕ → A := fun r => L.lambda (r + 1) x
        have ha (k) (hk : k ≠ 0) :
            (fun r => aeval (fun i => aeval a (lambdaIterationPoly (i + 1) (r + 1)))
              (lambdaAdamsPoly k)) = fun r => ψ k (a r) := by
          apply jackson_adamsPolynomial_coordinates
          intro l hl
          calc
            _ = aeval a (aeval (fun r => aeval
                  (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly k))
                    (lambdaAdamsPoly l)) := by simp only [comp_aeval_apply]
            _ = ψ (k * l) x := by
              rw [aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly,
                ← L.adams_eq_aeval_lambdaAdamsPoly, hψ _ (mul_ne_zero hk hl)]
            _ = _ := by
              rw [← hcomp, ← hψ l hl, L.adams_eq_aeval_lambdaAdamsPoly]
              exact comp_aeval_apply a (ψ k).toIntAlgHom _
        apply congrFun (jackson_adamsPolynomial_coordinates ?_) n
        intro k hk
        rw [← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk]
        exact (congrFun (ha k hk) m).symm

private theorem jackson_lineMonomial_special (M : Type*) [CommMonoid M] :
    (lineMonomial M).IsSpecial := by
  let ψ (n : ℕ) := MonoidAlgebra.mapDomainRingHom ℤ (powMonoidHom (α := M) n)
  have hψ (n : ℕ) (hn : n ≠ 0) (x : MonoidAlgebra ℤ M) :
      (lineMonomial M).adams n x = ψ n x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single m c =>
      rw [← MonoidAlgebra.smul_of, map_zsmul, map_zsmul, lineMonomial_adams_of hn]
      simp [ψ, MonoidAlgebra.of_apply]
  refine jackson_special_of_adams _ (by simpa only [map_one] using isLine_lineMonomial_of (1 : M))
    ψ hψ fun n m x => ?_
  have hpow : (powMonoidHom (α := M) n).comp (powMonoidHom m) = powMonoidHom (n * m) := by
    ext y
    simp only [MonoidHom.comp_apply, powMonoidHom_apply, ← pow_mul, Nat.mul_comm m n]
  exact (RingHom.congr_fun ((MonoidAlgebra.mapDomainRingHom_comp (R := ℤ) _ _).symm) x).trans
    (congrArg (fun f : M →* M => MonoidAlgebra.mapDomainRingHom ℤ f x) hpow)

private def jackson_pullbackLambda {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (L : PreLambdaStructure B) : PreLambdaStructure A where
  lambda n x := e.symm (L.lambda n (e x))
  lambda_zero x := by rw [L.lambda_zero, map_one]
  lambda_one x := by rw [L.lambda_one, RingEquiv.symm_apply_apply]
  lambda_add n x y := by simp only [map_add, L.lambda_add, map_sum, map_mul]

private def jackson_pullbackLambdaHom {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (L : PreLambdaStructure B) : PreLambdaHom (jackson_pullbackLambda e L) L where
  toRingHom := e
  map_lambda' n x := e.apply_symm_apply (L.lambda n (e x))

private theorem jackson_pullback_adams_eq_pow {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (L : PreLambdaStructure B) (a : A) (n : ℕ)
    (hpow : L.adams n (e a) = (e a) ^ n) :
    (jackson_pullbackLambda e L).adams n a = a ^ n := by
  apply e.injective
  exact ((jackson_pullbackLambdaHom e L).map_adams n a).trans (hpow.trans (map_pow e a n).symm)

private theorem jackson_toricData {A M : Type*} [CommRing A] [CommMonoid M]
    (e : A ≃+* MonoidAlgebra ℤ M) :
    ∃ L : PreLambdaStructure A, L.IsSpecial ∧
      ∀ (a : A) (m : M), e a = MonoidAlgebra.of ℤ M m →
        ∀ n : ℕ, n ≠ 0 → L.adams n a = a ^ n := by
  let f := jackson_pullbackLambdaHom e (lineMonomial M)
  refine ⟨jackson_pullbackLambda e _, (jackson_lineMonomial_special M).of_injective f e.injective,
    fun a m ha n hn => jackson_pullback_adams_eq_pow e _ a n ?_⟩
  exact ha ▸ (isLine_lineMonomial_of m).adams_eq_pow hn

private def jackson_mvPolynomialOverBaseEquiv (ι : Type*) :
    MvPolynomial (ι ⊕ PUnit.{1}) ℤ ≃+* MvPolynomial ι S :=
  (MvPolynomial.sumAlgEquiv ℤ ι PUnit.{1}).toRingEquiv.trans
    (MvPolynomial.mapEquiv ι (MvPolynomial.uniqueAlgEquiv ℤ PUnit.{1}).toRingEquiv)

private theorem jackson_toricMvPolynomial (ι : Type*) :
    ∃ L : PreLambdaStructure (MvPolynomial ι S), L.IsSpecial ∧
      (∀ n : ℕ, n ≠ 0 → L.adams n (MvPolynomial.C Polynomial.X) =
        (MvPolynomial.C Polynomial.X) ^ n) ∧
      (∀ (i : ι) (n : ℕ), n ≠ 0 → L.adams n (MvPolynomial.X i) = MvPolynomial.X i ^ n) := by
  let e := jackson_mvPolynomialOverBaseEquiv ι
  let f := AddMonoidAlgebra.toMultiplicative ℤ ((ι ⊕ PUnit.{1}) →₀ ℕ)
  obtain ⟨L, hL, hpow⟩ := jackson_toricData (e.symm.trans f)
  have hX (i : ι ⊕ PUnit.{1}) :
      f (X i) = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (Finsupp.single i 1)) :=
    AddMonoidAlgebra.toMultiplicative_single _ _
  have hq : e (X (.inr PUnit.unit)) = C Polynomial.X := by
    simp only [e, jackson_mvPolynomialOverBaseEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      sumAlgEquiv_X_inr, mapEquiv_apply, map_C]
    exact congrArg MvPolynomial.C (MvPolynomial.eval₂_X _ _ _)
  have ht (i : ι) : e (X (.inl i)) = X i := by
    simp only [e, jackson_mvPolynomialOverBaseEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      sumAlgEquiv_X_inl, mapEquiv_apply, map_X]
  refine ⟨L, hL, hpow _ (Multiplicative.ofAdd (Finsupp.single (.inr PUnit.unit) 1)) ?_,
    fun i => hpow _ (Multiplicative.ofAdd (Finsupp.single (.inl i) 1)) ?_⟩
  · rw [← hq, RingEquiv.trans_apply, e.symm_apply_apply, hX]
  · rw [← ht i, RingEquiv.trans_apply, e.symm_apply_apply, hX]

private theorem jackson_span_variables_cancel {A σ : Type*} [CommRing A]
    {s : Set σ} {i : σ} (hi : i ∉ s) (f : MvPolynomial σ A)
    (hf : MvPolynomial.X i * f ∈ Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ A))) :
    f ∈ Ideal.span (MvPolynomial.X '' s : Set (MvPolynomial σ A)) := by
  classical
  rw [mem_ideal_span_X_image, support_X_mul] at hf
  apply mem_ideal_span_X_image.mpr
  intro m hm
  obtain ⟨j, hj, hne⟩ := hf (Finsupp.single i 1 + m)
    (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
  refine ⟨j, hj, ?_⟩
  simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi),
    zero_add] using hne

private theorem jackson_variables_regular {A σ : Type*} [CommRing A]
    (l : List σ) (hl : l.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ A) (l.map (MvPolynomial.X (R := A))) := by
  refine ⟨fun i hi => ?_⟩
  have hi' : i < l.length := by simpa only [List.length_map] using hi
  have hnot : l[i] ∉ l.take i := by
    have hh := hl.take (i := i + 1)
    rw [List.take_succ_eq_append_getElem hi', List.pairwise_append] at hh
    exact fun hm => hh.2.2 _ hm _ (List.mem_singleton_self _) rfl
  have hI : Ideal.ofList ((l.map (MvPolynomial.X : σ → MvPolynomial σ A)).take i) =
      Ideal.span (MvPolynomial.X '' {j | j ∈ l.take i}) := by
    rw [Ideal.ofList, ← List.map_take]
    congr 1
    ext p
    simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  rw [hI, Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_map,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  exact fun f hf => jackson_span_variables_cancel hnot f hf

private theorem jackson_plane_regular (n : ℕ) (f : Fin n → Fin 2) (hf : Function.Injective f) :
    RelativelyRegular P[2] (List.ofFn fun i => MvPolynomial.X (f i)) := by
  have hn := List.nodup_ofFn_ofInjective hf
  have hreg (A : Type) [CommRing A] :
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) A)
        (List.ofFn fun i => MvPolynomial.X (R := A) (f i)) := by
    simpa only [List.map_ofFn, Function.comp_def] using
      jackson_variables_regular (A := A) _ hn
  refine ⟨hreg S, fun t => ?_⟩
  let K := t.asIdeal.ResidueField
  let E : MvPolynomial (Fin 2) K ≃ₐ[K] t.asIdeal.Fiber P[2] :=
    (MvPolynomial.algebraTensorAlgEquiv S K).symm
  have he (j : Fin 2) : E (MvPolynomial.X j) =
      Algebra.TensorProduct.includeRight (R := S) (A := K) (MvPolynomial.X j) :=
    MvPolynomial.algebraTensorAlgEquiv_symm_X S K j
  let := RingHomInvPair.of_ringEquiv E.toRingEquiv
  let := RingHomInvPair.of_ringEquiv E.toRingEquiv.symm
  have hr := (E.toRingEquiv.toSemilinearEquiv.isWeaklyRegular_congr'
    (List.ofFn fun i => MvPolynomial.X (R := K) (f i))).mp (hreg K)
  simpa only [List.map_ofFn, Function.comp_def, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, he] using hr

private theorem jackson_qInt_two : qInt 2 = 1 + Polynomial.X := by
  rw [qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, pow_one]

private theorem jackson_qInt_two_ne_zero : qInt 2 ≠ 0 := by
  intro hq
  have he := congrArg (Polynomial.evalRingHom (1 : ℤ)) hq
  rw [jackson_qInt_two, map_add, map_one, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_X] at he
  norm_num at he

end

/-- Paper: Complete §I.1.5.1. Evaluation at the origin of the toric polynomial plane
is a joint witness with two regular equations and a nonzero derivative. -/
theorem jackson_plane_setup :
    ∃ V : Setup P[2] S, V.toAmbient.IsToric ∧ V.indices = Set.Iio 2 ∧
      (∀ i : Fin 2, V.ε (MvPolynomial.X i) = 0) ∧
      jacksonPolynomial (0 : Fin 2) (MvPolynomial.X 0 ^ 2) =
        MvPolynomial.C (qInt 2) * MvPolynomial.X 0 ∧
      jacksonPolynomial (0 : Fin 2) (MvPolynomial.X 0 ^ 2) ≠ 0 := by
  obtain ⟨L, hL, hq, ht⟩ := jackson_toricMvPolynomial (Fin 2)
  let ε : P[2] →ₐ[S] S := MvPolynomial.aeval fun _ => 0
  let x (s : Set.Iio (2 : ℕ)) : P[2] := MvPolynomial.X ⟨s.val, s.property⟩
  have hs : Set.range x = (MvPolynomial.X (R := S)) '' (Set.univ : Set (Fin 2)) := by
    ext b
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, j.property⟩, Set.mem_univ _, rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨⟨j.val, j.isLt⟩, rfl⟩
  let hSmooth : Algebra.Smooth S P[2] := ⟨inferInstance, inferInstance⟩
  let V : Setup P[2] S :=
    { lambda := L
      special := hL
      adams_q := hq
      flat := inferInstance
      indSmooth := CategoryTheory.ObjectProperty.le_ind
        (fun A : CommAlgCat S => Algebra.Smooth S A) _ hSmooth
      smooth := inferInstance
      ε := ε
      onto := fun a => ⟨MvPolynomial.C a, MvPolynomial.algHom_C ε a⟩
      indices := Set.Iio 2
      lower := IsLowerSet.Iio 2
      x := x
      generates := by
        rw [hs, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
        ext b
        simp only [Set.compl_univ, Set.mem_empty_iff_false, ite_false]
        change (MvPolynomial.aeval (fun _ : Fin 2 => 0) b = (0 : P[2])) ↔ ε b = 0
        rw [MvPolynomial.aeval_zero', MvPolynomial.aeval_zero', MvPolynomial.algebraMap_eq,
          Algebra.algebraMap_self, RingHom.id_apply]
        exact map_eq_zero_iff _ (MvPolynomial.C_injective (Fin 2) S)
      regular := fun n hn => by
        let f (i : Fin n) : Fin 2 := ⟨i.val, hn i⟩
        exact jackson_plane_regular n f (fun a b hab => Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) hab)) }
  have he : jacksonPolynomial (0 : Fin 2) (MvPolynomial.X 0 ^ 2) =
      MvPolynomial.C (qInt 2) * MvPolynomial.X 0 := by
    rw [jacksonPolynomial_X_pow, show 2 - 1 = 1 by decide, pow_one]
  refine ⟨V, fun p j => ht j _ p.property.ne_zero, rfl, fun j => MvPolynomial.aeval_X _ j, he, ?_⟩
  rw [he]
  exact mul_ne_zero (fun h => jackson_qInt_two_ne_zero
    (MvPolynomial.C_injective _ _ (h.trans (map_zero _).symm))) (MvPolynomial.X_ne_zero _)

section

open scoped TensorProduct Pointwise

private theorem jackson_T_one_nonzero (V : Setup P[2] S) : (1 : V.toPresentation.T 1) ≠ 0 := by
  let ev : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  let f := ev.comp V.ε.toRingHom
  have ha : V.toPresentation.a ^ (1 : ℕ) ≤ RingHom.ker f := by
    rw [pow_one, Presentation.a]
    apply sup_le
    · intro b hb
      have hb' : V.ε.toRingHom b = 0 := RingHom.mem_ker.mp hb
      exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, hb', map_zero])
    · apply Ideal.span_le.mpr
      intro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      have hv : V.ε.toRingHom (algebraMap S P[2] h) = h := V.ε.commutes h
      apply RingHom.mem_ker.mpr
      rw [RingHom.comp_apply, hv]
      simp only [ev, h, map_sub, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sub_self]
  let q := Ideal.Quotient.lift (V.toPresentation.a ^ 1) f (fun _ hb => RingHom.mem_ker.mp (ha hb))
  let g : V.toPresentation.T 1 →ₐ[ℚ] ℚ := AlgHom.liftEquiv ℤ ℚ _ ℚ q.toIntAlgHom
  intro h
  exact one_ne_zero ((map_one g).symm.trans ((congrArg g h).trans (map_zero g)))

open scoped Pointwise in
private theorem jackson_ccD_coeff_order_one (V : Setup P[2] S) {b c : P[2]}
    (h : algebraMap P[2] V.ccD b = algebraMap P[2] V.ccD c) :
    V.toPresentation.toT 1 b = V.toPresentation.toT 1 c := by
  let Y := OrderRing.onD V
  have hq : Ideal.Quotient.mk (Y.HSystem.level 3) (algebraMap P[2] V.D b) =
      Ideal.Quotient.mk (Y.HSystem.level 3) (algebraMap P[2] V.D c) :=
    congrArg (fun z : V.ccD => z.val 3) h
  have hG : algebraMap P[2] V.D b - algebraMap P[2] V.D c ∈ Y.G 1 :=
    Y.H_three_le_G 1 (Ideal.Quotient.eq.mp hq)
  have hF : algebraMap P[2] V.D b - algebraMap P[2] V.D c ∈ Y.F 1 :=
    Submodule.smul_le_self_of_tower _ (Y.F 1) hG
  have ht : Y.tau 1 (algebraMap P[2] V.D b - algebraMap P[2] V.D c) = 0 := RingHom.mem_ker.mp hF
  have hone : (1 : ℕ+).val = 1 := rfl
  rwa [map_sub, sub_eq_zero, Y.tau_coeff, Y.tau_coeff, hone] at ht


private theorem jackson_d_two : d 2 = qInt 2 := by
  have h₁ : qInt 1 = 1 := by rw [qInt_eq_sum, Finset.range_one, Finset.sum_singleton, pow_zero]
  rw [d_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, zero_add, h₁, one_mul, one_mul]

private theorem jackson_C_evaluation (V : Setup P[2] S) :
    ∃ f : V.toPresentation.C →+* ℚ,
      f (algebraMap P[2] V.toPresentation.C (MvPolynomial.X 0)) = 1 ∧
      f (algebraMap P[2] V.toPresentation.C (MvPolynomial.C (qInt 2))) = 2 := by
  let U := V.toPresentation
  let A := CommAlgCat.of P[2] P[2]
  let K := trunc A 1
  let ε : P[2] →ₐ[S] S := MvPolynomial.aeval fun _ => 1
  let ev := (Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1).comp ε.toRingHom
  have hc (b : S) : ev (MvPolynomial.C b) = Polynomial.eval₂ (Int.castRingHom ℚ) 1 b := by
    change (Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1) (ε (MvPolynomial.C b)) = _
    rw [MvPolynomial.algHom_C]
    rfl
  have hh : ev (parameter A) = 0 := by
    change ev (MvPolynomial.C h) = 0
    rw [hc, h, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one, sub_self]
  have hker : level (parameter A) 1 ≤ RingHom.ker ev := by
    rw [level, pow_one]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hh))
  let ev' : K →+* ℚ := Ideal.Quotient.lift _ ev (fun _ ha => RingHom.mem_ker.mp (hker ha))
  let f := AlgHom.liftEquiv ℤ ℚ K ℚ ev'.toIntAlgHom
  obtain ⟨g, _, hg⟩ := integral_fiber_embedding V
  have he (b : P[2]) : f (g (algebraMap P[2] U.C b)) = ev b := by
    have hb : g (algebraMap P[2] U.C b) =
        Algebra.TensorProduct.includeRight (algebraMap P[2] K b) := DFunLike.congr_fun hg b
    rw [hb]
    rw [Algebra.TensorProduct.includeRight_apply, AlgHom.liftEquiv_tmul, one_smul]
    rfl
  refine ⟨f.toRingHom.comp g, ?_, ?_⟩
  · change f (g (algebraMap P[2] U.C (MvPolynomial.X 0))) = 1
    rw [he]
    change (Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1) (ε (MvPolynomial.X 0)) = _
    rw [show ε (MvPolynomial.X 0) = (1 : S) from MvPolynomial.aeval_X _ _, map_one]
  · change f (g (algebraMap P[2] U.C (MvPolynomial.C (qInt 2)))) = 2
    rw [he, hc, jackson_qInt_two, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
    norm_num

end

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. At the origin the derivative of the first
2-fraction T₀²/[2]q is T₀ and is nonzero. The polynomial d₂T₀² tests the
second G-level in D, and differentiating T₀ gives a nonzero unit in 𝓓. -/
theorem jackson_coefficient_witness :
    let V := jackson_plane_setup.choose
    let toric := jackson_plane_setup.choose_spec.1
    let c := CompletionPair.regular V
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let t : P[2] := MvPolynomial.X 0
    let inc := algebraMap P[2] (Localization (V.toAmbient.denoms p))
    let u := V.toAmbient.fraction p t
    let a := algebraMap P[2] V.D (MvPolynomial.C (d 2) * t ^ 2)
    u ∈ V.toAmbient.Ef V.toPresentation.J p ∧ V.toAmbient.jacksonLocalization p 0 u = inc t ∧
      inc t ≠ 0 ∧ a ∈ (OrderRing.onD V).G 2 ∧ c.jacksonD toric 0 a ≠ 0 ∧
      c.jacksonCcD toric 0 (algebraMap P[2] V.ccD t) = 1 ∧ (1 : V.ccD) ≠ 0 := by
  intro V toric c p t inc u a
  let Y := OrderRing.onD V
  let U := V.toPresentation
  have htJ : t ∈ U.J := RingHom.mem_ker.mpr (jackson_plane_setup.choose_spec.2.2.1 0)
  have ht : jacksonPolynomial (0 : Fin 2) t = 1 := by
    simp only [t, jacksonPolynomial_X, ite_true]
  have hu : u ∈ V.toAmbient.Ef U.J p :=
    Algebra.subset_adjoin ⟨t, htJ, 0, rfl⟩
  have hdu : V.toAmbient.jacksonLocalization p 0 u = inc t := by
    have hcalc := V.toAmbient.jackson_fraction toric p 0 t
    change V.toAmbient.jacksonLocalization p 0 u =
      inc (MvPolynomial.X 0 ^ (p.val - 1) * V.lambda.adams p.val (jacksonPolynomial 0 t)) at hcalc
    rw [ht, V.special.adams_apply_one p.property.ne_zero, mul_one, show p.val - 1 = 1 by decide,
      pow_one] at hcalc
    exact hcalc
  have htnz : inc t ≠ 0 := by
    intro hzero
    exact MvPolynomial.X_ne_zero (0 : Fin 2)
      ((IsLocalization.injective _ (jackson_loc_denoms_regular _ toric p)) (hzero.trans (map_zero inc).symm))
  have htF : algebraMap P[2] V.D (t ^ 2) ∈ Y.F 2 := by
    have hm : t ^ 2 ∈ U.a ^ 2 := Ideal.pow_mem_pow (Ideal.mem_sup_left htJ) 2
    have hzero : U.toT 2 (t ^ 2) = 0 :=
      (congrArg (Algebra.TensorProduct.includeRight (A := ℚ) (R := ℤ))
        (Ideal.Quotient.eq_zero_iff_mem.mpr hm)).trans (map_zero _)
    exact RingHom.mem_ker.mpr ((Y.tau_coeff 2 (t ^ 2)).trans hzero)
  have haG : a ∈ Y.G 2 := by
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, htF, ?_⟩
    exact (map_mul (algebraMap P[2] V.D) _ _).symm
  have hda : c.jacksonD toric 0 a ≠ 0 := by
    intro hz
    obtain ⟨f, hf, hq⟩ := jackson_C_evaluation V
    have hcalc : c.jacksonD toric 0 a =
        algebraMap P[2] V.D (MvPolynomial.C (d 2) * (MvPolynomial.C (qInt 2) * t)) := by
      refine (c.jacksonD_coeff toric 0 _).trans (congrArg (algebraMap P[2] V.D) ?_)
      rw [jacksonPolynomial_mul, jacksonPolynomial_C, jacksonShift_C, zero_mul, zero_add]
      exact congrArg (MvPolynomial.C (d 2) * ·) jackson_plane_setup.choose_spec.2.2.2.1
    have hr : Y.rho (algebraMap P[2] V.D
        (MvPolynomial.C (d 2) * (MvPolynomial.C (qInt 2) * t))) =
        algebraMap P[2] U.C (MvPolynomial.C (d 2) * (MvPolynomial.C (qInt 2) * t)) :=
      jackson_rho_coeff c _
    have hg := congrArg (fun y : V.D => f (Y.rho y)) (hcalc.symm.trans hz)
    change f (Y.rho (algebraMap P[2] V.D
      (MvPolynomial.C (d 2) * (MvPolynomial.C (qInt 2) * t)))) = f (Y.rho 0) at hg
    rw [hr, map_zero Y.rho, map_zero f, jackson_d_two, map_mul, map_mul, map_mul, map_mul, hq, hf] at hg
    norm_num at hg
  have hcc : c.jacksonCcD toric 0 (algebraMap P[2] V.ccD t) = 1 := by
    have hD : c.jacksonD toric 0 (algebraMap P[2] V.D t) = 1 :=
      (c.jacksonD_coeff toric 0 t).trans (by rw [ht, map_one])
    exact (c.jacksonCcD_of toric 0 (algebraMap P[2] V.D t)).trans
      ((congrArg Y.HSystem.of hD).trans (map_one Y.HSystem.of))
  have hnz : (1 : V.ccD) ≠ 0 := by
    intro he
    have he' : algebraMap P[2] V.ccD 1 = algebraMap P[2] V.ccD 0 := by
      rw [map_one, map_zero, he]
    have hz := jackson_ccD_coeff_order_one V he'
    exact jackson_T_one_nonzero V ((map_one _).symm.trans (hz.trans (map_zero _)))
  exact ⟨hu, hdu, htnz, haG, hda, hcc, hnz⟩

/-- Paper: Complete Lemma I.1.5.1.1, p. 40. At the origin T₀ gives a unit derivative
from rational order two to order one. On C its divided square has derivative
the nonzero class of T₀. -/
theorem jackson_fiber_witness :
    let V := jackson_plane_setup.choose
    let U := V.toPresentation
    let t : P[2] := MvPolynomial.X 0
    let x := algebraMap P[2] U.C t
    let δ := ((CompletionPair.regular V).jackson_specialFiber jackson_plane_setup.choose_spec.1 0).choose
    U.jacksonTrunc 0 1 (U.toT 2 t) = 1 ∧ (1 : U.T 1) ≠ 0 ∧
      x ∈ U.specialEnvelope.object.ideal ∧
      δ (U.specialEnvelope.object.dividedPowers.dpow 2 x) = x ∧ x ≠ 0 := by
  intro V U t x δ
  let c := CompletionPair.regular V
  let toric := jackson_plane_setup.choose_spec.1
  have htJ : t ∈ U.J := RingHom.mem_ker.mpr (jackson_plane_setup.choose_spec.2.2.1 0)
  have hx : x ∈ U.specialEnvelope.object.ideal :=
    U.specialEnvelope.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ htJ))
  have hδ := (c.jackson_specialFiber toric 0).choose_spec
  have hdx : δ x = 1 := by
    change δ (algebraMap P[2] U.C t) = 1
    refine (hδ.2.1 t).trans ?_
    change algebraMap P[2] U.C (MvPolynomial.pderiv 0 (MvPolynomial.X 0)) = 1
    rw [MvPolynomial.pderiv_X_self, map_one]
  have hd : δ (U.specialEnvelope.object.dividedPowers.dpow 2 x) = x := by
    let γ : ℕ → U.C → U.C := U.specialEnvelope.object.dividedPowers.dpow
    let δ' : Derivation ℤ U.C U.C := δ
    have hγ : γ 1 x = x := U.specialEnvelope.object.dividedPowers.dpow_one hx
    have hd : δ' (γ 2 x) = γ 1 x * δ' x := hδ.2.2 x hx 1
    have hdx' : δ' x = 1 := hdx
    exact hd.trans (by rw [hγ, hdx', mul_one])
  have ht : jacksonPolynomial (0 : Fin 2) t = 1 := by
    simp only [t, jacksonPolynomial_X, ite_true]
  have hT : U.jacksonTrunc 0 1 (U.toT 2 t) = 1 :=
    (jackson_trunc_coeff U 0 1 t).trans (by rw [ht, map_one])
  have hxne : x ≠ 0 := by
    obtain ⟨f, hf, _⟩ := jackson_C_evaluation V
    intro hzero
    exact one_ne_zero (hf.symm.trans ((congrArg f hzero).trans (map_zero f)))
  exact ⟨hT, jackson_T_one_nonzero V, hx, hd, hxne⟩

end Masullo.ADII
