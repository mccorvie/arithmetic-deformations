module

public import Masullo.Supplement.HabiroTests.ToricDiagonalFiltration
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Masullo.PartI.Chapter3.HodgeTate.AdamsEnlargements_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §10.4, p. 35 (TeX lines 2724–2770). Two enlargements `B^ord` and
`B^Ad` of the actual fractional algebra inside the common localization, the action
of labelled substitutions, and their filtrations (10.4.3). Their factorial
completions and Lemma 10.4.1 are in `Sec10f`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### The common localization -/

/-- Paper: Complete §I.3.1.2. The common denominators: all cyclotomic polynomials
`t_j = Φ_j(q)`, `j > 1`, and the nonzero integers. -/
@[expose] def commonDenominators (e : ℕ) : Submonoid P[e] :=
  Submonoid.closure ({x | ∃ j, 1 < j ∧ x = algebraMap S P[e] (cycl j)} ∪
    {x | ∃ n : ℤ, n ≠ 0 ∧ x = (n : P[e])})

/-- Paper: Complete §I.3.1.2. The cyclotomic denominators belong to the common denominators. -/
theorem cycl_mem_commonDenominators (e : ℕ) {j : ℕ} (hj : 1 < j) :
    algebraMap S P[e] (cycl j) ∈ commonDenominators e :=
  Submonoid.subset_closure (Or.inl ⟨j, hj, rfl⟩)

/-- Paper: Complete §I.3.1.2. The fraction `f/t_j` in the common localization. -/
@[expose] def frac {e : ℕ} (f : P[e]) {j : ℕ} (hj : 1 < j) : Localization (commonDenominators e) :=
  Localization.mk f ⟨_, cycl_mem_commonDenominators e hj⟩

/-- Paper: Complete §I.3.1.2. An order `j` with at least two distinct prime factors. -/
@[expose] def TwoPrimes (j : ℕ) : Prop := 2 ≤ j.primeFactors.card

/-- Paper: Complete §I.3.1.2. Such an order is larger than one. -/
theorem TwoPrimes.one_lt {j : ℕ} (hj : TwoPrimes j) : 1 < j := by
  by_contra hlt
  interval_cases j <;> simp [TwoPrimes] at hj

/-- Paper: Complete §I.3.1.2. Such an order is not a prime power. -/
theorem TwoPrimes.not_isPrimePow {j : ℕ} (hj : TwoPrimes j) : ¬ IsPrimePow j := by
  intro hp
  obtain ⟨p, k, hp, hk, rfl⟩ := hp
  rw [TwoPrimes, Nat.primeFactors_prime_pow hk.ne' hp.nat_prime, Finset.card_singleton] at hj
  omega

/-- Paper: Complete §I.3.1.2. Non-vacuity: `6 = 2·3` has two distinct prime factors. -/
theorem twoPrimes_six : TwoPrimes 6 := by
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul two_ne_zero three_ne_zero,
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  rw [TwoPrimes, h6]
  decide

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. All the newly inverted denominators satisfy
`t_j(1) = 1`. -/
theorem cycl_eval_one {j : ℕ} (hj : TwoPrimes j) : (cycl j).eval 1 = 1 :=
  Polynomial.eval_one_cyclotomic_of_not_isPrimePow (by have := hj.one_lt; omega)
    hj.not_isPrimePow

/-- Paper: Complete §I.3.1.2. The two enlargements `ν = ord` and `ν = Ad`. -/
inductive Enlargement
  | ord
  | ad

end Masullo.ADII.Hab

namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Sec10eHelpers

private theorem sec10e_orbit_qInt {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      algebraMap S P (cycl (p.val ^ (j + 1))) := by
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ p.val :=
    (congrFun hφ _).trans (L.adams_q _ p.property.ne_zero)
  have key : ∀ j, (φ : P → P)^[j] (algebraMap S P (qInt p.val)) =
      ∑ i ∈ Finset.range p.val, ((algebraMap S P Polynomial.X) ^ (p.val ^ j)) ^ i := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]
  rw [← hφ, key, cycl, Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum]
  simp only [map_pow]

private theorem sec10e_cycl_eval_one_ne_zero {j : ℕ} (hj : 1 < j) : (cycl j).eval 1 ≠ 0 := by
  by_cases hp : IsPrimePow j
  · obtain ⟨p, k, hp, hk, rfl⟩ := hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have : Fact p.Prime := ⟨hp.nat_prime⟩
    rw [cycl, Polynomial.eval_one_cyclotomic_prime_pow]
    exact_mod_cast hp.nat_prime.ne_zero
  · rw [cycl, Polynomial.eval_one_cyclotomic_of_not_isPrimePow (by omega) hp]
    exact one_ne_zero

private theorem sec10e_toT_pow_eq_zero {P : Type*} [CommRing P] [Algebra S P] {R : Type*}
    [CommRing R] [Algebra S R] (V : Presentation P R) (n : ℕ) {x : P} (hx : x ∈ V.a) :
    V.toT n x ^ n = 0 := by
  rw [← map_pow]
  change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
    (Ideal.Quotient.mk (V.a ^ n) (x ^ n)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n), map_zero]

private theorem sec10e_isUnit_toT_scalar {P : Type*} [CommRing P] [Algebra S P] {R : Type*}
    [CommRing R] [Algebra S R] (V : Presentation P R) (n : ℕ) (s : S) (hs : s.eval 1 ≠ 0) :
    IsUnit (V.toT n (algebraMap S P s)) := by
  obtain ⟨g, hg⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := s)
  have hs' : s = Polynomial.C (s.eval 1) + h * g := by
    rw [h, ← Polynomial.C_1, ← hg]; ring
  have hmem : algebraMap S P (h * g) ∈ V.a := by
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hnil : IsNilpotent (V.toT n (algebraMap S P (h * g))) :=
    ⟨n, sec10e_toT_pow_eq_zero V n hmem⟩
  have hc : V.toT n (algebraMap S P (Polynomial.C (s.eval 1))) = ((s.eval 1 : ℤ) : V.T n) :=
    eq_intCast ((V.toT n).comp ((algebraMap S P).comp Polynomial.C)) (s.eval 1)
  have hu : IsUnit (((s.eval 1 : ℤ) : V.T n)) := by
    have hs0 : ((s.eval 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hs0).map (algebraMap ℚ (V.T n))
  rw [hs', map_add, map_add, hc]
  exact hnil.isUnit_add_left_of_commute hu (Commute.all _ _)

private theorem sec10e_mk_congr {M : Type*} [CommRing M] {N : Submonoid M} {a a' : M} {s s' : N}
    (ha : a = a') (hs : (s : M) = s') : Localization.mk a s = Localization.mk a' s' := by
  rw [ha, Subtype.ext hs]

private theorem sec10e_adams_iterate {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (p b : ℕ) (f : P) :
    (L.lambda.adams p)^[b + 1] f = L.lambda.adams (p ^ (b + 1)) f := by
  induction b with
  | zero => rw [zero_add, pow_one, Function.iterate_one]
  | succ b ih => rw [Function.iterate_succ_apply', ih, L.special.adams_adams, ← pow_succ']

open TauCeti in
private theorem sec10e_frac_iterate_mem {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (J : Ideal P) (p : Nat.Primes) {f : P} (hf : f ∈ J) (b : ℕ) :
    ∃ y : L.Ef J p, (y : Localization (L.denoms p)) =
      Localization.mk ((L.lambda.adams p.val)^[b + 1] f)
        ⟨(L.lambda.adams p.val)^[b] (algebraMap S P (qInt p.val)),
          (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
            (Submonoid.subset_closure ⟨b, rfl⟩)⟩ := by
  induction b with
  | zero => exact ⟨⟨L.fraction p f, Algebra.subset_adjoin ⟨f, hf, 0, rfl⟩⟩, rfl⟩
  | succ b ih =>
    obtain ⟨y, hy⟩ := ih
    have : Fact p.val.Prime := ⟨p.property⟩
    let := L.deltaRing p
    let := L.localizationDelta p
    have hfrobP : ∀ x : P, DeltaRing.frobenius p.val P x = L.lambda.adams p.val x := fun x =>
      (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
        (L.special.adamsRingHom p.property.ne_zero) _) x).trans
        (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x)
    have hmem : DeltaRing.frobenius p.val (Localization (L.denoms p))
        (y : Localization (L.denoms p)) ∈ L.Ef J p := by
      rw [DeltaRing.frobenius_apply]
      exact add_mem (pow_mem y.property _)
        (mul_mem (natCast_mem _ _) (L.delta_mem_Ef J p _ y.property))
    exact ⟨⟨_, hmem⟩, (congrArg (DeltaRing.frobenius p.val (Localization (L.denoms p))) hy).trans
      ((L.frobenius_localizationDelta_mk p _ _).trans
        (sec10e_mk_congr ((hfrobP _).trans (Function.iterate_succ_apply' _ _ _).symm)
          ((hfrobP _).trans (Function.iterate_succ_apply' _ _ _).symm)))⟩

private theorem sec10e_twoPrimes {j : ℕ} (hj : 2 ≤ j) (hp : ¬ IsPrimePow j) : TwoPrimes j := by
  rw [TwoPrimes]
  have h1 : j.primeFactors.card ≠ 1 := fun h =>
    hp (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
  have h0 : j.primeFactors.card ≠ 0 := by
    rw [Finset.card_ne_zero, Nat.nonempty_primeFactors]
    omega
  omega

private theorem sec10e_frac_spec {e : ℕ} (x : P[e]) {j : ℕ} (hj : 1 < j) :
    algebraMap S (Localization (commonDenominators e)) (cycl j) * frac x hj =
      algebraMap P[e] _ x := by
  rw [IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e)), frac,
    Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_spec' _ x ⟨_, cycl_mem_commonDenominators e hj⟩

private theorem sec10e_Bf_mem {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (J : Ideal P) (E : Subalgebra P (L.Bf J))
    (hE : ∀ (p : Nat.Primes) (x : L.Ef J p), L.includeFraction J p x ∈ E) (b : L.Bf J) :
    b ∈ E := by
  let ψ : ∀ p : Nat.Primes, L.Ef J p →ₐ[P] E := fun p =>
    (L.includeFraction J p).codRestrict E (hE p)
  let Φ : L.Bf J ⟶ CommAlgCat.of P E := Limits.Sigma.desc fun p => CommAlgCat.ofHom (ψ p)
  have hΦ : ∀ p, Limits.Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P (L.Ef J l)) p ≫ Φ =
      CommAlgCat.ofHom (ψ p) := fun p => Limits.Sigma.ι_comp_desc _ p
  have hid : Φ ≫ CommAlgCat.ofHom E.val = 𝟙 (L.Bf J) :=
    Limits.Sigma.hom_ext _ _ fun p => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      congrArg E.val (congrArg (fun f => f.hom x) (hΦ p)))
  have hb : E.val (Φ.hom b) = b := congrArg (fun f => f.hom b) hid
  rw [← hb]
  exact (Φ.hom b).property

private theorem sec10e_d_eq_prod_cycl (n : ℕ) :
    d n = ∏ j ∈ Finset.Icc 2 n, cycl j ^ v j n := by
  have hd : d n = ∏ i ∈ Finset.Ioc 0 n, qInt i := by
    rw [d_eq_prod]
    induction n with
    | zero => simp only [Finset.range_zero, Finset.prod_empty, Finset.Ioc_self]
    | succ n ih => rw [Finset.prod_range_succ, ih, Finset.prod_Ioc_succ_top (Nat.zero_le n)]
  rw [hd]
  calc ∏ i ∈ Finset.Ioc 0 n, qInt i
      = ∏ i ∈ Finset.Ioc 0 n, ∏ j ∈ Finset.Icc 2 n, (if j ∣ i then cycl j else 1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Ioc.mp hi
        rw [qInt_eq_prod_cycl hi'.1, Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hj1, hji, hi0⟩
          have hjpos : 0 < j := Nat.pos_of_dvd_of_pos hji hi'.1
          have hle := Nat.le_of_dvd hi'.1 hji
          exact ⟨⟨by omega, by omega⟩, hji⟩
        · rintro ⟨⟨h2, _⟩, hji⟩
          exact ⟨by omega, hji, by omega⟩
    _ = ∏ j ∈ Finset.Icc 2 n, ∏ i ∈ Finset.Ioc 0 n, (if j ∣ i then cycl j else 1) :=
        Finset.prod_comm
    _ = ∏ j ∈ Finset.Icc 2 n, cycl j ^ v j n := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        exact Finset.prod_const _

end Sec10eHelpers

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-- Paper: Complete §I.3.1.2. Each prime's denominators are common denominators:
`φ_p^j([p]_q) = Φ_{p^{j+1}}(q)` for a toric presentation. -/
theorem denoms_le_common (U : ToricPresentation e R) (p : Nat.Primes) :
    U.toAmbient.denoms p ≤ commonDenominators e := by
  rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact Submonoid.subset_closure (Or.inr ⟨z, mem_nonZeroDivisors_iff_ne_zero.mp hz, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    have hmem := cycl_mem_commonDenominators e
      (Nat.one_lt_pow (Nat.succ_ne_zero j) p.property.one_lt)
    rw [← sec10e_orbit_qInt U.toAmbient p j] at hmem
    exact hmem

/-- Paper: Complete §I.3.1.2. The localization of one prime factor maps to the common
localization. -/
@[expose] def factorToCommon (U : ToricPresentation e R) (p : Nat.Primes) :
    Localization (U.toAmbient.denoms p) →+* Localization (commonDenominators e) :=
  IsLocalization.map (T := commonDenominators e) _ (RingHom.id P[e]) (fun x hx => by
    simpa only [Submonoid.mem_comap, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      RingHom.id_apply] using denoms_le_common U p hx)

section Sec10eFactor

private theorem sec10e_factorToCommon_mk (U : ToricPresentation e R) (p : Nat.Primes) (a : P[e])
    (s : U.toAmbient.denoms p) :
    factorToCommon U p (Localization.mk a s) =
      Localization.mk a ⟨s, denoms_le_common U p s.property⟩ := by
  have he := IsLocalization.map_mk' (M := U.toAmbient.denoms p) (T := commonDenominators e)
    («S» := Localization (U.toAmbient.denoms p)) (Q := Localization (commonDenominators e))
    (g := RingHom.id P[e]) (fun {_} hx => denoms_le_common U p hx) a s
  exact (congrArg (factorToCommon U p) (Localization.mk_eq_mk'_apply a s)).trans
    (he.trans (Localization.mk_eq_mk'_apply _ _).symm)

end Sec10eFactor

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33 and §10.4, p. 35. The tensor product of the
actual primewise fractional algebras maps to the common scalar localization, by the
inclusion on each prime factor. -/
theorem exists_toCommon (U : ToricPresentation e R) :
    ∃! φ : U.toAmbient.Bf U.J →ₐ[P[e]] Localization (commonDenominators e),
      ∀ (p : Nat.Primes) (x : U.toAmbient.Ef U.J p),
        φ (U.toAmbient.includeFraction U.J p x) =
          factorToCommon U p
            (x : Localization (U.toAmbient.denoms p)) := by
  have hcomm : ∀ (p : Nat.Primes) (x : P[e]),
      factorToCommon U p (algebraMap P[e] _ x) = algebraMap P[e] _ x := fun p x => by
    rw [factorToCommon, IsLocalization.map_eq, RingHom.id_apply]
  let ψ : ∀ p : Nat.Primes,
      U.toAmbient.Ef U.J p →ₐ[P[e]] Localization (commonDenominators e) := fun p =>
    { toRingHom := (factorToCommon U p).comp (U.toAmbient.Ef U.J p).val.toRingHom
      commutes' := fun x => hcomm p x }
  let Φ : U.toAmbient.Bf U.J ⟶ CommAlgCat.of P[e] (Localization (commonDenominators e)) :=
    Limits.Sigma.desc fun p => CommAlgCat.ofHom (ψ p)
  refine ⟨Φ.hom, fun p x => ?_, fun φ hφ => ?_⟩
  · exact congrArg (fun f => f.hom x)
      (Limits.Sigma.ι_comp_desc (fun p => CommAlgCat.ofHom (ψ p)) p)
  · have hΦ : (CommAlgCat.ofHom φ :
        U.toAmbient.Bf U.J ⟶ CommAlgCat.of P[e] (Localization (commonDenominators e))) = Φ :=
      Limits.Sigma.hom_ext _ _ fun p => by
        rw [Limits.Sigma.ι_comp_desc]
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro x
        exact hφ p x
    exact congrArg CommAlgCat.Hom.hom hΦ

/-- Paper: Complete §I.3.1.2. The map of `B` into the common localization. -/
def toCommon (U : ToricPresentation e R) :
    U.toAmbient.Bf U.J →ₐ[P[e]] Localization (commonDenominators e) :=
  (exists_toCommon U).exists.choose

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33 and §10.4, p. 35. On each prime factor,
`toCommon` is the inclusion of that factor's localization into the common localization. -/
theorem toCommon_includeFraction (U : ToricPresentation e R) (p : Nat.Primes)
    (x : U.toAmbient.Ef U.J p) :
    toCommon U (U.toAmbient.includeFraction U.J p x) =
      factorToCommon U p (x : Localization (U.toAmbient.denoms p)) :=
  (exists_toCommon U).exists.choose_spec p x

section Sec10eClearing

open TauCeti

/-- Elements that land in a given subalgebra after clearing a denominator. -/
private def sec10e_saturation {P A : Type*} [CommRing P] [CommRing A] [Algebra P A]
    (M : Submonoid P) (E : Subalgebra P A) : Subalgebra P A where
  carrier := {x | ∃ s ∈ M, algebraMap P A s * x ∈ E}
  algebraMap_mem' a := ⟨1, M.one_mem, E.mul_mem (E.algebraMap_mem _) (E.algebraMap_mem a)⟩
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, M.mul_mem hs ht, ?_⟩
    rw [map_mul, mul_add, mul_assoc, mul_left_comm (algebraMap P A s) _ x, mul_assoc]
    exact E.add_mem (E.mul_mem (E.algebraMap_mem _) hx) (E.mul_mem (E.algebraMap_mem _) hy)
  mul_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, M.mul_mem hs ht, ?_⟩
    rw [map_mul, mul_mul_mul_comm]
    exact E.mul_mem hx hy

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. The quotient rule clears `δₚ(x)`
with denominator `s ^ p * φₚ(s)` when `s * x = a`. -/
private theorem sec10e_delta_clear {P A : Type*} [CommRing P] [CommRing A]
    {p : ℕ} [Fact p.Prime] [DeltaRing p P] [DeltaRing p A] {f : P →+* A}
    (hf : DeltaRing.IsDeltaMap p f) {s a : P} {x : A} (h : f s * x = f a) :
    f (s ^ p * DeltaRing.frobenius p P s) * DeltaRing.delta p x =
      f (s ^ p * DeltaRing.delta p a - a ^ p * DeltaRing.delta p s) := by
  rw [map_mul, hf.map_frobenius, map_sub, map_mul, map_mul, hf.map_delta, hf.map_delta,
    map_pow, map_pow, ← h, DeltaRing.frobenius_apply, DeltaRing.delta_mul, mul_pow]
  ring

variable {P : Type*} [CommRing P] [Algebra S P]

/-- The denominators from the Frobenius orbit alone, before rationalization. -/
private def sec10e_orbit (L : Ambient P) (p : Nat.Primes) : Submonoid P :=
  Submonoid.closure (Set.range fun j : ℕ =>
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))

private theorem sec10e_orbit_stable (L : Ambient P) (p : Nat.Primes) [Fact p.val.Prime] :
    letI := L.deltaRing p
    sec10e_orbit L p ≤ (sec10e_orbit L p).comap (DeltaRing.frobenius p.val P) := by
  let := L.deltaRing p
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Submonoid.mem_comap.mpr
  apply Submonoid.subset_closure
  refine ⟨j + 1, ?_⟩
  have hfrob (x : P) : DeltaRing.frobenius p.val P x = L.lambda.adams p.val x :=
    (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
      (L.special.adamsRingHom p.property.ne_zero) _) x).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x)
  exact (Function.iterate_succ_apply' _ _ _).trans (hfrob _).symm

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. Each element of the actual fractional
algebra can be cleared by a product of orbit elements alone. -/
private theorem sec10e_clear_factor (L : Ambient P) (J : Ideal P) (p : Nat.Primes)
    (x : L.Ef J p) :
    ∃ s ∈ sec10e_orbit L p, ∃ a : P,
      algebraMap P (L.Ef J p) s * x = algebraMap P (L.Ef J p) a := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  let M := sec10e_orbit L p
  let A := Localization (L.denoms p)
  have hle : L.Ef J p ≤ sec10e_saturation M (⊥ : Subalgebra P A) := by
    apply Algebra.adjoin_le
    rintro _ ⟨y, _, j, rfl⟩
    induction j with
    | zero =>
      let d : L.denoms p := ⟨algebraMap S P (qInt p.val),
        (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
          (Submonoid.subset_closure ⟨0, rfl⟩)⟩
      refine ⟨d.val, Submonoid.subset_closure ⟨0, rfl⟩,
        Algebra.mem_bot.mpr ⟨L.lambda.adams p.val y, ?_⟩⟩
      exact ((congrArg (algebraMap P A d.val * ·)
        (Localization.mk_eq_mk'_apply (L.lambda.adams p.val y) d)).trans
          (IsLocalization.mk'_spec' A _ d)).symm
    | succ j ih =>
      obtain ⟨s, hs, hx⟩ := ih
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hx
      refine ⟨_, M.mul_mem (M.pow_mem hs p.val) (sec10e_orbit_stable L p hs),
        Algebra.mem_bot.mpr ?_⟩
      rw [Ambient.fractionIterate, Function.iterate_succ_apply']
      exact ⟨_, (sec10e_delta_clear (L.localizationCoeff_isDeltaMap p) ha.symm).symm⟩
  obtain ⟨s, hs, hx⟩ := hle x.property
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hx
  exact ⟨s, hs, a, Subtype.ext ha.symm⟩

end Sec10eClearing

section Sec10eLocal

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. Cyclotomics of coprime orders greater
than one cannot vanish together. A common root would be one, forcing both
orders to vanish in the same nonzero ring. -/
private theorem sec10e_cycl_disjoint {A : Type*} [CommRing A] [Nontrivial A]
    (f : S →+* A) {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (h : m.Coprime n)
    (h₁ : f (cycl m) = 0) (h₂ : f (cycl n) = 0) : False := by
  have hpow (j : ℕ) (hj : f (Polynomial.cyclotomic j ℤ) = 0) :
      f Polynomial.X ^ j = 1 := by
    have hd := map_dvd f (Polynomial.cyclotomic.dvd_X_pow_sub_one j ℤ)
    rwa [hj, zero_dvd_iff, map_sub, map_pow, map_one, sub_eq_zero] at hd
  have hx : f Polynomial.X = 1 :=
    (pow_eq_one_iff_of_coprime h).mp ⟨hpow m h₁, hpow n h₂⟩
  have hcast (j : ℕ) (hj : 1 < j) (hz : f (Polynomial.cyclotomic j ℤ) = 0) :
      (j : A) = 0 := by
    have hd := map_dvd f (Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl j) hj.ne')
    simpa only [hz, zero_dvd_iff, map_sum, map_pow, hx, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] using hd
  exact (ne_zero_or_ne_zero_of_nat_coprime (A := A) h).elim
    (fun he => he (hcast m hm h₁)) (fun he => he (hcast n hn h₂))

variable {P : Type*} [CommRing P] [Algebra S P]

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. A prime ideal meets at most one
of the denominator monoids. -/
private theorem sec10e_exceptional_prime (L : Ambient P) (m : Ideal P) [m.IsPrime] :
    ∃ p : Nat.Primes, ∀ l : Nat.Primes, l ≠ p → sec10e_orbit L l ≤ m.primeCompl := by
  have avoid (l : Nat.Primes) (hl : ∀ i : ℕ, algebraMap S P (cycl (l.val ^ (i + 1))) ∉ m) :
      sec10e_orbit L l ≤ m.primeCompl := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := hl i
    rw [← sec10e_orbit_qInt L l i] at hi
    exact hi
  by_cases h : ∃ (p : Nat.Primes) (j : ℕ), algebraMap S P (cycl (p.val ^ (j + 1))) ∈ m
  · obtain ⟨p, j, hp⟩ := h
    refine ⟨p, fun l hl => avoid l fun i hi => ?_⟩
    have hc := (Nat.coprime_primes p.property l.property).mpr
      (fun he => hl (Subtype.ext he.symm))
    exact sec10e_cycl_disjoint ((Ideal.Quotient.mk m).comp (algebraMap S P))
      (Nat.one_lt_pow (Nat.succ_ne_zero j) p.property.one_lt)
      (Nat.one_lt_pow (Nat.succ_ne_zero i) l.property.one_lt) (hc.pow _ _)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hp) (Ideal.Quotient.eq_zero_iff_mem.mpr hi)
  · exact ⟨⟨2, Nat.prime_two⟩, fun l _ => avoid l fun i hi => h ⟨l, i, hi⟩⟩

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. At a prime of `P`, a scalar outside
the prime carries any tensor into the image of the possibly exceptional factor. -/
private theorem sec10e_clear_tensor (L : Ambient P) (J : Ideal P) (m : Ideal P) [m.IsPrime]
    (b : L.Bf J) :
    ∃ (p : Nat.Primes) (s : P), s ∉ m ∧ algebraMap P (L.Bf J) s * b ∈
      (L.includeFraction J p).range := by
  obtain ⟨p, hp⟩ := sec10e_exceptional_prime L m
  let E := (L.includeFraction J p).range
  refine ⟨p, sec10e_Bf_mem L J (sec10e_saturation m.primeCompl E) ?_ b⟩
  intro l x
  by_cases he : l = p
  · subst l
    exact ⟨1, m.primeCompl.one_mem, E.mul_mem (E.algebraMap_mem _) ⟨x, rfl⟩⟩
  · obtain ⟨s, hs, a, ha⟩ := sec10e_clear_factor L J l x
    refine ⟨s, hp l he hs, ?_⟩
    rw [← (L.includeFraction J l).commutes s, ← map_mul, ha, AlgHom.commutes]
    exact E.algebraMap_mem a

end Sec10eLocal

section Sec10eInjection

private theorem sec10e_common_ne_zero (e : ℕ) : 0 ∉ commonDenominators e := by
  have hinj : Function.Injective (algebraMap S P[e]) := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.C_injective (Fin e) S
  have hreg : commonDenominators e ≤ nonZeroDivisors P[e] := by
    apply Submonoid.closure_le.mpr
    rintro x (⟨j, -, rfl⟩ | ⟨n, hn, rfl⟩)
    · refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
      exact Polynomial.cyclotomic_ne_zero j ℤ (hinj (h0.trans (map_zero _).symm))
    · exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hn)
  exact fun hz => nonZeroDivisors.ne_zero (hreg hz) rfl

private theorem sec10e_factor_injective (U : ToricPresentation e R) (p : Nat.Primes) :
    Function.Injective (factorToCommon U p) :=
  IsLocalization.map_injective_of_injective' (U.toAmbient.denoms p) P[e]
    (Localization (commonDenominators e)) (f := RingHom.id P[e]) (N := commonDenominators e)
    (Rₘ := Localization (U.toAmbient.denoms p))
    (fun {_} hx => denoms_le_common U p hx) (sec10e_common_ne_zero e) Function.injective_id

end Sec10eInjection

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. The tensor product of the actual primewise
fractional algebras embeds in their common scalar localization. -/
theorem toCommon_injective (U : ToricPresentation e R) : Function.Injective (toCommon U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  by_contra hne
  -- A nonzero kernel element has a proper annihilator in the coefficient ring.
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.torsionOf P[e] _ b)
    (mt (Ideal.torsionOf_eq_top_iff P[e] b).mp hne)
  obtain ⟨p, s, hs, hmem⟩ := sec10e_clear_tensor U.toAmbient U.J m b
  obtain ⟨x, hx⟩ := (U.toAmbient.includeFraction U.J p).mem_range.mp hmem
  have hx0 : x = 0 := by
    apply Subtype.ext
    apply sec10e_factor_injective U p
    rw [← toCommon_includeFraction, hx, map_mul, hb, mul_zero]
    exact (map_zero (factorToCommon U p)).symm
  apply hs
  apply hle
  rw [Ideal.mem_torsionOf_iff, Algebra.smul_def, ← hx, hx0, map_zero]

/-- Paper: ADII Equations (10.4.1)–(10.4.2), p. 35. The new generators: `f/t_j` for
`ν = ord` and `ψ^j(f)/t_j` for `ν = Ad`, for `f ∈ J` and `j` with at least two
distinct prime factors. -/
@[expose] def generators (U : ToricPresentation e R) :
    Enlargement → Set (Localization (commonDenominators e))
  | .ord => {z | ∃ f ∈ U.J, ∃ j, ∃ hj : TwoPrimes j, z = frac f hj.one_lt}
  | .ad => {z | ∃ f ∈ U.J, ∃ j, ∃ hj : TwoPrimes j,
      z = frac (U.toAmbient.lambda.adams j f) hj.one_lt}

/-- Paper: ADII Equations (10.4.1)–(10.4.2), p. 35. The `S`-subalgebras
`B^ord(P,J) = B[f/t_j]` and `B^Ad(P,J) = B[ψ^j(f)/t_j]` of the common localization. -/
@[expose] def enlarged (U : ToricPresentation e R) (ν : Enlargement) :
    Subalgebra S (Localization (commonDenominators e)) :=
  Algebra.adjoin S (Set.range (toCommon U) ∪ U.generators ν)

/-- Paper: Complete §I.3.1.2. The inclusion `B → B^ν` into the enlarged algebra. -/
@[expose] def toEnlarged (U : ToricPresentation e R) (ν : Enlargement) :
    U.toAmbient.Bf U.J →+* U.enlarged ν :=
  (toCommon U).toRingHom.codRestrict (U.enlarged ν)
    (fun x => Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩))

section Sec10ePrimePower

private theorem sec10e_adams_frac_mem (U : ToricPresentation e R) {f : P[e]} (hf : f ∈ U.J)
    (pp : Nat.Primes) (b : ℕ) (h1 : 1 < pp.val ^ (b + 1)) :
    frac (U.toAmbient.lambda.adams (pp.val ^ (b + 1)) f) h1 ∈ Set.range (toCommon U) := by
  obtain ⟨y, hy⟩ := sec10e_frac_iterate_mem U.toAmbient U.J pp hf b
  exact ⟨U.toAmbient.includeFraction U.J pp y, (toCommon_includeFraction U pp y).trans
    ((congrArg (factorToCommon U pp) hy).trans ((sec10e_factorToCommon_mk U pp _ _).trans
      (sec10e_mk_congr (sec10e_adams_iterate U.toAmbient pp.val b f)
        (sec10e_orbit_qInt U.toAmbient pp b))))⟩

end Sec10ePrimePower

/-- Paper: Complete §I.3.1.2. The prime-power fractions are present in both: for
`j = p^b` and `f ∈ J`, `ψ^j(f)/t_j = ψ^{p^{b−1}}(ψ^p(f)/t_p) ∈ B`. -/
theorem adams_frac_mem_range (U : ToricPresentation e R) {f : P[e]} (hf : f ∈ U.J) {j : ℕ}
    (hj : IsPrimePow j) :
    frac (U.toAmbient.lambda.adams j f) hj.one_lt ∈ Set.range (toCommon U) := by
  have hj' := hj
  obtain ⟨p, k, hp, hk, hpk⟩ := hj'
  subst hpk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  exact sec10e_adams_frac_mem U hf (⟨p, hp.nat_prime⟩ : Nat.Primes) b hj.one_lt

/-! ### Labelled substitutions act on the enlargements -/

/-- Paper: Complete §I.3.1.2. A map of presentations fixes the scalars and the integers,
so it preserves the common denominators. -/
theorem commonDenominators_le_comap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    commonDenominators e ≤ (commonDenominators k).comap g.toRingHom.toMonoidHom := by
  rw [commonDenominators, Submonoid.closure_le]
  rintro x (⟨j, hj, rfl⟩ | ⟨n, hn, rfl⟩)
  · have hmem := cycl_mem_commonDenominators k hj
    rw [← g.over (cycl j)] at hmem
    exact hmem
  · exact Submonoid.subset_closure (Or.inr ⟨n, hn, map_intCast g.toRingHom n⟩)

/-- Paper: Complete §I.3.1.2. The induced map of common localizations. -/
@[expose] def commonMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    Localization (commonDenominators e) →+* Localization (commonDenominators k) :=
  IsLocalization.map _ g.toRingHom (commonDenominators_le_comap g)

section Sec10eCommonMap

private theorem sec10e_commonMap_algebraMap {U : ToricPresentation e R}
    {V : ToricPresentation k R'} (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (a : P[e]) : commonMap g (algebraMap P[e] _ a) = algebraMap P[k] _ (g.toRingHom a) :=
  IsLocalization.map_eq (commonDenominators_le_comap g) a

private theorem sec10e_commonMap_frac {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) {j : ℕ} (hj : 1 < j) :
    commonMap g (frac x hj) = frac (g.toRingHom x) hj := by
  have he := IsLocalization.map_mk' (M := commonDenominators e) (T := commonDenominators k)
    («S» := Localization (commonDenominators e)) (Q := Localization (commonDenominators k))
    (g := g.toRingHom) (commonDenominators_le_comap g) x ⟨_, cycl_mem_commonDenominators e hj⟩
  exact (congrArg (commonMap g) (Localization.mk_eq_mk'_apply _ _)).trans
    (he.trans ((Localization.mk_eq_mk'_apply _ _).symm.trans
      (sec10e_mk_congr rfl (g.over (cycl j)))))

private theorem sec10e_commonMap_toCommon {U : ToricPresentation e R}
    {V : ToricPresentation k R'} (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (b : U.toAmbient.Bf U.J) : commonMap g (toCommon U b) = toCommon V (fractionalMap g b) := by
  have hfac : ∀ (p : Nat.Primes) (x : Localization (U.toAmbient.denoms p)),
      commonMap g (factorToCommon U p x) = factorToCommon V p (g.localized p x) := by
    intro p
    have hhom : (commonMap g).comp (factorToCommon U p) =
        (factorToCommon V p).comp (g.localized p) := by
      apply IsLocalization.ringHom_ext (U.toAmbient.denoms p)
      refine RingHom.ext fun a => ?_
      have h1 : factorToCommon U p (algebraMap P[e] _ a) = algebraMap P[e] _ a := by
        rw [factorToCommon, IsLocalization.map_eq, RingHom.id_apply]
      have h2 : g.localized p (algebraMap P[e] _ a) = algebraMap P[k] _ (g.toRingHom a) :=
        IsLocalization.map_eq (g.maps_denoms p) a
      have h3 : factorToCommon V p (algebraMap P[k] _ (g.toRingHom a)) =
          algebraMap P[k] _ (g.toRingHom a) := by
        rw [factorToCommon, IsLocalization.map_eq, RingHom.id_apply]
      exact ((congrArg (commonMap g) h1).trans (sec10e_commonMap_algebraMap g a)).trans
        ((congrArg (factorToCommon V p) h2).trans h3).symm
    exact fun x => RingHom.congr_fun hhom x
  have hinc : ∀ (p : Nat.Primes) (x : U.toAmbient.Ef U.J p),
      commonMap g (toCommon U (U.toAmbient.includeFraction U.J p x)) =
        toCommon V (fractionalMap g (U.toAmbient.includeFraction U.J p x)) := fun p x =>
    (congrArg (commonMap g) (toCommon_includeFraction U p x)).trans ((hfac p x).trans
      ((toCommon_includeFraction V p ⟨g.localized p x, g.maps_fraction p x⟩).symm.trans
        (congrArg (toCommon V) (fractionalMap_includeFraction g p x).symm)))
  let f₁ : U.toAmbient.Bf U.J →+* Localization (commonDenominators k) :=
    (commonMap g).comp (toCommon U).toRingHom
  let f₂ : U.toAmbient.Bf U.J →+* Localization (commonDenominators k) :=
    (toCommon V).toRingHom.comp (fractionalMap g)
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let E : Subalgebra P[e] (U.toAmbient.Bf U.J) :=
    { (RingHom.eqLocus f₁ f₂).toSubsemiring with
      algebraMap_mem' := fun a => by
        have ha : algebraMap P[e] (U.toAmbient.Bf U.J) a =
            U.toAmbient.includeFraction U.J p2 (algebraMap P[e] (U.toAmbient.Ef U.J p2) a) :=
          ((U.toAmbient.includeFraction U.J p2).commutes a).symm
        exact (congrArg (· ∈ RingHom.eqLocus f₁ f₂) ha).mpr
          (hinc p2 (algebraMap P[e] (U.toAmbient.Ef U.J p2) a)) }
  exact sec10e_Bf_mem U.toAmbient U.J E (fun p x => hinc p x) b

end Sec10eCommonMap

/-- Paper: Complete §I.3.1.2. All labelled substitutions preserve `J` and commute with
`ψ^j`, so they act on both algebras. -/
theorem commonMap_mem_enlarged {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (ν : Enlargement) (z : U.enlarged ν) : commonMap g z ∈ V.enlarged ν := by
  let ψ : Localization (commonDenominators e) →ₐ[S] Localization (commonDenominators k) :=
    { commonMap g with
      commutes' := fun s =>
        ((congrArg (commonMap g) (IsScalarTower.algebraMap_apply S P[e] _ s)).trans
          (sec10e_commonMap_algebraMap g _)).trans
          ((congrArg (algebraMap P[k] _) (g.over s)).trans
            (IsScalarTower.algebraMap_apply S P[k] _ s).symm) }
  have hle : U.enlarged ν ≤ (V.enlarged ν).comap ψ := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨b, rfl⟩ | hx)
    · exact Algebra.subset_adjoin
        (Or.inl ⟨fractionalMap g b, (sec10e_commonMap_toCommon g b).symm⟩)
    · cases ν with
      | ord =>
        obtain ⟨f, hf, j, hj, rfl⟩ := hx
        exact Algebra.subset_adjoin
          (Or.inr ⟨g.toRingHom f, hg f hf, j, hj, sec10e_commonMap_frac g f hj.one_lt⟩)
      | ad =>
        obtain ⟨f, hf, j, hj, rfl⟩ := hx
        exact Algebra.subset_adjoin (Or.inr ⟨g.toRingHom f, hg f hf, j, hj,
          (sec10e_commonMap_frac g _ hj.one_lt).trans
            (congrArg (fun y => frac y hj.one_lt) (g.toPreLambdaHom.map_adams j f))⟩)
  exact hle z.property

/-- Paper: Complete §I.3.1.2. The action of a labelled substitution on `B^ν`. -/
@[expose] def enlargedMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (ν : Enlargement) : U.enlarged ν →+* V.enlarged ν :=
  ((commonMap g).comp (U.enlarged ν).val.toRingHom).codRestrict (V.enlarged ν)
    (commonMap_mem_enlarged g hg ν)

/-! ### The filtrations (10.4.3) -/

/-- Paper: Complete §I.3.1.2. Every denominator has nonzero constant term, so the
rational Taylor expansion along `(h,J)` exists: the common denominators become units
in `(P/(h,J)^n) ⊗ ℚ`. -/
theorem isUnit_toT (U : ToricPresentation e R) (n : ℕ) (y : commonDenominators e) :
    IsUnit (U.toPresentation.toT n y) := by
  have hle : commonDenominators e ≤
      (IsUnit.submonoid (U.toPresentation.T n)).comap (U.toPresentation.toT n).toMonoidHom := by
    rw [commonDenominators, Submonoid.closure_le]
    rintro x (⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact sec10e_isUnit_toT_scalar U.toPresentation n _ (sec10e_cycl_eval_one_ne_zero hj)
    · have hcast : ((m : ℤ) : P[e]) = algebraMap S P[e] (m : S) := (map_intCast _ m).symm
      have hunit := sec10e_isUnit_toT_scalar U.toPresentation n (m : S)
        (by rw [Polynomial.eval_intCast]; exact_mod_cast hm)
      rw [← hcast] at hunit
      exact hunit
  exact hle y.property

/-- Paper: Complete §I.3.1.2. The rational Taylor expansion of the common localization
in `(P/(h,J)^n) ⊗ ℚ`, as in (3.1.1). -/
@[expose] def taylorExpansion (U : ToricPresentation e R) (n : ℕ) :
    Localization (commonDenominators e) →+* U.toPresentation.T n :=
  IsLocalization.lift (M := commonDenominators e) (isUnit_toT U n)

section Sec10eTaylor

private theorem sec10e_taylor_scalar (U : ToricPresentation e R) (ν : Enlargement) (n : ℕ)
    (s : S) :
    ((U.taylorExpansion n).comp (U.enlarged ν).val.toRingHom) (algebraMap S (U.enlarged ν) s) =
      U.toPresentation.toT n (algebraMap S P[e] s) := by
  have h1 : (U.enlarged ν).val.toRingHom (algebraMap S (U.enlarged ν) s) =
      algebraMap P[e] (Localization (commonDenominators e)) (algebraMap S P[e] s) :=
    ((U.enlarged ν).val.commutes s).trans (IsScalarTower.algebraMap_apply S P[e] _ s)
  rw [RingHom.comp_apply, h1, taylorExpansion, IsLocalization.lift_eq]

private theorem sec10e_taylor_succ (U : ToricPresentation e R) (n : ℕ) :
    ∃ φ : U.toPresentation.T (n + 1) →+* U.toPresentation.T n,
      U.taylorExpansion n = φ.comp (U.taylorExpansion (n + 1)) := by
  let quot : P[e] ⧸ U.toPresentation.a ^ (n + 1) →+* P[e] ⧸ U.toPresentation.a ^ n :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
  have key : ∀ x : P[e],
      U.taylorExpansion n (algebraMap P[e] (Localization (commonDenominators e)) x) =
        (rationalMap quot).toRingHom
          (U.taylorExpansion (n + 1) (algebraMap P[e] (Localization (commonDenominators e)) x)) := by
    intro x
    rw [taylorExpansion, taylorExpansion, IsLocalization.lift_eq, IsLocalization.lift_eq]
    rfl
  refine ⟨(rationalMap quot).toRingHom, ?_⟩
  apply IsLocalization.ringHom_ext (commonDenominators e)
  exact RingHom.ext key

end Sec10eTaylor

/-- Paper: Complete §I.3.1.2. `F^n B^ν` is the kernel of the rational Taylor expansion
of order `n`. At `n = 0` the target is zero, so `F^0 B^ν = B^ν`. -/
@[expose] def Fν (U : ToricPresentation e R) (ν : Enlargement) (n : ℕ) : Ideal (U.enlarged ν) :=
  RingHom.ker ((U.taylorExpansion n).comp (U.enlarged ν).val.toRingHom)

/-- Paper: Complete §I.3.1.2. The ideal `J_{j,ν}`: generated by `ψ^j(J)` at prime powers
and, for `ν = Ad`, at all orders; generated by `J` at the remaining orders for
`ν = ord`. -/
@[expose] def Jν (U : ToricPresentation e R) (ν : Enlargement) (j : ℕ) : Ideal (U.enlarged ν) :=
  Ideal.span {z | ∃ f ∈ U.J,
    ((IsPrimePow j ∨ ν = .ad) ∧
        (z : Localization (commonDenominators e)) =
          algebraMap P[e] _ (U.toAmbient.lambda.adams j f)) ∨
      (¬ (IsPrimePow j ∨ ν = .ad) ∧ (z : Localization (commonDenominators e)) = algebraMap P[e] _ f)}

/-- Paper: Complete Equation (I.3.1.2.2), p. 74. `F^b B^ν ∏_{j ≥ 2} (t_j B^ν + h J_{j,ν})^{e_j}`.
Entries of the family at `j < 2` are ignored. -/
@[expose] def Uν (U : ToricPresentation e R) (ν : Enlargement) (b : ℕ) (ex : ℕ →₀ ℕ) :
    Ideal (U.enlarged ν) :=
  U.Fν ν b * ∏ j ∈ ex.support.filter (2 ≤ ·),
    (Ideal.span {algebraMap S (U.enlarged ν) (cycl j)} ⊔
      Ideal.span {algebraMap S (U.enlarged ν) h} * U.Jν ν j) ^ ex j

/-- Paper: Complete §I.3.1.2. `G^ν_n = d_n F^n B^ν`, written as the product of ideals
`(d_n) · F^n B^ν`. -/
@[expose] def Gν (U : ToricPresentation e R) (ν : Enlargement) (n : ℕ) : Ideal (U.enlarged ν) :=
  Ideal.span {algebraMap S (U.enlarged ν) (d n)} * U.Fν ν n

section Sec10eSpan

private theorem sec10e_mem_span_cycl (U : ToricPresentation e R) (ν : Enlargement) {j : ℕ}
    (hj : 1 < j) (x : P[e]) (hx : frac x hj ∈ U.enlarged ν) (z : U.enlarged ν)
    (hz : (z : Localization (commonDenominators e)) = algebraMap P[e] _ x) :
    z ∈ Ideal.span {algebraMap S (U.enlarged ν) (cycl j)} := by
  refine Ideal.mem_span_singleton.mpr (Dvd.intro ⟨frac x hj, hx⟩ (Subtype.ext ?_))
  rw [hz, ← sec10e_frac_spec x hj]
  rfl

end Sec10eSpan

/-- Paper: Complete §I.3.1.2. In the enlarged algebra `J_{j,ν} ⊂ t_j B^ν` by construction. -/
theorem Jν_le (U : ToricPresentation e R) (ν : Enlargement) {j : ℕ} (hj : 2 ≤ j) :
    U.Jν ν j ≤ Ideal.span {algebraMap S (U.enlarged ν) (cycl j)} := by
  have hj1 : 1 < j := by omega
  refine Ideal.span_le.mpr ?_
  rintro z ⟨f, hf, ⟨hc, hz⟩ | ⟨hc, hz⟩⟩
  · refine sec10e_mem_span_cycl U ν hj1 _ ?_ z hz
    by_cases hp : IsPrimePow j
    · exact Algebra.subset_adjoin (Or.inl (adams_frac_mem_range U hf hp))
    · have hν : ν = .ad := hc.resolve_left hp
      subst hν
      exact Algebra.subset_adjoin (Or.inr ⟨f, hf, j, sec10e_twoPrimes hj hp, rfl⟩)
  · refine sec10e_mem_span_cycl U ν hj1 _ ?_ z hz
    have hp : ¬ IsPrimePow j := fun hpp => hc (Or.inl hpp)
    cases ν with
    | ad => exact absurd (Or.inr rfl) hc
    | ord => exact Algebra.subset_adjoin (Or.inr ⟨f, hf, j, sec10e_twoPrimes hj hp, rfl⟩)

/-- Paper: Complete §I.3.1.2. The cofinal diagonal in (10.4.3) is exactly
`G^ν_n = d_n F^n B^ν`. -/
theorem Uν_diagonal (U : ToricPresentation e R) (ν : Enlargement) (n : ℕ) :
    U.Uν ν n (vFamily n) = U.Gν ν n := by
  have hfactor : ∀ j, 2 ≤ j →
      Ideal.span {algebraMap S (U.enlarged ν) (cycl j)} ⊔
        Ideal.span {algebraMap S (U.enlarged ν) h} * U.Jν ν j =
      Ideal.span {algebraMap S (U.enlarged ν) (cycl j)} := fun j hj =>
    sup_eq_left.mpr (Ideal.mul_le_right.trans (U.Jν_le ν hj))
  have hv : ∀ j, 2 ≤ j → vFamily n j = v j n := fun j hj => by
    simp only [vFamily, Finsupp.onFinset_apply, hj, ↓reduceIte]
  have hscal : ∏ j ∈ (vFamily n).support.filter (2 ≤ ·), cycl j ^ (vFamily n) j = d n := by
    rw [sec10e_d_eq_prod_cycl, Finset.prod_congr rfl
      (fun j hj => by rw [hv j (Finset.mem_filter.mp hj).2] :
        ∀ j ∈ (vFamily n).support.filter (2 ≤ ·), cycl j ^ (vFamily n) j = cycl j ^ v j n)]
    refine Finset.prod_subset (fun j hj => ?_) (fun j hj hnj => ?_)
    · exact Finsupp.support_onFinset_subset (Finset.mem_filter.mp hj).1
    · have h2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have h0 : vFamily n j = 0 := by
        by_contra hne
        exact hnj (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, h2⟩)
      rw [← hv j h2, h0, pow_zero]
  have hd : algebraMap S (U.enlarged ν) (d n) =
      ∏ j ∈ (vFamily n).support.filter (2 ≤ ·),
        algebraMap S (U.enlarged ν) (cycl j) ^ (vFamily n) j := by
    rw [← hscal, map_prod]
    simp only [map_pow]
  have hprod : (∏ j ∈ (vFamily n).support.filter (2 ≤ ·),
      (Ideal.span {algebraMap S (U.enlarged ν) (cycl j)} ⊔
        Ideal.span {algebraMap S (U.enlarged ν) h} * U.Jν ν j) ^ (vFamily n) j) =
      Ideal.span {algebraMap S (U.enlarged ν) (d n)} := by
    rw [Finset.prod_congr rfl
      (fun j hj => by rw [hfactor j (Finset.mem_filter.mp hj).2, Ideal.span_singleton_pow] :
        ∀ j ∈ (vFamily n).support.filter (2 ≤ ·),
          (Ideal.span {algebraMap S (U.enlarged ν) (cycl j)} ⊔
            Ideal.span {algebraMap S (U.enlarged ν) h} * U.Jν ν j) ^ (vFamily n) j =
          Ideal.span {algebraMap S (U.enlarged ν) (cycl j) ^ (vFamily n) j}),
      Ideal.prod_span_singleton, hd]
  calc U.Uν ν n (vFamily n) = U.Fν ν n * Ideal.span {algebraMap S (U.enlarged ν) (d n)} :=
        congrArg (U.Fν ν n * ·) hprod
    _ = U.Gν ν n := mul_comm _ _

/-- Paper: Complete §I.3.1.2. The ideals `G^ν_n` decrease. -/
theorem Gν_antitone (U : ToricPresentation e R) (ν : Enlargement) : Antitone (U.Gν ν) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hd : d n ∣ d (n + 1) :=
    Dvd.intro (qInt (n + 1)) (by rw [d_eq_prod, d_eq_prod, Finset.prod_range_succ])
  have h1 : Ideal.span {algebraMap S (U.enlarged ν) (d (n + 1))} ≤
      Ideal.span {algebraMap S (U.enlarged ν) (d n)} :=
    Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hd)
  have h2 : U.Fν ν (n + 1) ≤ U.Fν ν n := by
    intro x hx
    obtain ⟨φ, hφ⟩ := sec10e_taylor_succ U n
    have hx' : U.taylorExpansion (n + 1) ((U.enlarged ν).val.toRingHom x) = 0 :=
      RingHom.mem_ker.mp hx
    refine RingHom.mem_ker.mpr ?_
    rw [hφ, RingHom.comp_apply, RingHom.comp_apply, hx', map_zero]
  exact Ideal.mul_mono h1 h2

/-- Paper: Complete §I.3.1.2. The factorial system of `B^ν`. -/
@[expose] def GνSystem (U : ToricPresentation e R) (ν : Enlargement) :
    Masullo.System (U.enlarged ν) :=
  ⟨U.Gν ν, U.Gν_antitone ν⟩

/-- Paper: Complete §I.3.1.2, as in §10.1. `a_r B^ν ⊂ G^ν_r`. -/
theorem a_mem_Gν (U : ToricPresentation e R) (ν : Enlargement) (r : ℕ) :
    algebraMap S (U.enlarged ν) (a r) ∈ U.Gν ν r := by
  have hF : algebraMap S (U.enlarged ν) ((-h) ^ r) ∈ U.Fν ν r := by
    refine RingHom.mem_ker.mpr ?_
    rw [sec10e_taylor_scalar, map_pow, map_pow]
    refine sec10e_toT_pow_eq_zero U.toPresentation r ?_
    rw [map_neg]
    exact neg_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  rw [a_eq, mul_comm, map_mul]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hF

end Masullo.ADII.ToricPresentation
