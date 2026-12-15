module

public import Masullo.Supplement.HabiroTests.SaturatedTranslation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.Supplement.HabiroTests.RationalSplitting_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.7, pp. 42–43 (TeX lines 3414–3530). Rational splitting and the integral
comparison problem: the intersection of `V(t₂)` and `V(t₆)`, the coprimality of `h` and
`t₆`, the rational Chinese remainder decomposition (10.7.1), the two integral targets on the
line in characteristic `p`, the localization `S'` and Example 10.7.1.

Commentary without a precise claim (the comparison with [SchHab] and [WHab], the table of
the four calculations, the torus pair over `Ŝ × lim_s S/(t₆ˢ)`) is not formalized. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Two cyclotomic divisors meeting in characteristic three -/

section Sec10nQuot

private theorem sec10n_three_mem : (Polynomial.C 3 : S) ∈ Ideal.span {cycl 2, cycl 6} := by
  rw [Ideal.mem_span_pair]
  refine ⟨-(Polynomial.X - 2), 1, ?_⟩
  rw [cycl, cycl, Polynomial.cyclotomic_two, Polynomial.cyclotomic_six]
  have h3 : (Polynomial.C 3 : S) = 3 := rfl
  rw [h3]
  ring

end Sec10nQuot

section Sec10nAdic

variable {R : Type*} [CommRing R]

private theorem sec10n_pow_le_left (x y : R) (n : ℕ) :
    Ideal.span {x * y} ^ n ≤ Ideal.span {x} ^ n :=
  Ideal.pow_right_mono (Ideal.span_singleton_le_span_singleton.mpr (Dvd.intro _ rfl)) n

private theorem sec10n_pow_le_right (x y : R) (n : ℕ) :
    Ideal.span {x * y} ^ n ≤ Ideal.span {y} ^ n :=
  Ideal.pow_right_mono (Ideal.span_singleton_le_span_singleton.mpr (Dvd.intro_left _ rfl)) n

/-- Level-wise Chinese remainder map `R/(xy)ⁿ → R/(xⁿ) × R/(yⁿ)`. -/
private def sec10n_crt (x y : R) (n : ℕ) :
    R ⧸ Ideal.span {x * y} ^ n →+* (R ⧸ Ideal.span {x} ^ n) × (R ⧸ Ideal.span {y} ^ n) :=
  (Ideal.Quotient.factor (sec10n_pow_le_left x y n)).prod
    (Ideal.Quotient.factor (sec10n_pow_le_right x y n))

private theorem sec10n_crt_mk (x y : R) (n : ℕ) (r : R) :
    sec10n_crt x y n (Ideal.Quotient.mk _ r) = (Ideal.Quotient.mk _ r, Ideal.Quotient.mk _ r) :=
  rfl

private theorem sec10n_crt_bijective {x y : R} (hxy : IsCoprime x y) (n : ℕ) :
    Function.Bijective (sec10n_crt x y n) := by
  have hc : IsCoprime (x ^ n) (y ^ n) := hxy.pow
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [sec10n_crt_mk, Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      mul_pow]
    exact hc.mul_dvd hz.1 hz.2
  · rintro ⟨z₁, z₂⟩
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨Ideal.Quotient.mk _ (r₁ * (v * y ^ n) + r₂ * (u * x ^ n)), ?_⟩
    rw [sec10n_crt_mk, Prod.mk.injEq]
    constructor
    · rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact ⟨(r₂ - r₁) * u, by linear_combination r₁ * huv⟩
    · rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact ⟨(r₁ - r₂) * v, by linear_combination r₂ * huv⟩

private theorem sec10n_factorPow_evalₐ (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (a : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n a) = AdicCompletion.evalₐ I m a := by
  induction a using AdicCompletion.induction_on with
  | h f =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I hle f

private theorem sec10n_change_compat (I J : Ideal R) (hIJ : ∀ n, I ^ n ≤ J ^ n) {m n : ℕ}
    (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp
        ((Ideal.Quotient.factor (hIJ n)).comp (AdicCompletion.evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n)) =
      (Ideal.Quotient.factor (hIJ m)).comp (AdicCompletion.evalₐ I m : AdicCompletion I R →+* R ⧸ I ^ m) := by
  ext a
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n a)
  have hm := sec10n_factorPow_evalₐ I hle a
  rw [← hr, Ideal.Quotient.factor_mk] at hm
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  rw [← hr, ← hm, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk]

/-- Change of ideal `lim R/Iⁿ → lim R/Jⁿ` for `Iⁿ ≤ Jⁿ`. -/
private def sec10n_change (I J : Ideal R) (hIJ : ∀ n, I ^ n ≤ J ^ n) :
    AdicCompletion I R →+* AdicCompletion J R :=
  AdicCompletion.liftRingHom J
    (fun n => (Ideal.Quotient.factor (hIJ n)).comp (AdicCompletion.evalₐ I n : _ →+* _))
    (sec10n_change_compat I J hIJ)

private theorem sec10n_evalₐ_change (I J : Ideal R) (hIJ : ∀ n, I ^ n ≤ J ^ n) (n : ℕ)
    (a : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (sec10n_change I J hIJ a) =
      Ideal.Quotient.factor (hIJ n) (AdicCompletion.evalₐ I n a) :=
  AdicCompletion.evalₐ_liftRingHom J _ (sec10n_change_compat I J hIJ) n a

private theorem sec10n_change_of (I J : Ideal R) (hIJ : ∀ n, I ^ n ≤ J ^ n) (f : R) :
    sec10n_change I J hIJ (AdicCompletion.of I R f) = AdicCompletion.of J R f := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [sec10n_evalₐ_change, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of,
    Ideal.Quotient.factor_mk]

/-- The inverse direction, level by level. -/
private def sec10n_glueLevel {x y : R} (hxy : IsCoprime x y) (n : ℕ) :
    AdicCompletion (Ideal.span {x}) R × AdicCompletion (Ideal.span {y}) R →+*
      R ⧸ Ideal.span {x * y} ^ n :=
  ((RingEquiv.ofBijective (sec10n_crt x y n) (sec10n_crt_bijective hxy n)).symm :
      (R ⧸ Ideal.span {x} ^ n) × (R ⧸ Ideal.span {y} ^ n) →+* _).comp
    (((AdicCompletion.evalₐ (Ideal.span {x}) n : _ →+* _).comp (RingHom.fst _ _)).prod
      ((AdicCompletion.evalₐ (Ideal.span {y}) n : _ →+* _).comp (RingHom.snd _ _)))

private theorem sec10n_crt_glueLevel {x y : R} (hxy : IsCoprime x y) (n : ℕ)
    (p : AdicCompletion (Ideal.span {x}) R × AdicCompletion (Ideal.span {y}) R) :
    sec10n_crt x y n (sec10n_glueLevel hxy n p) =
      (AdicCompletion.evalₐ (Ideal.span {x}) n p.1, AdicCompletion.evalₐ (Ideal.span {y}) n p.2) :=
  (RingEquiv.ofBijective (sec10n_crt x y n) (sec10n_crt_bijective hxy n)).apply_symm_apply _

private theorem sec10n_glue_compat {x y : R} (hxy : IsCoprime x y) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {x * y}) hle).comp (sec10n_glueLevel hxy n) =
      sec10n_glueLevel hxy m := by
  ext p
  apply (sec10n_crt_bijective hxy m).1
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (sec10n_glueLevel hxy n p)
  have hn := sec10n_crt_glueLevel hxy n p
  rw [← hr, sec10n_crt_mk, Prod.mk.injEq] at hn
  rw [RingHom.comp_apply, ← hr, Ideal.Quotient.factor_mk, sec10n_crt_mk,
    sec10n_crt_glueLevel, ← sec10n_factorPow_evalₐ _ hle p.1,
    ← sec10n_factorPow_evalₐ _ hle p.2, ← hn.1, ← hn.2, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk]

private def sec10n_glue {x y : R} (hxy : IsCoprime x y) :
    AdicCompletion (Ideal.span {x}) R × AdicCompletion (Ideal.span {y}) R →+*
      AdicCompletion (Ideal.span {x * y}) R :=
  AdicCompletion.liftRingHom _ (sec10n_glueLevel hxy) (sec10n_glue_compat hxy)

private theorem sec10n_evalₐ_glue {x y : R} (hxy : IsCoprime x y) (n : ℕ)
    (p : AdicCompletion (Ideal.span {x}) R × AdicCompletion (Ideal.span {y}) R) :
    AdicCompletion.evalₐ _ n (sec10n_glue hxy p) = sec10n_glueLevel hxy n p :=
  AdicCompletion.evalₐ_liftRingHom _ _ (sec10n_glue_compat hxy) n p

private theorem sec10n_adic_split {x y : R} (hxy : IsCoprime x y) :
    ∃ φ : AdicCompletion (Ideal.span {x * y}) R ≃+*
        AdicCompletion (Ideal.span {x}) R × AdicCompletion (Ideal.span {y}) R,
      ∀ f : R, φ (AdicCompletion.of _ _ f) = (AdicCompletion.of _ _ f, AdicCompletion.of _ _ f) := by
  let fx := sec10n_change (Ideal.span {x * y}) (Ideal.span {x}) (sec10n_pow_le_left x y)
  let fy := sec10n_change (Ideal.span {x * y}) (Ideal.span {y}) (sec10n_pow_le_right x y)
  have hcrt (n : ℕ) (a : AdicCompletion (Ideal.span {x * y}) R) :
      sec10n_crt x y n (AdicCompletion.evalₐ _ n a) =
        (AdicCompletion.evalₐ _ n (fx a), AdicCompletion.evalₐ _ n (fy a)) := by
    rw [sec10n_evalₐ_change, sec10n_evalₐ_change]
    rfl
  have hinj : Function.Injective (fx.prod fy) := by
    intro a b hab
    have h1 : fx a = fx b := congrArg Prod.fst hab
    have h2 : fy a = fy b := congrArg Prod.snd hab
    refine AdicCompletion.ext_evalₐ fun n => (sec10n_crt_bijective hxy n).1 ?_
    rw [hcrt, hcrt, h1, h2]
  have hsurj : Function.Surjective (fx.prod fy) := by
    intro p
    refine ⟨sec10n_glue hxy p, ?_⟩
    have hn (n : ℕ) := (hcrt n (sec10n_glue hxy p)).symm.trans
      ((congrArg (sec10n_crt x y n) (sec10n_evalₐ_glue hxy n p)).trans
        (sec10n_crt_glueLevel hxy n p))
    exact Prod.ext (AdicCompletion.ext_evalₐ fun n => congrArg Prod.fst (hn n))
      (AdicCompletion.ext_evalₐ fun n => congrArg Prod.snd (hn n))
  exact ⟨RingEquiv.ofBijective (fx.prod fy) ⟨hinj, hsurj⟩, fun f =>
    Prod.ext (sec10n_change_of _ _ _ f) (sec10n_change_of _ _ _ f)⟩

end Sec10nAdic

/-- Paper: ADII §10.7, p. 42. `S/(t₂, t₆) = ℤ/3`, giving the Cartesian square
`Spec 𝔽₃ = V(t₂) ×_{Spec ℤ[q]} V(t₆)`. -/
theorem quotient_cycl_two_six : Nonempty (S ⧸ Ideal.span {cycl 2, cycl 6} ≃+* ZMod 3) := by
  let f : S →+* ZMod 3 := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 3)) (-1)
  have hfX : f Polynomial.X = -1 := Polynomial.eval₂_X _ _
  have hfC (n : ℤ) : f (Polynomial.C n) = (n : ZMod 3) := Polynomial.eval₂_C _ _
  have hsurj : Function.Surjective f := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨Polynomial.C n, hfC n⟩
  have h2 : f (cycl 2) = 0 := by
    rw [cycl, Polynomial.cyclotomic_two, map_add, map_one, hfX, neg_add_cancel]
  have h6 : f (cycl 6) = 0 := by
    rw [cycl, Polynomial.cyclotomic_six, map_add, map_sub, map_pow, map_one, hfX]
    decide
  have hker : RingHom.ker f = Ideal.span {cycl 2, cycl 6} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C (-1 : ℤ))
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
      have hX : (Polynomial.X - Polynomial.C (-1) : S) = cycl 2 := by
        rw [cycl, Polynomial.cyclotomic_two, Polynomial.C_neg, Polynomial.C_1, sub_neg_eq_add]
      rw [hX] at hdiv
      have he : ((p.eval (-1) : ℤ) : ZMod 3) = 0 := by
        have := congrArg f hdiv
        rw [map_add, map_mul, h2, zero_mul, add_zero, hfC, hp] at this
        exact this
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp he
      have hk' : p.eval (-1) = 3 * k := by exact_mod_cast hk
      rw [← hdiv, hk', Polynomial.C_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ sec10n_three_mem)
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact RingHom.mem_ker.mpr h2
      · exact RingHom.mem_ker.mpr h6
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

/-- Paper: ADII §10.7, p. 42. `t₆ = 1 + h + h²`. -/
theorem cycl_six_eq_h : cycl 6 = 1 + h + h ^ 2 := by
  rw [cycl, Polynomial.cyclotomic_six, h]
  ring

/-- Paper: ADII §10.7, p. 42. `t₆` is relatively prime to `h` over `ℤ`: `(h, t₆) = (1)`. -/
theorem isCoprime_h_cycl_six : IsCoprime h (cycl 6) :=
  ⟨-(1 + h), 1, by rw [cycl_six_eq_h]; ring⟩

/-- Paper: ADII §10.7, p. 42. Consequently `lim_s S/((h t₆)ˢ) = Ŝ × lim_s S/(t₆ˢ)`, compatibly
with the maps from `S`. -/
theorem adicCompletion_h_mul_cycl_six :
    ∃ φ : AdicCompletion (Ideal.span {h * cycl 6}) S ≃+*
        AdicCompletion (Ideal.span {h}) S × AdicCompletion (Ideal.span {cycl 6}) S,
      ∀ f : S, φ (AdicCompletion.of _ _ f) = (AdicCompletion.of _ _ f, AdicCompletion.of _ _ f) :=
  sec10n_adic_split isCoprime_h_cycl_six

/-! ### The rational Chinese remainder decomposition (10.7.1) -/

section Sec10nCyclMult

private theorem sec10n_a_eq_prod (n : ℕ) :
    a n = (-1) ^ n * ∏ j ∈ Finset.Icc 1 n, cycl j ^ (n / j) := by
  rw [a_eq, d_eq_prod_cycl, neg_pow, mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← Finset.insert_Icc_add_one_left_eq_Icc (show 1 ≤ n from hn), Finset.prod_insert (by simp), Nat.div_one, cycl_one]
    simp only [v_eq, Nat.reduceAdd]

private theorem sec10n_cycl_not_dvd {m j : ℕ} (hm : 0 < m) (hj : j ≠ m) : ¬ cycl m ∣ cycl j := by
  have hirr : Irreducible (cycl m) := Polynomial.cyclotomic.irreducible hm
  intro hdvd
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [cycl, cycl, Polynomial.cyclotomic_zero] at hdvd
    exact hirr.not_isUnit (isUnit_of_dvd_one hdvd)
  · have hirrj : Irreducible (cycl j) := Polynomial.cyclotomic.irreducible hjpos
    have hass : Associated (cycl m) (cycl j) := hirr.associated_of_dvd hirrj hdvd
    have := Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic m ℤ)
      (Polynomial.cyclotomic.monic j ℤ) hass
    exact hj (Polynomial.cyclotomic_injective this).symm

end Sec10nCyclMult

/-- Paper: ADII Equation (10.7.1), p. 42. The decreasing ideals `(a_n)` of `ℚ[q]`. -/
@[expose] def ratHabiroSystem : Masullo.System (Polynomial ℚ) where
  level n := Ideal.span {(a n).map (Int.castRingHom ℚ)}
  anti := antitone_nat_of_succ_le fun r =>
    Ideal.span_singleton_le_span_singleton.mpr
      ⟨(1 - Polynomial.X ^ (r + 1) : S).map (Int.castRingHom ℚ), by rw [a_succ, Polynomial.map_mul]⟩

/-- Paper: ADII Equation (10.7.1), p. 42. `v_{t_m}(a_n) = ⌊n/m⌋`, also for `m = 1` with
`t₁ = h`: `t_m^{⌊n/m⌋}` divides `a_n` and `t_m^{⌊n/m⌋+1}` does not. -/
theorem cycl_pow_dvd_a {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    cycl m ^ (n / m) ∣ a n ∧ ¬ cycl m ^ (n / m + 1) ∣ a n := by
  have hirr : Irreducible (cycl m) := Polynomial.cyclotomic.irreducible hm
  have hp : Prime (cycl m) := hirr.prime
  have hrest : ¬ cycl m ∣ (-1) ^ n * ∏ j ∈ (Finset.Icc 1 n).erase m, cycl j ^ (n / j) := by
    intro hd
    rcases hp.dvd_or_dvd hd with h1 | h2
    · exact hp.not_isUnit (isUnit_of_dvd_unit h1 ((isUnit_one.neg).pow n))
    · obtain ⟨j, hj, hjd⟩ := hp.exists_mem_finset_dvd h2
      exact sec10n_cycl_not_dvd hm (Finset.ne_of_mem_erase hj) (hp.dvd_of_dvd_pow hjd)
  have hfac : a n = cycl m ^ (n / m) *
      ((-1) ^ n * ∏ j ∈ (Finset.Icc 1 n).erase m, cycl j ^ (n / j)) := by
    rw [sec10n_a_eq_prod]
    by_cases hmn : m ∈ Finset.Icc 1 n
    · rw [← Finset.mul_prod_erase _ _ hmn]
      ring
    · have h0 : n / m = 0 := Nat.div_eq_of_lt (by
        rw [Finset.mem_Icc] at hmn
        omega)
      rw [Finset.erase_eq_of_notMem hmn, h0, pow_zero, one_mul]
  refine ⟨Dvd.intro _ hfac.symm, fun hd => hrest ?_⟩
  rw [hfac, pow_succ] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd

section Sec10nRatCRT

private theorem sec10n_ratA_eq (n : ℕ) :
    (a n).map (Int.castRingHom ℚ) =
      (-1) ^ n * ∏ j ∈ Finset.Icc 1 n, Polynomial.cyclotomic j ℚ ^ (n / j) := by
  rw [sec10n_a_eq_prod, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_one, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.map_pow, cycl, Polynomial.map_cyclotomic_int]

private theorem sec10n_ratA_dvd {n : ℕ} {g : Polynomial ℚ}
    (hg : ∀ m : ℕ+, Polynomial.cyclotomic m ℚ ^ (n / m) ∣ g) :
    (a n).map (Int.castRingHom ℚ) ∣ g := by
  rw [sec10n_ratA_eq, ((isUnit_one.neg).pow n).mul_left_dvd]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact (Polynomial.cyclotomic.isCoprime_rat hij).pow
  · intro j hj
    exact hg ⟨j, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hj).1⟩

private theorem sec10n_cyc_pow_dvd_ratA (m : ℕ+) (n : ℕ) :
    Polynomial.cyclotomic m ℚ ^ (n / m) ∣ (a n).map (Int.castRingHom ℚ) := by
  have h := Polynomial.map_dvd (Int.castRingHom ℚ)
    (cycl_pow_dvd_a (Nat.succ_le_of_lt m.pos) n).1
  rwa [Polynomial.map_pow, cycl, Polynomial.map_cyclotomic_int] at h

private theorem sec10n_level_le (m : ℕ+) (s : ℕ) :
    ratHabiroSystem.level (m * s) ≤ Ideal.span {Polynomial.cyclotomic m ℚ} ^ s := by
  rw [Ideal.span_singleton_pow]
  have h := sec10n_cyc_pow_dvd_ratA m (m * s)
  rw [Nat.mul_div_cancel_left s m.pos] at h
  exact Ideal.span_singleton_le_span_singleton.mpr h

/-- The level-`s` component `lim_n ℚ[q]/(a_n) → ℚ[q]/(t_mˢ)`, through `ℚ[q]/(a_{ms})`. -/
private def sec10n_piLevel (m : ℕ+) (s : ℕ) :
    ratHabiroSystem.limit →+* Polynomial ℚ ⧸ Ideal.span {Polynomial.cyclotomic m ℚ} ^ s :=
  (Ideal.Quotient.factor (sec10n_level_le m s)).comp
    ((Pi.evalRingHom (fun n => Polynomial ℚ ⧸ ratHabiroSystem.level n) (m * s)).comp
      (Subring.subtype _))

private theorem sec10n_piLevel_eq (m : ℕ+) (s : ℕ) (x : ratHabiroSystem.limit) {n : ℕ}
    (hn : (m : ℕ) * s ≤ n) {g : Polynomial ℚ}
    (hg : Ideal.Quotient.mk (ratHabiroSystem.level n) g = x.val n) :
    sec10n_piLevel m s x = Ideal.Quotient.mk _ g := by
  have hc := ratHabiroSystem.compat x hn
  rw [← hg, Ideal.Quotient.factor_mk] at hc
  change Ideal.Quotient.factor (sec10n_level_le m s) (x.val (m * s)) = _
  rw [← hc, Ideal.Quotient.factor_mk]

private theorem sec10n_piLevel_compat (m : ℕ+) {s t : ℕ} (hle : s ≤ t) :
    (Ideal.Quotient.factorPow (Ideal.span {Polynomial.cyclotomic m ℚ}) hle).comp
      (sec10n_piLevel m t) = sec10n_piLevel m s := by
  ext x
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x.val (m * t))
  rw [RingHom.comp_apply, sec10n_piLevel_eq m t x le_rfl hg,
    sec10n_piLevel_eq m s x (Nat.mul_le_mul_left _ hle) hg, Ideal.Quotient.factor_mk]

/-- The component `lim_n ℚ[q]/(a_n) → lim_s ℚ[q]/(t_mˢ)`. -/
private def sec10n_pi (m : ℕ+) :
    ratHabiroSystem.limit →+*
      AdicCompletion (Ideal.span {Polynomial.cyclotomic m ℚ}) (Polynomial ℚ) :=
  AdicCompletion.liftRingHom _ (sec10n_piLevel m) (sec10n_piLevel_compat m)

private theorem sec10n_evalₐ_pi (m : ℕ+) (s : ℕ) (x : ratHabiroSystem.limit) :
    AdicCompletion.evalₐ _ s (sec10n_pi m x) = sec10n_piLevel m s x :=
  AdicCompletion.evalₐ_liftRingHom _ _ (sec10n_piLevel_compat m) s x

private theorem sec10n_pi_of (m : ℕ+) (f : Polynomial ℚ) :
    sec10n_pi m (ratHabiroSystem.of f) = AdicCompletion.of _ _ f := by
  refine AdicCompletion.ext_evalₐ fun s => ?_
  rw [sec10n_evalₐ_pi, AdicCompletion.evalₐ_of]
  exact sec10n_piLevel_eq m s (ratHabiroSystem.of f) le_rfl (g := f) rfl

private theorem sec10n_pi_injective (x : ratHabiroSystem.limit)
    (hx : ∀ m, sec10n_pi m x = 0) : x = 0 := by
  apply Subtype.ext
  funext n
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x.val n)
  refine hg.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
  refine Ideal.mem_span_singleton.mpr (sec10n_ratA_dvd fun m => ?_)
  have h := sec10n_evalₐ_pi m (n / m) x
  rw [hx m, map_zero, sec10n_piLevel_eq m (n / m) x (Nat.mul_div_le n m) hg] at h
  have h' := Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h'

private theorem sec10n_crt_exists (t : Finset ℕ) (q c : ℕ → Polynomial ℚ)
    (hq : ∀ i j, i ≠ j → IsCoprime (q i) (q j)) :
    ∃ g, ∀ j ∈ t, q j ∣ g - c j := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert i t hi ih =>
    obtain ⟨g, hg⟩ := ih
    have hcop : IsCoprime (q i) (∏ j ∈ t, q j) :=
      IsCoprime.prod_right fun j hj => hq i j (fun h => hi (h ▸ hj))
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨g * (u * q i) + c i * (v * ∏ j ∈ t, q j), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with hji | hjt
    · rw [hji]
      exact ⟨(g - c i) * u, by linear_combination (c i) * huv⟩
    · obtain ⟨w, hw⟩ := hg j hjt
      obtain ⟨z, hz⟩ := Finset.dvd_prod_of_mem q hjt
      exact ⟨w + (c i - g) * v * z, by
        linear_combination hw + (c i - g) * v * hz + g * huv⟩

private theorem sec10n_pi_surjective
    (y : ∀ m : ℕ+, AdicCompletion (Ideal.span {Polynomial.cyclotomic m ℚ}) (Polynomial ℚ)) :
    ∃ x : ratHabiroSystem.limit, ∀ m, sec10n_pi m x = y m := by
  have hlift : ∀ (m : ℕ+) (s : ℕ), ∃ r : Polynomial ℚ,
      Ideal.Quotient.mk _ r =
        AdicCompletion.evalₐ (Ideal.span {Polynomial.cyclotomic (m : ℕ) ℚ}) s (y m) :=
    fun m s => Ideal.Quotient.mk_surjective _
  choose Y hY using hlift
  have hYc : ∀ (m : ℕ+) {s t : ℕ}, s ≤ t →
      Polynomial.cyclotomic (m : ℕ) ℚ ^ s ∣ Y m t - Y m s := by
    intro m s t hst
    have h := sec10n_factorPow_evalₐ (Ideal.span {Polynomial.cyclotomic (m : ℕ) ℚ}) hst (y m)
    rw [← hY m t, ← hY m s, Ideal.Quotient.factor_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    exact h
  have hcrt : ∀ n : ℕ, ∃ g : Polynomial ℚ, ∀ m : ℕ+,
      Polynomial.cyclotomic (m : ℕ) ℚ ^ (n / m) ∣ g - Y m (n / m) := by
    intro n
    obtain ⟨g, hg⟩ := sec10n_crt_exists (Finset.Icc 1 n)
      (fun j => Polynomial.cyclotomic j ℚ ^ (n / j))
      (fun j => if hj : 0 < j then Y ⟨j, hj⟩ (n / j) else 0)
      (fun i j hij => (Polynomial.cyclotomic.isCoprime_rat hij).pow)
    refine ⟨g, fun m => ?_⟩
    by_cases hm : (m : ℕ) ≤ n
    · have h := hg m (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt m.pos, hm⟩)
      simp only [m.pos, ↓reduceDIte] at h
      exact h
    · rw [Nat.div_eq_of_lt (not_le.mp hm), pow_zero]
      exact one_dvd _
  choose G hG using hcrt
  have hmem : (fun n => Ideal.Quotient.mk (ratHabiroSystem.level n) (G n)) ∈
      ratHabiroSystem.limit := by
    unfold Masullo.System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    rw [Masullo.System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.mpr (sec10n_ratA_dvd fun m => ?_)
    have hle : n / (m : ℕ) ≤ (n + 1) / (m : ℕ) := Nat.div_le_div_right (Nat.le_succ n)
    have h1 := (pow_dvd_pow (Polynomial.cyclotomic (m : ℕ) ℚ) hle).trans (hG (n + 1) m)
    have h := dvd_sub (dvd_add h1 (hYc m hle)) (hG n m)
    have e : G (n + 1) - G n = G (n + 1) - Y m ((n + 1) / m) +
        (Y m ((n + 1) / m) - Y m (n / m)) - (G n - Y m (n / m)) := by ring
    rw [e]
    exact h
  refine ⟨⟨_, hmem⟩, fun m => AdicCompletion.ext_evalₐ fun s => ?_⟩
  rw [sec10n_evalₐ_pi, sec10n_piLevel_eq m s ⟨_, hmem⟩ le_rfl (g := G (m * s)) rfl, ← hY m s,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have h := hG (m * s) m
  rwa [Nat.mul_div_cancel_left s m.pos] at h

end Sec10nRatCRT

/-- Paper: ADII Equation (10.7.1), p. 42. Over `ℚ` distinct cyclotomic polynomials are pairwise
comaximal, and the Chinese remainder theorem gives
`lim_n ℚ[q]/(a_n) = ∏_{m ≥ 1} lim_s ℚ[q]/(t_mˢ)`, compatibly with the maps from `ℚ[q]`. -/
theorem rational_crt :
    ∃ φ : ratHabiroSystem.limit ≃+*
        (∀ m : ℕ+, AdicCompletion (Ideal.span {Polynomial.cyclotomic m ℚ}) (Polynomial ℚ)),
      ∀ f : Polynomial ℚ, φ (ratHabiroSystem.of f) = fun _ => AdicCompletion.of _ _ f := by
  have hinj : Function.Injective (RingHom.pi sec10n_pi) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact sec10n_pi_injective x fun m => congrFun hx m
  have hsurj : Function.Surjective (RingHom.pi sec10n_pi) := fun y => by
    obtain ⟨x, hx⟩ := sec10n_pi_surjective y
    exact ⟨x, funext hx⟩
  exact ⟨RingEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun f => funext fun m => sec10n_pi_of m f⟩

/-- Paper: ADII Equation (10.7.1), p. 42. The map `ℋ → lim_n ℚ[q]/(a_n)`. -/
@[expose] def habiroToRat : Habiro →+* ratHabiroSystem.limit :=
  habiroSystem.map ratHabiroSystem (Polynomial.mapRingHom (Int.castRingHom ℚ)) id monotone_id
    (fun n => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self ((a n).map (Int.castRingHom ℚ))))))

section Sec10nHabiroToRat

open Polynomial

/-- The coefficient of `(q − 1)^n` in the expansion of a rational polynomial at `q = 1`. -/
private def sec10n_L (n : ℕ) (f : Polynomial ℚ) : ℚ := (f.comp (X + 1)).coeff n

private theorem sec10n_L_add (n : ℕ) (f g : Polynomial ℚ) :
    sec10n_L n (f + g) = sec10n_L n f + sec10n_L n g := by
  rw [sec10n_L, add_comp, coeff_add, sec10n_L, sec10n_L]

private theorem sec10n_L_C_mul (n : ℕ) (c : ℚ) (f : Polynomial ℚ) :
    sec10n_L n (C c * f) = c * sec10n_L n f := by
  rw [sec10n_L, mul_comp, C_comp, coeff_C_mul, sec10n_L]

private theorem sec10n_A_comp (m : ℕ) :
    ((a m).map (Int.castRingHom ℚ)).comp (X + 1) =
      X ^ m * ((-1) ^ m * ((d m).map (Int.castRingHom ℚ)).comp (X + 1)) := by
  rw [a_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, h, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, mul_comp, pow_comp, neg_comp, sub_comp, X_comp,
    one_comp, add_sub_cancel_right, neg_pow, mul_assoc, mul_left_comm]

private theorem sec10n_L_A_mul {n m : ℕ} (hnm : n < m) (g : Polynomial ℚ) :
    sec10n_L n ((a m).map (Int.castRingHom ℚ) * g) = 0 := by
  rw [sec10n_L, mul_comp, sec10n_A_comp, mul_assoc]
  exact (Polynomial.X_pow_dvd_iff.mp (Dvd.intro _ rfl)) n hnm

private theorem sec10n_d_eval_one (n : ℕ) : (d n).eval 1 ≠ 0 := by
  rw [d_eq_prod, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [qInt_eq_sum, eval_finsetSum]
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.succ_ne_zero i

private theorem sec10n_L_A_self (n : ℕ) : sec10n_L n ((a n).map (Int.castRingHom ℚ)) ≠ 0 := by
  have hc := coeff_X_pow_mul ((-1) ^ n * ((d n).map (Int.castRingHom ℚ)).comp (X + 1)) n 0
  rw [zero_add] at hc
  rw [sec10n_L, sec10n_A_comp, hc, coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_neg, eval_one,
    eval_comp, eval_add, eval_X, eval_one, zero_add, eval_one_map]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  rw [eq_intCast]
  exact_mod_cast sec10n_d_eval_one n

private theorem sec10n_L_map (n : ℕ) (f : S) :
    ∃ z : ℤ, sec10n_L n (f.map (Int.castRingHom ℚ)) = z := by
  refine ⟨(f.comp (X + 1)).coeff n, ?_⟩
  rw [sec10n_L, ← eq_intCast (Int.castRingHom ℚ), ← coeff_map, Polynomial.map_comp,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]

/-- Polynomial representatives of the witness: `Y (n+1) − Y n ∈ (a_n)` and the coefficient of
`(q − 1)^n` of `Y (n+1)` is `1/(n+1)`. -/
private def sec10n_Y : ℕ → Polynomial ℚ
  | 0 => 0
  | n + 1 => sec10n_Y n +
      C ((1 / ((n : ℚ) + 1) - sec10n_L n (sec10n_Y n)) /
        sec10n_L n ((a n).map (Int.castRingHom ℚ))) * (a n).map (Int.castRingHom ℚ)

private theorem sec10n_L_Y_succ (n : ℕ) : sec10n_L n (sec10n_Y (n + 1)) = 1 / ((n : ℚ) + 1) := by
  rw [sec10n_Y, sec10n_L_add, sec10n_L_C_mul, div_mul_cancel₀ _ (sec10n_L_A_self n),
    add_sub_cancel]

private theorem sec10n_Y_mem : (fun n => Ideal.Quotient.mk (ratHabiroSystem.level n) (sec10n_Y n)) ∈
    ratHabiroSystem.limit := by
  unfold Masullo.System.limit
  rw [TauCeti.mem_ringTowerLimit]
  intro n
  rw [Masullo.System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, sec10n_Y,
    add_sub_cancel_left]
  exact Ideal.mem_span_singleton.mpr (Dvd.intro_left _ rfl)

end Sec10nHabiroToRat

/-- Paper: ADII §10.7, p. 42. Elements of `ℋ ⊗ ℚ` have a common integer denominator at all
roots, whereas a tuple of constants `1/p_m` on the right of (10.7.1) need not: the map
`ℋ ⊗ ℚ → lim_n ℚ[q]/(a_n)` is not surjective. -/
theorem habiroToRat_not_surjective :
    ∃ y : ratHabiroSystem.limit, ∀ (x : Habiro) (N : ℕ), 0 < N →
      (N : ratHabiroSystem.limit) * y ≠ habiroToRat x := by
  refine ⟨⟨_, sec10n_Y_mem⟩, fun x N hN heq => ?_⟩
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective ((x : habiroSystem.limit).val (N + 1))
  have h1 := congrArg (fun z : ratHabiroSystem.limit => z.val (N + 1)) heq
  have h2 : (N : Polynomial ℚ ⧸ ratHabiroSystem.level (N + 1)) *
      Ideal.Quotient.mk (ratHabiroSystem.level (N + 1)) (sec10n_Y (N + 1)) =
      Ideal.Quotient.mk (ratHabiroSystem.level (N + 1)) (f.map (Int.castRingHom ℚ)) := by
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · change Ideal.quotientMap (ratHabiroSystem.level (N + 1))
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) _ ((x : habiroSystem.limit).val (N + 1)) = _
      rw [← hf]
      rfl
  rw [← map_natCast (Ideal.Quotient.mk (ratHabiroSystem.level (N + 1))), ← map_mul,
    Ideal.Quotient.eq] at h2
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h2
  have h3 := congrArg (sec10n_L N) (sub_eq_iff_eq_add.mp hg)
  obtain ⟨z, hz⟩ := sec10n_L_map N f
  rw [sec10n_L_add, sec10n_L_A_mul (Nat.lt_succ_self N), hz, zero_add,
    ← Polynomial.C_eq_natCast, sec10n_L_C_mul, sec10n_L_Y_succ] at h3
  have h4 : (N : ℚ) = z * ((N : ℚ) + 1) := by
    rw [← h3]
    field_simp
  have h5 : (N : ℤ) = z * ((N : ℤ) + 1) := by exact_mod_cast h4
  have h6 : ((N : ℤ) + 1) ∣ (N : ℤ) := ⟨z, h5.trans (mul_comm _ _)⟩
  have h7 := Int.le_of_dvd (by exact_mod_cast hN) h6
  omega

/-! ### Two integral targets on the line in characteristic `p` -/

/-- Paper: ADII §10.7, p. 42. For the affine line at `(p, h)` the Taylor comparison gives
`H⁰(Ω^•_{𝔽_p[x]/𝔽_p}) = 𝔽_p[x^p]`. -/
theorem deRham_H0_Fp (p : ℕ) [Fact p.Prime] :
    {f : Polynomial (ZMod p) | KaehlerDifferential.D (ZMod p) (Polynomial (ZMod p)) f = 0} =
      Set.range (Polynomial.expand (ZMod p) p) := by
  have hD (f : Polynomial (ZMod p)) :
      KaehlerDifferential.D (ZMod p) (Polynomial (ZMod p)) f = 0 ↔
        Polynomial.derivative f = 0 := by
    rw [← KaehlerDifferential.polynomialEquiv_D, LinearEquiv.map_eq_zero_iff]
  ext f
  rw [Set.mem_ofPred_eq, hD, Set.mem_range]
  constructor
  · intro hf
    exact ⟨Polynomial.contract p f,
      Polynomial.expand_contract p hf (Fact.out : p.Prime).ne_zero⟩
  · rintro ⟨g, rfl⟩
    rw [Polynomial.derivative_expand, CharP.cast_eq_zero, zero_mul, mul_zero]

/-- Paper: ADII §10.7, p. 42. Degree zero of infinitesimal cohomology is the equalizer of
`f(x) ↦ f(x)` and `f(x) ↦ f(x + s)`, which is `𝔽_p`: a polynomial of positive degree
contributes its leading coefficient to the highest power of `s`. The equalizer is computed
in `𝔽_p[x][s]`, which embeds in `𝔽_p[x]⟦s⟧`. -/
theorem infinitesimal_H0_Fp (p : ℕ) [Fact p.Prime] :
    {f : Polynomial (ZMod p) |
        (f.map Polynomial.C).comp (Polynomial.C Polynomial.X + Polynomial.X) = Polynomial.C f} =
      Set.range (Polynomial.C : ZMod p → Polynomial (ZMod p)) := by
  ext f
  rw [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hf
    refine ⟨f.eval 0, ?_⟩
    have hid : (Polynomial.evalRingHom (0 : ZMod p)).comp Polynomial.C = RingHom.id _ := by
      ext x
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        RingHom.id_apply]
    have := congrArg (Polynomial.map (Polynomial.evalRingHom (0 : ZMod p))) hf
    simp only [Polynomial.map_comp, Polynomial.map_map, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, hid, Polynomial.map_id, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.C_0, zero_add, Polynomial.comp_X] at this
    exact this.symm
  · rintro ⟨c, rfl⟩
    rw [Polynomial.map_C, Polynomial.C_comp]

/-! ### The localization `S'` -/

/-- Paper: ADII §10.7, p. 42. The cyclotomic polynomials `t_s` whose index has at least two
distinct prime factors. -/
@[expose] def mixedDenoms : Submonoid S := Submonoid.closure {x | ∃ s, TwoPrimes s ∧ x = cycl s}

/-- Paper: ADII §10.7, p. 42. `ℤ_(p)` is a localization at the prime `(p)`. -/
theorem span_prime_isPrime {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)

section Sec10nFibre

open Polynomial

private theorem sec10n_evalZetaO_aeval (m : ℕ) [NeZero m] (f : S) :
    evalZetaO m f = aeval (zetaO m) f := rfl

private theorem sec10n_evalZetaO_coe (m : ℕ) [NeZero m] (f : S) :
    (evalZetaO m f : CyclotomicField m ℚ) = aeval (zeta m) f := by
  rw [sec10n_evalZetaO_aeval, aeval_subalgebra_coe]
  rfl

private theorem sec10n_evalZetaO_surjective (m : ℕ) [NeZero m] :
    Function.Surjective (evalZetaO m) := by
  rintro ⟨x, hx⟩
  rw [Om, Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, hf⟩ := hx
  exact ⟨f, Subtype.ext ((sec10n_evalZetaO_coe m f).trans hf)⟩

private theorem sec10n_evalZetaO_ker (m : ℕ) [NeZero m] :
    RingHom.ker (evalZetaO m) = Ideal.span {cycl m} := by
  have hz := zeta_isPrimitiveRoot m
  have hp := NeZero.pos m
  rw [cycl, cyclotomic_eq_minpoly hz hp, ← minpoly.ker_eval (hz.isIntegral hp)]
  ext f
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  constructor
  · intro he
    exact (sec10n_evalZetaO_coe m f).symm.trans (congrArg Subtype.val he)
  · intro he
    exact Subtype.ext ((sec10n_evalZetaO_coe m f).trans he)

private theorem sec10n_prime_away {s p : ℕ} (hs : TwoPrimes s) :
    ∃ l : ℕ, l.Prime ∧ l ∣ s ∧ l ≠ p := by
  classical
  by_contra! h
  have hcard := Finset.card_le_one_iff_subset_singleton.mpr
    ⟨p, fun l hl => Finset.mem_singleton.mpr
      (h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl))⟩
  exact (not_le_of_gt hs) hcard

-- The geometric sum has an integral inverse when the root is different from one.
private theorem sec10n_geom_unit {R : Type*} [CommRing R] [IsDomain R]
    {w : R} {n l : ℕ} (hn : 1 < n) (hw : w ^ n = 1) (hl : l.Coprime n)
    (hw₁ : w ≠ 1) : IsUnit (∑ i ∈ Finset.range l, w ^ i) := by
  obtain ⟨d, -, hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime hl hn
  have hmod : l * d ≡ 1 [MOD n] := hd.trans (Nat.mod_eq_of_lt hn).symm
  have hpow : (w ^ l) ^ d = w := by
    rw [← pow_mul, pow_eq_pow_of_modEq hmod hw, pow_one]
  refine IsUnit.of_mul_eq_one (∑ j ∈ Finset.range d, (w ^ l) ^ j)
    (mul_right_cancel₀ (sub_ne_zero.mpr hw₁) ?_)
  rw [mul_comm (∑ i ∈ Finset.range l, w ^ i), mul_assoc, geom_sum_mul,
    geom_sum_mul, hpow, one_mul]

private theorem sec10n_cycl_dvd_expand {l k : ℕ} (hl : l.Prime) (hk : 0 < k) :
    cycl (l * k) ∣ expand ℤ k (cycl l) := by
  have : Fact l.Prime := ⟨hl⟩
  have hk' : k ∈ (l * k).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left k l, by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hl.one_lt hk⟩
  have hd := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hk'
  have hfactor := congrArg (expand ℤ k) (cyclotomic_prime_mul_X_sub_one ℤ l)
  simp only [map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul,
    Nat.mul_comm k l] at hfactor
  have hne : (X ^ k - 1 : S) ≠ 0 := by
    intro h
    have hh := congrArg natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_one, hk.ne'] at hh
  rw [← hfactor, mul_comm (expand ℤ k (cyclotomic l ℤ)),
    mul_dvd_mul_iff_left hne] at hd
  exact hd

-- For a mixed index a prime divisor away from p supplies the geometric sum.
private theorem sec10n_mixed_units {T : Type*} [CommRing T] {m p a : ℕ} [NeZero m]
    (hp : p.Prime) (ha : 0 < a) (hm : m = p ^ a) (g : Om m →+* T)
    (hg : ∀ l : ℕ, l.Prime → l ≠ p → IsUnit (l : T)) (s : mixedDenoms) :
    IsUnit (g (evalZetaO m s)) := by
  refine Submonoid.closure_induction (motive := fun x _ => IsUnit (g (evalZetaO m x)))
    ?_ (by simp only [map_one, isUnit_one]) (by
      intro x y _ _ hx hy
      simpa only [map_mul] using hx.mul hy) s.property
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨l, hl, ⟨k, rfl⟩, hlp⟩ := sec10n_prime_away (p := p) hs
  have hk : 0 < k := by
    by_contra! hk
    have := hs.one_lt
    simp only [Nat.eq_zero_of_le_zero hk, mul_zero] at this
    omega
  have hn : 1 < m := hm ▸ one_lt_pow₀ hp.one_lt ha.ne'
  have hcop : l.Coprime m := hm ▸ ((Nat.coprime_primes hl hp).mpr hlp).pow_right a
  have hz : zetaO m ^ m = 1 := Subtype.ext (zeta_isPrimitiveRoot m).pow_eq_one
  let w := zetaO m ^ k
  have hw : w ^ m = 1 := by rw [show w = zetaO m ^ k from rfl, ← pow_mul,
    Nat.mul_comm k m, pow_mul, hz, one_pow]
  have : Fact l.Prime := ⟨hl⟩
  have hsum : evalZetaO m (expand ℤ k (cycl l)) =
      ∑ i ∈ Finset.range l, w ^ i := by
    rw [sec10n_evalZetaO_aeval, expand_aeval, cycl, cyclotomic_prime, map_sum]
    simp only [map_pow, aeval_X, w]
  apply isUnit_of_dvd_unit
    (map_dvd (g.comp (evalZetaO m)) (sec10n_cycl_dvd_expand hl hk))
  rw [RingHom.comp_apply, hsum]
  by_cases hw₁ : w = 1
  · simp only [hw₁, one_pow, Finset.sum_const, Finset.card_range, nsmul_one, map_natCast]
    exact hg l hl hlp
  · exact (sec10n_geom_unit hn hw hcop hw₁).map g

private theorem sec10n_cycl_pow_mul {p : ℕ} (hp : p.Prime) (l k : ℕ) :
    cycl (p ^ (k + 1) * l) = expand ℤ (p ^ k) (cycl (l * p)) := by
  induction k with
  | zero => simp only [pow_zero, expand_one, zero_add, pow_one, Nat.mul_comm p l]
  | succ k ih =>
      have hd : p ∣ p ^ (k + 1) * l := dvd_mul_of_dvd_left
        (dvd_pow_self p (Nat.succ_ne_zero k)) l
      rw [pow_succ' p k, expand_mul, ← ih]
      calc
        _ = cycl ((p ^ (k + 1) * l) * p) := by
          congr 1
          rw [pow_succ p (k + 1)]
          ac_rfl
        _ = expand ℤ p (cycl (p ^ (k + 1) * l)) :=
          (cyclotomic_expand_eq_cyclotomic hp hd ℤ).symm

-- The complementary factor at the primitive p-th root is already an integral unit.
private theorem sec10n_away_primes_units {T : Type*} [CommRing T] {m p k : ℕ}
    [NeZero m] (hp : p.Prime) (hm : m = p ^ (k + 1)) (g : Om m →+* T)
    (hg : ∀ s : mixedDenoms, IsUnit (g (evalZetaO m s)))
    {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) : IsUnit (l : T) := by
  have hmem : cycl (m * l) ∈ mixedDenoms := by
    apply Submonoid.subset_closure
    refine ⟨m * l, ?_, rfl⟩
    rw [TwoPrimes, hm, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hl.ne_zero,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, hl.primeFactors,
      Finset.singleton_union, Finset.card_pair hlp.symm]
  have hz : zetaO m ^ m = 1 := Subtype.ext (zeta_isPrimitiveRoot m).pow_eq_one
  let w := zetaO m ^ (p ^ k)
  have hw : w ^ p = 1 := by rw [show w = zetaO m ^ (p ^ k) from rfl,
    ← pow_mul, ← pow_succ, ← hm, hz]
  have hw₁ : w ≠ 1 := by
    intro he
    have he' : zeta m ^ (p ^ k) = 1 := congrArg Subtype.val he
    refine (zeta_isPrimitiveRoot m).pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero) ?_ he'
    rw [hm, pow_succ]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
  have : Fact l.Prime := ⟨hl⟩
  have hunit : IsUnit (aeval w (cycl l)) := by
    rw [cycl, cyclotomic_prime, map_sum]
    simp only [map_pow, aeval_X]
    exact sec10n_geom_unit hp.one_lt hw ((Nat.coprime_primes hl hp).mpr hlp) hw₁
  have heval : evalZetaO m (cycl (m * l)) = aeval w (cycl (l * p)) := by
    rw [sec10n_evalZetaO_aeval, congrArg (· * l) hm, sec10n_cycl_pow_mul hp, expand_aeval]
  have hpl : ¬p ∣ l := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp h).symm
  have heq : aeval w (cycl (l * p)) * aeval w (cycl l) = (l : Om m) := by
    rw [← map_mul, cycl, cycl, ← cyclotomic_expand_eq_cyclotomic_mul hp hpl, expand_aeval, hw,
      cyclotomic_prime, map_sum]
    simp only [map_pow, aeval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
  have hu : IsUnit (g (evalZetaO m (cycl (m * l)))) := hg ⟨_, hmem⟩
  rw [heval] at hu
  simpa only [← map_mul, heq, map_natCast] using hu.mul (hunit.map g)

private theorem sec10n_int_units {T : Type*} [CommRing T] {p : ℕ}
    (h : ∀ l : ℕ, l.Prime → l ≠ p → IsUnit (l : T)) (z : ℤ)
    (hz : ¬ (p : ℤ) ∣ z) : IsUnit (z : T) := by
  have hn : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : T) := by
    apply induction_on_primes
    · exact fun h0 => (h0 (dvd_zero p)).elim
    · exact fun _ => by simp only [Nat.cast_one, isUnit_one]
    · intro l n hl ih hln
      have hlp : l ≠ p := fun hEq => hln (hEq ▸ dvd_mul_right l n)
      rw [Nat.cast_mul]
      exact (h l hl hlp).mul (ih fun hd => hln (dvd_mul_of_dvd_right hd l))
  have hu := hn z.natAbs (mt Int.natCast_dvd.mpr hz)
  rcases Int.natAbs_eq z with he | he
  · rw [congrArg (Int.cast : ℤ → T) he, Int.cast_natCast]
    exact hu
  · rw [congrArg (Int.cast : ℤ → T) he, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

private theorem sec10n_isLocalization_sup {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] (M N : Submonoid R) [IsLocalization M T]
    (hN : ∀ x ∈ N, IsUnit (algebraMap R T x)) : IsLocalization (M ⊔ N) T := by
  apply IsLocalization.of_le (M := M) _ le_sup_left
  exact sup_le (c := (IsUnit.submonoid T).comap (algebraMap R T))
    (fun x hx => IsLocalization.map_units T (⟨x, hx⟩ : M)) hN

end Sec10nFibre

/-- Paper: ADII §10.7, p. 42. At `m = p^a`, `S'/t_m = ℤ_(p)[ζ_m]`, where `S'` is the
localization of `S` at all `t_s` whose index has at least two distinct prime factors: this
change of base removes exactly the primes away from `p` on this fibre. The isomorphism is
compatible with `S`, so `q` acts by `ζ_m` (p. 42, TeX line 3506, with p. 37): the class of
`f ∈ S` goes to `f(ζ_m) ⊗ 1`. -/
theorem localized_fibre {m : ℕ} [NeZero m] {p : ℕ} (hp : p.Prime)
    (hm : ∃ a, 0 < a ∧ m = p ^ a) :
    haveI := span_prime_isPrime hp
    let B := Localization mixedDenoms
    let I : Ideal B := Ideal.span {algebraMap S B (cycl m)}
    let Zp := Localization.AtPrime (Ideal.span {(p : ℤ)})
    ∃ e : B ⧸ I ≃+* TensorProduct ℤ (Om m) Zp,
      ∀ f : S, e (Ideal.Quotient.mk I (algebraMap S B f)) =
        (evalZetaO m f) ⊗ₜ[ℤ] (1 : Zp) := by
  intro B I Zp
  obtain ⟨_ | k, ha, hm⟩ := hm
  · exact (Nat.lt_irrefl _ ha).elim
  let Q := B ⧸ I
  let P := Ideal.span {(p : ℤ)}
  have : P.IsPrime := span_prime_isPrime hp
  -- The tensor in the statement uses the modules given by integer scalar multiplication.
  have hZp : @IsLocalization ℤ _ P.primeCompl Zp _ (Ring.toIntAlgebra Zp) := by
    rw [Subsingleton.elim (Ring.toIntAlgebra Zp) (inferInstance : Algebra ℤ Zp)]
    infer_instance
  let _ : Algebra ℤ Zp := Ring.toIntAlgebra Zp
  let _ : Algebra ℤ (Om m) := Ring.toIntAlgebra (Om m)
  let T := TensorProduct ℤ (Om m) Zp
  let M := mixedDenoms.map (evalZetaO m)
  let N := Algebra.algebraMapSubmonoid (Om m) P.primeCompl
  let π : B →+* Q := Ideal.Quotient.mk I
  have hker : RingHom.ker π = (RingHom.ker (evalZetaO m)).map (algebraMap S B) := by
    rw [Ideal.mk_ker, sec10n_evalZetaO_ker, Ideal.map_span, Set.image_singleton]
  let φ := π.comp (algebraMap S B)
  have hkerφ : RingHom.ker (evalZetaO m) ≤ RingHom.ker φ := by
    intro f hf
    show algebraMap S B f ∈ RingHom.ker π
    rw [hker]
    exact Ideal.mem_map_of_mem _ hf
  let g : Om m →+* Q :=
    (evalZetaO m).liftOfSurjective (sec10n_evalZetaO_surjective m) ⟨φ, hkerφ⟩
  let _ : Algebra (Om m) Q := g.toAlgebra
  have hg (f : S) : g (evalZetaO m f) = π (algebraMap S B f) :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hM : IsLocalization M Q :=
    IsLocalization.of_surjective mixedDenoms B (evalZetaO m) (sec10n_evalZetaO_surjective m)
      π Ideal.Quotient.mk_surjective (RingHom.ext fun f => (hg f).symm) hker.le
  have hN : IsLocalization N T := IsLocalization.tensor Zp P.primeCompl
  have hprime (l : ℕ) (hl : l.Prime) (hlp : l ≠ p) : IsUnit (l : T) := by
    have hmem : (l : ℤ) ∈ P.primeCompl := Ideal.mem_primeCompl_iff.mpr (fun h => by
      have hd : p ∣ l := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h)
      exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp hd).symm)
    have hu := IsLocalization.map_units Zp (⟨_, hmem⟩ : P.primeCompl)
    simpa only [map_natCast] using hu.map
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := Om m) (B := Zp)).toRingHom
  have hQT : IsLocalization (M ⊔ N) Q := by
    apply sec10n_isLocalization_sup M N
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ¬ (p : ℤ) ∣ z := fun h =>
      Ideal.mem_primeCompl_iff.mp hz (Ideal.mem_span_singleton.mpr h)
    have hcast : algebraMap (Om m) Q (algebraMap ℤ (Om m) z) = (z : Q) :=
      map_intCast ((algebraMap (Om m) Q).comp (algebraMap ℤ (Om m))) z
    rw [hcast]
    apply sec10n_int_units (fun l hl hlp => ?_) z hz'
    exact sec10n_away_primes_units hp hm g
      (fun s => IsLocalization.map_units Q (⟨evalZetaO m s, ⟨s, s.property, rfl⟩⟩ : M)) hl hlp
  have hTT : IsLocalization (M ⊔ N) T := by
    rw [sup_comm]
    apply sec10n_isLocalization_sup N M
    rintro _ ⟨s, hs, rfl⟩
    exact sec10n_mixed_units hp ha hm (algebraMap (Om m) T) hprime ⟨s, hs⟩
  let e := IsLocalization.algEquiv (M ⊔ N) Q T
  refine ⟨e.toRingEquiv, fun f => ?_⟩
  exact (congrArg e (hg f).symm).trans (e.commutes (evalZetaO m f))

/-- Paper: ADII §10.7, pp. 42–43. The scalar computation behind the specialization of the
relation `t_m(q)u = t_m(q^m)Y^m − 1` in the Adams envelope of `S'[Y] → S'[1/t_m]`,
`Y ↦ 1/t_m`, to `pY^m = 1`: `t_m(ζ_m^m) = p` at `m = p^a`. Only this scalar identity is
stated; the special Adams algebra itself is left open (see the note below). -/
theorem evalZeta_cycl_comp_pow {m : ℕ} [NeZero m] {p : ℕ} (hp : p.Prime)
    (hm : ∃ a, 0 < a ∧ m = p ^ a) :
    evalZeta m ((cycl m).comp (Polynomial.X ^ m)) = p := by
  obtain ⟨a, ha, hma⟩ := hm
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have := Fact.mk hp
  have h1 : (cycl m).eval 1 = (p : ℤ) := by
    rw [cycl, hma]
    exact Polynomial.eval_one_cyclotomic_prime_pow k
  rw [evalZeta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, (zeta_isPrimitiveRoot m).pow_eq_one]
  have h2 := Polynomial.hom_eval₂ (cycl m) (RingHom.id ℤ)
    (Int.castRingHom (CyclotomicField m ℚ)) 1
  rw [Polynomial.eval₂_id, h1, RingHom.comp_id, map_one, eq_intCast, Int.cast_natCast] at h2
  exact h2.symm

/-- Paper: ADII §10.7, p. 42 (TeX lines 3506–3517). Joint sanity of the localization `S'` on the
prime-power fibre `p = m = 2`, `a = 1`: the mixed factor `t_6` (index `6 = 2 · 3`) lies in
`mixedDenoms` and becomes a unit in `S'`, while the surviving prime-power factor `t_2` stays a
nonunit (evaluating at `q = 1` sends every inverted factor to `1` and `t_2` to `2`, a
nonunit of `ℤ`). This rules out a localization that inverts too much, e.g. all of `S ∖ 0`. -/
theorem mixed_sanity :
    Nat.Prime 2 ∧ (∃ a : ℕ, 0 < a ∧ (2 : ℕ) = 2 ^ a) ∧
    cycl 6 ∈ mixedDenoms ∧
    IsUnit (algebraMap S (Localization mixedDenoms) (cycl 6)) ∧
    ¬ IsUnit (algebraMap S (Localization mixedDenoms) (cycl 2)) := by
  have hmem : cycl 6 ∈ mixedDenoms := Submonoid.subset_closure ⟨6, twoPrimes_six, rfl⟩
  refine ⟨Nat.prime_two, ⟨1, one_pos, rfl⟩, hmem,
    IsLocalization.map_units _ (⟨_, hmem⟩ : mixedDenoms), ?_⟩
  intro hu
  let g : S →+* ℤ := Polynomial.evalRingHom 1
  have hg : ∀ y : mixedDenoms, IsUnit (g y) := by
    rintro ⟨y, hy⟩
    refine Submonoid.closure_induction (motive := fun y _ => IsUnit (g y)) ?_ ?_ ?_ hy
    · rintro x ⟨s, hs, rfl⟩
      rw [Polynomial.coe_evalRingHom, cycl_eval_one hs]
      exact isUnit_one
    · rw [map_one]
      exact isUnit_one
    · intro x y _ _ hx hy
      rw [map_mul]
      exact hx.mul hy
  have h2 := hu.map (IsLocalization.lift (M := mixedDenoms) hg)
  rw [IsLocalization.lift_eq] at h2
  have hg2 : g (cycl 2) = 2 := by
    rw [Polynomial.coe_evalRingHom, cycl, Polynomial.cyclotomic_two, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    rfl
  rw [hg2, Int.isUnit_iff] at h2
  omega

-- Not formalized: the remaining assertions of the two paragraphs on `S'` (pp. 42–43, TeX lines
-- 3506–3517): that after base change to `S'` the form of Theorem 10.4.2 has a primitive,
-- and that for `R = S'[1/t_m]` the special Adams algebra is `ℚ(ζ_m)[Y, u]/(pY^m − 1)`.
-- They need the constructions of §10.4 over `S'` in place of `S`.

/-! ### Example 10.7.1 -/

/-- Paper: ADII Example 10.7.1, p. 43. The specialization `S[x] → ℤ[x]` at `q = −1`. -/
@[expose] def specNegOne : P[1] →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (evalNegOne ℤ)) (fun _ => Polynomial.X)

/-- Paper: ADII Example 10.7.1, p. 43. The framed Aomoto–Jackson differential specialized at
`q = −1`: `x^n ↦ [n]_{−1} x^{n−1}`. -/
@[expose] def jacksonNegOne : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ :=
  Polynomial.lsum fun n => evalNegOne ℤ (qInt n) • (Polynomial.monomial (n - 1) : ℤ →ₗ[ℤ] Polynomial ℤ)

section Sec10nJackson

private theorem sec10n_eps (n : ℕ) : evalNegOne ℤ (qInt n) = if Even n then 0 else 1 := by
  have hX : evalNegOne ℤ Polynomial.X = -1 := by
    rw [evalNegOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rw [qInt_eq_sum, map_sum]
  simp only [map_pow, hX]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hn
      simp only [hn, hn1, ↓reduceIte, hn.neg_one_pow, zero_add]
    · have hn1 : Even (n + 1) := by
        rw [Nat.even_add_one]
        exact hn
      simp only [hn, hn1, ↓reduceIte, (Nat.not_even_iff_odd.mp hn).neg_one_pow, add_neg_cancel]

private theorem sec10n_jacksonNegOne_monomial (n : ℕ) (c : ℤ) :
    jacksonNegOne (Polynomial.monomial n c) =
      Polynomial.monomial (n - 1) (evalNegOne ℤ (qInt n) * c) := by
  refine (Polynomial.sum_monomial_index c
    (fun k r => (evalNegOne ℤ (qInt k) •
      (Polynomial.monomial (k - 1) : ℤ →ₗ[ℤ] Polynomial ℤ)) r) (map_zero _)).trans ?_
  rw [LinearMap.smul_apply, Polynomial.smul_monomial, smul_eq_mul]

private theorem sec10n_jacksonNegOne_coeff (f : Polynomial ℤ) (j : ℕ) :
    (jacksonNegOne f).coeff j = if Even j then f.coeff (j + 1) else 0 := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro p q hp hq
    rw [map_add, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add]
    split_ifs
    · rfl
    · rw [add_zero]
  · intro n c
    rw [sec10n_jacksonNegOne_monomial, sec10n_eps, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.even_add_one]
      by_cases hn : n = j
      · subst hn
        by_cases he : Even n <;> simp [he]
      · simp [hn]

private theorem sec10n_expand_two_iff (f : Polynomial ℤ) :
    f ∈ LinearMap.range (Polynomial.expand ℤ 2).toLinearMap ↔
      ∀ j, ¬ Even j → f.coeff j = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ j hj
    rw [AlgHom.toLinearMap_apply, Polynomial.coeff_expand two_pos]
    split_ifs with h2
    · exact absurd (even_iff_two_dvd.mpr h2) hj
    · rfl
  · intro hf
    refine ⟨Polynomial.contract 2 f, ?_⟩
    ext n
    rw [AlgHom.toLinearMap_apply, Polynomial.coeff_expand two_pos,
      Polynomial.coeff_contract two_ne_zero]
    split_ifs with h2
    · rw [Nat.div_mul_cancel h2]
    · exact (hf n (fun he => h2 (even_iff_two_dvd.mp he))).symm

private theorem sec10n_jacksonPolynomial_monomial (m : Fin 1 →₀ ℕ) (c : S) :
    jacksonPolynomial (0 : Fin 1) (MvPolynomial.monomial m c) =
      qInt (m 0) • MvPolynomial.monomial (m - Finsupp.single 0 1) c :=
  Finsupp.lsum_single S (fun d : Fin 1 →₀ ℕ =>
    qInt (d 0) • MvPolynomial.monomial (d - Finsupp.single 0 1)) m c

private theorem sec10n_specNegOne_monomial (m : Fin 1 →₀ ℕ) (c : S) :
    specNegOne (MvPolynomial.monomial m c) = Polynomial.monomial (m 0) (evalNegOne ℤ c) := by
  rw [specNegOne, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_one, RingHom.comp_apply, Polynomial.C_mul_X_pow_eq_monomial]

end Sec10nJackson

/-- Paper: ADII Example 10.7.1, p. 43. `jacksonNegOne` is the specialization of the
Aomoto–Jackson differential over `S`. -/
theorem jacksonNegOne_spec (b : P[1]) :
    jacksonNegOne (specNegOne b) = specNegOne (jacksonPolynomial 0 b) := by
  induction b using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [sec10n_specNegOne_monomial, sec10n_jacksonNegOne_monomial,
      sec10n_jacksonPolynomial_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
      sec10n_specNegOne_monomial, map_mul (evalNegOne ℤ), Finsupp.tsub_apply, Finsupp.single_eq_same]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- Paper: ADII Example 10.7.1, p. 43. `∂_{−1}(x^{2a}) = 0`. -/
theorem jacksonNegOne_even (k : ℕ) : jacksonNegOne (Polynomial.X ^ (2 * k)) = 0 := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, sec10n_jacksonNegOne_monomial, sec10n_eps]
  simp only [even_two_mul, ↓reduceIte, zero_mul, map_zero]

/-- Paper: ADII Example 10.7.1, p. 43. `∂_{−1}(x^{2a+1}) = x^{2a}`. -/
theorem jacksonNegOne_odd (k : ℕ) :
    jacksonNegOne (Polynomial.X ^ (2 * k + 1)) = Polynomial.X ^ (2 * k) := by
  have hk : ¬ Even (2 * k + 1) := by
    rw [Nat.even_add_one]
    exact not_not.mpr (even_two_mul k)
  rw [← Polynomial.monomial_one_right_eq_X_pow, sec10n_jacksonNegOne_monomial, sec10n_eps]
  simp only [hk, ↓reduceIte, mul_one, Nat.add_sub_cancel,
    Polynomial.monomial_one_right_eq_X_pow]

/-- Paper: ADII Example 10.7.1, p. 43. The kernel of `∂_{−1}` is `ℤ[x²]`. -/
theorem jacksonNegOne_ker :
    LinearMap.ker jacksonNegOne = LinearMap.range (Polynomial.expand ℤ 2).toLinearMap := by
  ext f
  rw [sec10n_expand_two_iff, LinearMap.mem_ker]
  constructor
  · intro hf j hj
    rcases j with _ | j
    · exact absurd Even.zero hj
    · have hj' := congrArg (fun g => g.coeff j) hf
      rw [Nat.even_add_one, not_not] at hj
      simpa only [sec10n_jacksonNegOne_coeff, hj, ↓reduceIte, Polynomial.coeff_zero] using hj'
  · intro hf
    ext j
    rw [sec10n_jacksonNegOne_coeff, Polynomial.coeff_zero]
    split_ifs with hj
    · exact hf (j + 1) (by rw [Nat.even_add_one]; exact not_not.mpr hj)
    · rfl

/-- Paper: ADII Example 10.7.1, p. 43. The image of `∂_{−1}` is `ℤ[x²]`, so its cokernel on
forms is `x ℤ[x²] dx`. -/
theorem jacksonNegOne_range :
    LinearMap.range jacksonNegOne = LinearMap.range (Polynomial.expand ℤ 2).toLinearMap := by
  ext f
  rw [sec10n_expand_two_iff]
  constructor
  · rintro ⟨g, rfl⟩ j hj
    rw [sec10n_jacksonNegOne_coeff]
    simp only [hj, ↓reduceIte]
  · intro hf
    refine ⟨Polynomial.X * f, ?_⟩
    ext j
    rw [sec10n_jacksonNegOne_coeff, Polynomial.coeff_X_mul]
    split_ifs with hj
    · rfl
    · exact (hf j hj).symm

/-- Paper: ADII Example 10.7.1, p. 43; Proposition 10.6.1, p. 39 (TeX lines 3160–3185). Joint
sanity of the specialization at `q = −1` on one input: the variable `x` of `S[x]`
specializes to `x ∈ ℤ[x]`, its specialized Jackson derivative is `[1]_{−1} = 1`, and the
original Aomoto–Jackson differential `S[x] → S[x] dx` is nonzero. (The existence of a
décalage alone holds for a zero complex; this pins the input variable, its specialization and
the nonzero arrow together.) -/
theorem jackson_input_sanity :
    let x : P[1] := MvPolynomial.X 0
    specNegOne x = Polynomial.X ∧
    jacksonNegOne (specNegOne x) = 1 ∧ aomotoJackson.d 0 1 ≠ 0 := by
  intro x
  have hx : specNegOne x = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨hx, ?_, ?_⟩
  · rw [hx]
    have h1 := jacksonNegOne_odd 0
    rwa [mul_zero, zero_add, pow_one, pow_zero] at h1
  · intro h0
    have hd : aomotoJackson.d 0 1 = _ := HomologicalComplex.double_d _ _ zero_ne_one
    rw [hd] at h0
    have h1 : ModuleCat.ofHom (jacksonPolynomial (0 : Fin 1)) = 0 :=
      (Preadditive.IsIso.comp_right_eq_zero _ _).mp
        ((Preadditive.IsIso.comp_left_eq_zero _ _).mp h0)
    have h2 := congrArg (fun φ => φ.hom (MvPolynomial.X 0)) h1
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply] at h2
    have h3 := jacksonPolynomial_X_pow (0 : Fin 1) 1
    rw [pow_one, qInt_one, Nat.sub_self, pow_zero, map_one, mul_one] at h3
    rw [h3] at h2
    exact one_ne_zero h2

/-- Paper: ADII Example 10.7.1, p. 43. In the ordinary de Rham complex over `ℤ` the kernel is
`ℤ`. -/
theorem derivative_ker_int :
    {f : Polynomial ℤ | Polynomial.derivative f = 0} = Set.range Polynomial.C := by
  ext f
  rw [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hf
    exact ⟨f.coeff 0, (Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.derivative_eq_zero.mp hf)).symm⟩
  · rintro ⟨c, rfl⟩
    exact Polynomial.derivative_C

end Masullo.ADII.Hab
