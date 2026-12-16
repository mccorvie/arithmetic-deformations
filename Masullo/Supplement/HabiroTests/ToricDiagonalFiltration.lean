module

public import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.Base
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Masullo.Supplement.HabiroTests.ToricDiagonalFiltration_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.3, pp. 34–35 (TeX lines 2614–2722). Cyclotomic ideals and the
equations of the diagonal: the ideals `U_{b,e}` of (10.3.1), Proposition 10.3.1,
the failure of the unweighted ideals, and Example 10.3.1 together with its
`U`-completed envelope data `UData` and the vanishing of the derived fibre at `−1`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory _root_.Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Multiplicities of cyclotomic factors -/

/-- Paper: ADII §10.3, p. 34. For `j > 1`, `t_j = Φ_j(q)`. -/
@[expose] def cycl (j : ℕ) : S := Polynomial.cyclotomic j ℤ

/-- Paper: ADII §10.3, p. 34. The count `v(j,n) = #{1 ≤ i ≤ n : j ∣ i}`. -/
@[expose] def v (j n : ℕ) : ℕ := ((Finset.Ioc 0 n).filter (j ∣ ·)).card

/-- Paper: ADII §10.3, p. 34. `v(j,n) = ⌊n/j⌋`. -/
theorem v_eq (j n : ℕ) : v j n = n / j := Nat.Ioc_filter_dvd_card_eq_div n j

/-- Paper: ADII §10.3, p. 34. `[i]_q = ∏_{j ∣ i, j > 1} t_j` for `i ≥ 1`. -/
theorem qInt_eq_prod_cycl {i : ℕ} (hi : 0 < i) : qInt i = ∏ j ∈ i.divisors.erase 1, cycl j := by
  rw [qInt_eq_sum]
  exact (Polynomial.prod_cyclotomic_eq_geom_sum hi ℤ).symm

/-- Paper: ADII §10.3, p. 34. The multiplicity of `t_j` in `d_n` is `v(j,n)`:
`d_n = ∏_{2 ≤ j ≤ n} t_j^{v(j,n)}`. -/
theorem d_eq_prod_cycl (n : ℕ) : d n = ∏ j ∈ Finset.Icc 2 n, cycl j ^ v j n := by
  induction n with
  | zero => rw [d_zero]; rfl
  | succ n ih =>
    have hd : d (n+1) = d n * qInt (n+1) := by
      rw [d_eq_prod, d_eq_prod, Finset.prod_range_succ]
    rw [hd, ih, qInt_eq_prod_cycl (Nat.succ_pos n)]
    simp only [v_eq, Nat.succ_div, pow_add, Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.le_succ n)) ?_
      intro j hj hj'
      rw [Finset.mem_Icc] at hj hj'
      have : j = n + 1 := by omega
      rw [this, Nat.div_eq_of_lt (Nat.lt_succ_self n), pow_zero]
    · have : ∀ j, cycl j ^ (if j ∣ n + 1 then 1 else 0) = if j ∣ n + 1 then cycl j else 1 := by
        intro j; split_ifs <;> simp only [pow_one, pow_zero]
      simp only [this]
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, hdvd, -⟩
        have := Nat.le_of_dvd (Nat.succ_pos n) hdvd
        have : j ≠ 0 := by rintro rfl; simp at hdvd
        exact ⟨⟨by omega, by omega⟩, hdvd⟩
      · rintro ⟨⟨h2, -⟩, hdvd⟩
        exact ⟨by omega, hdvd, by omega⟩

/-- Paper: ADII §10.3, p. 34. A product involving only prime-power orders, together with
a power of `h`, is never divisible by `t₆`. -/
theorem cycl_six_not_dvd (c : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, IsPrimePow j) (ex : ℕ → ℕ) :
    ¬ cycl 6 ∣ h ^ c * ∏ j ∈ s, cycl j ^ ex j := by
  have hirr : Irreducible (cycl 6) := Polynomial.cyclotomic.irreducible (by norm_num)
  have hp : Prime (cycl 6) := hirr.prime
  have key : ∀ j, j ≠ 6 → ¬ cycl 6 ∣ cycl j := by
    intro j hj hdvd
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [cycl, cycl, Polynomial.cyclotomic_zero] at hdvd
      exact hirr.not_isUnit (isUnit_of_dvd_one hdvd)
    · have hirrj : Irreducible (cycl j) := Polynomial.cyclotomic.irreducible hjpos
      have hass : Associated (cycl 6) (cycl j) := hirr.associated_of_dvd hirrj hdvd
      have := Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic 6 ℤ)
        (Polynomial.cyclotomic.monic j ℤ) hass
      exact hj (Polynomial.cyclotomic_injective this).symm
  intro hdvd
  rcases hp.dvd_or_dvd hdvd with h1 | h2
  · have h1' := hp.dvd_of_dvd_pow h1
    rw [show h = cycl 1 from by rw [cycl, Polynomial.cyclotomic_one]; rfl] at h1'
    exact key 1 (by norm_num) h1'
  · obtain ⟨j, hj, hjd⟩ := hp.exists_mem_finset_dvd h2
    refine key j ?_ (hp.dvd_of_dvd_pow hjd)
    rintro rfl
    have h6 := hs 6 hj
    have := (isPrimePow_iff_unique_prime_dvd.mp h6).unique ⟨Nat.prime_two, by norm_num⟩
      ⟨Nat.prime_three, by norm_num⟩
    omega

/-- Paper: ADII §10.3, p. 34. The ideal `(t₆)` is open in the Habiro topology:
`(a₆) ⊂ (t₆)`. -/
theorem cycl_six_open : habiroSystem.level 6 ≤ Ideal.span {cycl 6} := by
  refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr ?_))
  rw [a_succ]
  refine Dvd.dvd.mul_left ?_ _
  rw [← neg_sub, dvd_neg]
  exact Polynomial.cyclotomic.dvd_X_pow_sub_one 6 ℤ

end Masullo.ADII.Hab

namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section SweepHelpers

private theorem sw_prod_pow_le {A : Type} [CommRing A] (s t : Finset ℕ) (hst : s ⊆ t)
    (c : ℕ → Ideal A) (a b : ℕ → ℕ) (hab : ∀ j ∈ s, a j ≤ b j) :
    ∏ j ∈ t, c j ^ b j ≤ ∏ j ∈ s, c j ^ a j := by
  rw [← Finset.prod_sdiff hst]
  refine Ideal.mul_le_right.trans ?_
  exact Finset.prod_le_prod
    (fun j hj => (Ideal.pow_le_pow_right (hab j hj) : c j ^ b j ≤ c j ^ a j))

private theorem sw_sup_pow_le {A : Type} [CommRing A] (I J : Ideal A) (s : ℕ) :
    (I ⊔ J) ^ s ≤ I ⊔ J ^ s := by
  induction s with
  | zero => rw [pow_zero, pow_zero]; exact le_sup_right
  | succ s ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left)
      (Ideal.mul_le_left.trans le_sup_left))
      (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

private theorem sw_prod_sup_le {A : Type} [CommRing A] (H : Ideal A) (s : Finset ℕ)
    (c : ℕ → Ideal A) : ∏ j ∈ s, (c j ⊔ H) ≤ (∏ j ∈ s, c j) ⊔ H := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact le_sup_left
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine (Ideal.mul_mono_right ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_) <;>
      first
        | exact le_sup_left
        | exact Ideal.mul_le_left.trans le_sup_right
        | exact Ideal.mul_le_right.trans le_sup_right

private theorem sw_pow_sup_le {A : Type} [CommRing A] (I H : Ideal A) (m : ℕ) :
    (I ⊔ H) ^ m ≤ I ^ m ⊔ H := by
  have := sw_prod_sup_le H (Finset.range m) (fun _ => I)
  simpa only [Finset.prod_const, Finset.card_range] using this

end SweepHelpers

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-! ### The ideals (10.3.1) -/

/-- Paper: ADII §10.3, p. 34. The image of a scalar in the actual fractional algebra `B`. -/
@[expose] def scalar (U : ToricPresentation e R) (s : S) : U.toAmbient.Bf U.J :=
  algebraMap P[e] _ (algebraMap S P[e] s)

/-- Paper: ADII §10.3, p. 34. The ideal `JB`, where `J` is the kernel of the constant
lift and `h` is not adjoined. -/
@[expose] def diagonalIdeal (U : ToricPresentation e R) : Ideal (U.toAmbient.Bf U.J) :=
  U.J.map (algebraMap P[e] _)

/-- Paper: ADII Equation (10.3.1), p. 34. The factor `t_j B + hJB`. -/
@[expose] def cyclotomicFactor (U : ToricPresentation e R) (j : ℕ) :
    Ideal (U.toAmbient.Bf U.J) :=
  Ideal.span {U.scalar (cycl j)} ⊔ Ideal.span {U.scalar h} * U.diagonalIdeal

/-- Paper: ADII Equation (10.3.1), p. 34. For `b ≥ 0` and a finitely supported family
`(e_j)_{j ≥ 2}`, `U_{b,e} = F^b B ∏_{j ≥ 2} (t_j B + hJB)^{e_j}`. Entries of the
family at `j < 2` are ignored. -/
@[expose] def Ube (U : ToricPresentation e R) (b : ℕ) (ex : ℕ →₀ ℕ) :
    Ideal (U.toAmbient.Bf U.J) :=
  U.fractional.F b * ∏ j ∈ ex.support.filter (2 ≤ ·), U.cyclotomicFactor j ^ ex j

/-- Paper: ADII Equation (10.3.1), p. 34. The family `(v(j,n))_{j ≥ 2}`, supported on
`2 ≤ j ≤ n`. -/
@[expose] def vFamily (n : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.Icc 2 n) (fun j => if 2 ≤ j then v j n else 0) (fun j hj => by
    by_cases h2 : 2 ≤ j
    · simp only [h2, ite_true, v_eq] at hj
      refine Finset.mem_Icc.mpr ⟨h2, ?_⟩
      by_contra hlt
      exact hj (Nat.div_eq_of_lt (by omega))
    · simp only [h2, ite_false, ne_eq, not_true_eq_false] at hj)

/-- Paper: ADII Equation (10.3.1), p. 34. `U_n = U_{n,(v(j,n))}`. -/
@[expose] def Un (U : ToricPresentation e R) (n : ℕ) : Ideal (U.toAmbient.Bf U.J) :=
  U.Ube n (vFamily n)

section SweepHelpersF

private theorem sw_mem_F_succ_iff (U : ToricPresentation e R) (r : ℕ)
    (z : U.toAmbient.Bf U.J) :
    z ∈ U.fractional.F r ↔ z * U.scalar h ∈ U.fractional.F (r + 1) := by
  have hc := U.fractional.F_colon_h r
  constructor
  · intro hz
    rw [← hc, Submodule.mem_colon_singleton, smul_eq_mul] at hz
    exact hz
  · intro hz
    rw [← hc, Submodule.mem_colon_singleton, smul_eq_mul]
    exact hz

private theorem sw_F_antitone (U : ToricPresentation e R) : Antitone U.fractional.F :=
  antitone_nat_of_succ_le fun r z hz =>
    (U.sw_mem_F_succ_iff r z).mpr (Ideal.mul_mem_right _ _ hz)

private theorem sw_h_pow_mem_F (U : ToricPresentation e R) (r : ℕ) :
    U.scalar h ^ r ∈ U.fractional.F r := by
  induction r with
  | zero =>
    have hF : U.fractional.F 0 = ⊤ := rfl
    rw [hF]
    exact Submodule.mem_top
  | succ r ih =>
    rw [pow_succ]
    exact (U.sw_mem_F_succ_iff r _).mp ih

end SweepHelpersF

/-- Paper: ADII Equation (10.3.1), p. 34. Explicitly,
`U_n = F^n B ∏_{2 ≤ j ≤ n} (t_j B + hJB)^{⌊n/j⌋}`. -/
theorem Un_eq (U : ToricPresentation e R) (n : ℕ) :
    U.Un n = U.fractional.F n * ∏ j ∈ Finset.Icc 2 n, U.cyclotomicFactor j ^ (n / j) := by
  rw [Un, Ube]
  have hsupp : (vFamily n).support.filter (2 ≤ ·) = Finset.Icc 2 n := by
    ext j
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, vFamily, Finsupp.onFinset_apply,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hne, h2⟩
      simp only [h2, ↓reduceIte, v_eq] at hne
      refine ⟨h2, ?_⟩
      by_contra hlt
      exact hne (Nat.div_eq_of_lt (by omega))
    · rintro ⟨h2, hle⟩
      refine ⟨?_, h2⟩
      simp only [h2, ↓reduceIte, v_eq]
      exact (Nat.div_pos hle (by omega)).ne'
  rw [hsupp]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  simp only [vFamily, Finsupp.onFinset_apply, (Finset.mem_Icc.mp hj).1, ↓reduceIte, v_eq]

/-- Paper: ADII §10.3, p. 34. The ideals `U_n` decrease. -/
theorem Un_antitone (U : ToricPresentation e R) : Antitone U.Un := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [Un_eq, Un_eq]
  refine Ideal.mul_mono (U.sw_F_antitone (Nat.le_succ n)) ?_
  exact sw_prod_pow_le _ _ (Finset.Icc_subset_Icc_right (Nat.le_succ n)) _ _ _
    (fun j _ => Nat.div_le_div_right (Nat.le_succ n))

/-- Paper: ADII §10.3, p. 34. The `U_n` form a cofinal basis of the topology defined by
the ideals `U_{b,e}`: every `U_{b,e}` contains some `U_n`. -/
theorem Un_cofinal (U : ToricPresentation e R) (b : ℕ) (ex : ℕ →₀ ℕ) :
    ∃ n, U.Un n ≤ U.Ube b ex := by
  refine ⟨b + ∑ j ∈ ex.support, j * ex j, ?_⟩
  rw [Un_eq, Ube]
  refine Ideal.mul_mono (U.sw_F_antitone (Nat.le_add_right _ _)) ?_
  have hsum : ∀ j ∈ ex.support, j * ex j ≤ b + ∑ i ∈ ex.support, i * ex i := fun j hj =>
    (Finset.single_le_sum (f := fun i => i * ex i) (fun _ _ => Nat.zero_le _) hj).trans
      (Nat.le_add_left _ _)
  refine sw_prod_pow_le _ _ ?_ _ _ _ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hpos : 0 < ex j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj.1)
    exact Finset.mem_Icc.mpr ⟨hj.2, (Nat.le_mul_of_pos_right j hpos).trans (hsum j hj.1)⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact (Nat.le_div_iff_mul_le (by omega)).mpr ((mul_comm _ _).le.trans (hsum j hj.1))

/-- Paper: ADII §10.3, p. 34. The decreasing system of the ideals `U_n`. -/
@[expose] def USystem (U : ToricPresentation e R) : Masullo.System (U.toAmbient.Bf U.J) :=
  ⟨U.Un, U.Un_antitone⟩

/-- Paper: ADII §10.3, p. 34. On the empty presentation `F^n S = h^n S`, so (10.3.1)
gives exactly `(a_n)`. -/
theorem Un_empty (U : ToricPresentation 0 S) (n : ℕ) :
    U.Un n = Ideal.span {U.scalar (a n)} := by
  sorry

/-! ### Proposition 10.3.1 -/

section SweepHelpersProp

private theorem sw_scalar_d_eq (U : ToricPresentation e R) (n : ℕ) :
    Ideal.span {U.scalar (d n)} =
      ∏ j ∈ Finset.Icc 2 n, Ideal.span {U.scalar (cycl j)} ^ (n / j) := by
  rw [d_eq_prod_cycl]
  simp only [scalar, map_prod, map_pow, v_eq, Ideal.span_singleton_pow,
    Ideal.prod_span_singleton]

open scoped Pointwise in
private theorem sw_G_succ (U : ToricPresentation e R) (n : ℕ) :
    U.fractional.G (n + 1) = Ideal.span {U.scalar (d (n + 1))} * U.fractional.F (n + 1) := by
  have hG : U.fractional.G (n + 1) = U.scalar (d (n + 1)) • U.fractional.F (n + 1) := rfl
  rw [hG]
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [smul_eq_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy
  · refine Ideal.mul_le.mpr fun r hr y hy => ?_
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨z * y, Ideal.mul_mem_left _ z hy, by rw [smul_eq_mul]; ring⟩

private theorem sw_factor_pow_le (U : ToricPresentation e R) (j s m : ℕ) :
    U.cyclotomicFactor j ^ (s * m) ≤
      Ideal.span {U.scalar (cycl j)} ^ m ⊔ Ideal.span {U.scalar h ^ s} := by
  have hstep : U.cyclotomicFactor j ^ s ≤
      Ideal.span {U.scalar (cycl j)} ⊔ Ideal.span {U.scalar h ^ s} := by
    rw [cyclotomicFactor]
    refine (sw_sup_pow_le (Ideal.span {U.scalar (cycl j)})
      (Ideal.span {U.scalar h} * U.diagonalIdeal) s).trans (sup_le_sup_left ?_ _)
    rw [mul_pow, Ideal.span_singleton_pow]
    exact Ideal.mul_le_left
  rw [pow_mul]
  exact (Ideal.pow_right_mono hstep m).trans (sw_pow_sup_le _ _ m)

private theorem sw_rho_scalar (U : ToricPresentation e R) (x : P[e]) :
    U.fractional.rho (algebraMap P[e] _ x) = algebraMap P[e] U.toPresentation.C x := by
  obtain ⟨ε, hε⟩ := U.toPresentation.localRho_factors ⟨e, ⟨AlgEquiv.refl⟩⟩
  have hg := (toCompletion (U.toAmbient.Bf U.J)).commutes x
  have hrho : U.fractional.rho = (U.toPresentation.localRho ⟨e, ⟨AlgEquiv.refl⟩⟩).comp
      (toCompletion (U.toAmbient.Bf U.J)).toRingHom := rfl
  rw [hrho, RingHom.comp_apply]
  refine (congrArg _ hg).trans ?_
  rw [hε, RingHom.comp_apply]
  exact ε.commutes x

private theorem sw_rho_h (U : ToricPresentation e R) : U.fractional.rho (U.scalar h) = 0 := by
  rw [scalar, sw_rho_scalar]
  let P₀ := trunc (CommAlgCat.of P[e] P[e]) 1
  have hzero : algebraMap P[e] P₀ (algebraMap S P[e] h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simpa only [level, pow_one, Algebra.algebraMap_self_apply] using
        (Ideal.mem_span_singleton_self (algebraMap S P[e] h)))
  exact (congrArg U.toPresentation.specialEnvelope.algebraMap.toRingHom hzero).trans
    (map_zero _)

private theorem sw_mul_fraction (U : ToricPresentation e R) (p : Nat.Primes) (x : P[e]) :
    algebraMap P[e] (Localization (U.toAmbient.denoms p)) (algebraMap S P[e] (qInt p.val)) *
        U.toAmbient.fraction p x =
      algebraMap P[e] (Localization (U.toAmbient.denoms p))
        (U.toAmbient.lambda.adams p.val x) := by
  let d : U.toAmbient.denoms p := ⟨algebraMap S P[e] (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ U.toAmbient.denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  exact (congrArg (algebraMap P[e] (Localization (U.toAmbient.denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply (U.toAmbient.lambda.adams p.val x) d)).trans
      (IsLocalization.mk'_spec' _ _ d)

private theorem sw_exists_fraction (U : ToricPresentation e R) (p : Nat.Primes) (x : P[e])
    (hx : x ∈ U.J) :
    ∃ u : U.toAmbient.Bf U.J, U.scalar (qInt p.val) * u =
      algebraMap P[e] _ (U.toAmbient.lambda.adams p.val x) := by
  refine ⟨U.toAmbient.includeFraction U.J p (U.toAmbient.fractionGenerator U.J p x hx 0), ?_⟩
  rw [scalar, ← (U.toAmbient.includeFraction U.J p).commutes,
    ← (U.toAmbient.includeFraction U.J p).commutes, ← map_mul]
  congr 1
  exact Subtype.ext (U.sw_mul_fraction p x)

end SweepHelpersProp

/-- Paper: ADII Proposition 10.3.1 (proof), p. 34. The scalar term in the product gives
`G_n ⊂ U_n`. -/
theorem G_le_Un (U : ToricPresentation e R) (n : ℕ) : U.fractional.G n ≤ U.Un n := by
  have hprod : Ideal.span {U.scalar (d n)} ≤
      ∏ j ∈ Finset.Icc 2 n, U.cyclotomicFactor j ^ (n / j) := by
    rw [sw_scalar_d_eq]
    exact Finset.prod_le_prod (fun j _ =>
      (Ideal.pow_right_mono le_sup_left (n / j) :
        Ideal.span {U.scalar (cycl j)} ^ (n / j) ≤ U.cyclotomicFactor j ^ (n / j)))
  cases n with
  | zero =>
    rw [Un_eq]
    have hF : U.fractional.F 0 = ⊤ := rfl
    rw [hF, Finset.Icc_eq_empty (by omega), Finset.prod_empty, Ideal.one_eq_top, Ideal.mul_top]
    exact le_top
  | succ n =>
    rw [sw_G_succ, Un_eq, mul_comm]
    exact Ideal.mul_mono_right hprod

/-- Paper: ADII Proposition 10.3.1 (proof), p. 34. `U_{ns} ⊂ G_n + hˢB`. -/
theorem Un_mul_le (U : ToricPresentation e R) (n s : ℕ) :
    U.Un (n * s) ≤ U.fractional.G n ⊔ Ideal.span {U.scalar h ^ s} := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [pow_zero, Ideal.span_singleton_one]
    exact le_top.trans le_sup_right
  cases n with
  | zero =>
    have hG : U.fractional.G 0 = ⊤ := rfl
    rw [hG]
    exact le_top.trans le_sup_left
  | succ n =>
    rw [Un_eq, sw_G_succ, sw_scalar_d_eq]
    have h1 : ∏ j ∈ Finset.Icc 2 ((n + 1) * s), U.cyclotomicFactor j ^ ((n + 1) * s / j) ≤
        ∏ j ∈ Finset.Icc 2 (n + 1), U.cyclotomicFactor j ^ (s * ((n + 1) / j)) :=
      sw_prod_pow_le _ _ (Finset.Icc_subset_Icc_right (Nat.le_mul_of_pos_right _ hs)) _ _ _
        (fun j _ => by rw [mul_comm (n + 1) s]; exact Nat.mul_div_le_mul_div_assoc _ _ _)
    have h2 : ∏ j ∈ Finset.Icc 2 (n + 1), U.cyclotomicFactor j ^ (s * ((n + 1) / j)) ≤
        (∏ j ∈ Finset.Icc 2 (n + 1), Ideal.span {U.scalar (cycl j)} ^ ((n + 1) / j)) ⊔
          Ideal.span {U.scalar h ^ s} :=
      (Finset.prod_le_prod (fun j _ => U.sw_factor_pow_le j s ((n + 1) / j))).trans
        (sw_prod_sup_le _ _ _)
    refine (Ideal.mul_mono (U.sw_F_antitone (Nat.le_mul_of_pos_right _ hs))
      (h1.trans h2)).trans ?_
    rw [Ideal.mul_sup, mul_comm]
    exact sup_le_sup_left Ideal.mul_le_right _

/-- Paper: ADII Proposition 10.3.1, p. 34. The filtrations `U_•` and `G_•` give the same
topology modulo `hˢ` for each `s ≥ 1`. -/
theorem Un_G_same_topology (U : ToricPresentation e R) (s : ℕ) (hs : 1 ≤ s) :
    (∀ n, ∃ m, U.Un m ⊔ Ideal.span {U.scalar h ^ s} ≤
        U.fractional.G n ⊔ Ideal.span {U.scalar h ^ s}) ∧
      ∀ n, ∃ m, U.fractional.G m ⊔ Ideal.span {U.scalar h ^ s} ≤
        U.Un n ⊔ Ideal.span {U.scalar h ^ s} := by
  have _hs : 1 ≤ s := hs
  exact ⟨fun n => ⟨n * s, sup_le (U.Un_mul_le n s) le_sup_right⟩,
    fun n => ⟨n, sup_le_sup_right (U.G_le_Un n) _⟩⟩

/-- Paper: ADII Proposition 10.3.1, p. 34. The images of `U_n` and `G_n` at `h = 0`, in
the classical divided power envelope `C`, agree term by term. -/
theorem map_rho_Un (U : ToricPresentation e R) (n : ℕ) :
    (U.Un n).map U.fractional.rho = (U.fractional.G n).map U.fractional.rho := by
  refine le_antisymm ?_ (Ideal.map_mono (U.G_le_Un n))
  have h1 := U.Un_mul_le n 1
  rw [mul_one, pow_one] at h1
  refine (Ideal.map_mono h1).trans ?_
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, U.sw_rho_h,
    Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]

section CyclotomicBaseChange

/-- Paper: ADII Proposition 10.3.1 (proof), p. 34. Only the cyclotomic polynomial of
order `m` vanishes at the chosen primitive root. -/
private theorem evalZeta_cycl_eq_zero_iff (m : ℕ) [NeZero m] {j : ℕ} (hj : 0 < j) :
    evalZeta m (cycl j) = 0 ↔ j = m := by
  rw [evalZeta, cycl, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map,
    Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff_charZero hj]
  exact ⟨fun h => h.unique (zeta_isPrimitiveRoot m), fun h => h.symm ▸ zeta_isPrimitiveRoot m⟩

/-- Paper: ADII Proposition 10.3.1 (proof), p. 34. The parameter `h` is a unit at
a primitive root of order greater than one. -/
private theorem evalZeta_h_unit (m : ℕ) [NeZero m] (hm : 1 < m) :
    IsUnit (evalZeta m h) := by
  rw [h, map_sub, map_one, evalZeta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((zeta_isPrimitiveRoot m).ne_one hm))

variable {P : Type} [CommRing P] [Algebra S P]

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. The Frobenius orbit of `[p]_q`
consists of the cyclotomic polynomials of orders `p^(j+1)`. -/
private theorem orbit_qInt_eq_cycl (L : Ambient P) (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      algebraMap S P (cycl (p.val ^ (j + 1))) := by
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ p.val :=
    (congrFun hφ _).trans (L.adams_q _ p.property.ne_zero)
  rw [← hφ, cycl, Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum]
  simp only [map_pow]
  induction j with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33 and Proposition 10.3.1, p. 34. At a
root whose order is not a prime power, all primewise denominators become units. -/
private theorem denoms_units_at_zeta (L : Ambient P) (m : ℕ) [NeZero m]
    (hnp : ¬ IsPrimePow m) (p : Nat.Primes) :
    letI := (evalZeta m).toAlgebra
    L.denoms p ≤ (IsUnit.submonoid (CyclotomicField m ℚ ⊗[S] P)).comap
      Algebra.TensorProduct.includeRight.toRingHom := by
  let := (evalZeta m).toAlgebra
  let K := CyclotomicField m ℚ
  let i : P →ₐ[S] K ⊗[S] P := Algebra.TensorProduct.includeRight
  let k := algebraMap K (K ⊗[S] P)
  apply sup_le
  · rintro _ ⟨z, hz, rfl⟩
    change IsUnit (i (z : P))
    have hz' : (z : K) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz)
    rw [map_intCast]
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hz').map k
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    change IsUnit (i ((L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))))
    have hne : p.val ^ (j + 1) ≠ m := fun he =>
      hnp ⟨p.val, j + 1, p.property.prime, Nat.succ_pos j, he⟩
    have hu := isUnit_iff_ne_zero.mpr
      ((evalZeta_cycl_eq_zero_iff m (pow_pos p.property.pos (j + 1))).not.mpr hne)
    rw [orbit_qInt_eq_cycl, i.commutes]
    exact hu.map k

open CategoryTheory.Limits in
/-- A map inverting the denominators of every prime extends uniquely across the
coproduct of the actual fractional subalgebras. -/
private theorem extend_fractional (L : Ambient P) (J : Ideal P) {C : Type} [CommRing C]
    (i : P →+* C) (hu : ∀ (p : Nat.Primes) (s : L.denoms p), IsUnit (i s.val)) :
    ∃! f : L.Bf J →+* C, ∀ x, f (algebraMap P _ x) = i x := by
  let := i.toAlgebra
  let ψ (p : Nat.Primes) : Localization (L.denoms p) →ₐ[P] C :=
    { IsLocalization.lift (hu p) with commutes' := fun x => IsLocalization.lift_eq (hu p) x }
  let Φ : L.Bf J ⟶ CommAlgCat.of P C :=
    Sigma.desc fun p => CommAlgCat.ofHom ((ψ p).comp (L.Ef J p).val)
  refine ⟨Φ.hom.toRingHom, Φ.hom.commutes, fun g hg => ?_⟩
  let g' : L.Bf J →ₐ[P] C := { g with commutes' := hg }
  have he : (CommAlgCat.ofHom g' : L.Bf J ⟶ CommAlgCat.of P C) = Φ := by
    refine Sigma.hom_ext (f := fun p : Nat.Primes => CommAlgCat.of P (L.Ef J p))
      _ _ fun p => ?_
    refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (L.denoms p) y.val
    have hy : y * algebraMap P (L.Ef J p) s.val = algebraMap P _ a := Subtype.ext hs
    apply (hu p s).mul_right_cancel
    change g' (L.includeFraction J p y) * algebraMap P C s.val =
      Φ.hom (L.includeFraction J p y) * algebraMap P C s.val
    have eq (f : L.Bf J →ₐ[P] C) :
        f (L.includeFraction J p y) * algebraMap P C s.val = algebraMap P C a := by
      rw [← f.commutes, ← (L.includeFraction J p).commutes, ← map_mul, ← map_mul, hy,
        (L.includeFraction J p).commutes, f.commutes]
    exact (eq g').trans (eq Φ.hom).symm
  exact congrArg (fun f => f.hom.toRingHom) he

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. When the primewise denominators are
units after scalar extension, the fractional algebra becomes the ambient algebra,
compatibly with the map from `P`. -/
private theorem fractional_tensor_equiv (L : Ambient P) (J : Ideal P)
    (K : Type) [CommRing K] [Algebra S K]
    (hu : ∀ (p : Nat.Primes) (s : L.denoms p), IsUnit ((1 : K) ⊗ₜ[S] s.val)) :
    letI : Algebra S (L.Bf J) := ((algebraMap P (L.Bf J)).comp (algebraMap S P)).toAlgebra
    ∃ φ : K ⊗[S] L.Bf J ≃ₐ[K] K ⊗[S] P,
      ∀ x : P, φ (1 ⊗ₜ algebraMap P _ x) = 1 ⊗ₜ x := by
  let : Algebra S (L.Bf J) := ((algebraMap P (L.Bf J)).comp (algebraMap S P)).toAlgebra
  let i : P →ₐ[S] K ⊗[S] P := Algebra.TensorProduct.includeRight
  let j : P →ₐ[S] L.Bf J := { algebraMap P (L.Bf J) with commutes' := fun _ => rfl }
  obtain ⟨l, hl⟩ := (extend_fractional L J i.toRingHom hu).exists
  let l' : L.Bf J →ₐ[S] K ⊗[S] P :=
    { l with commutes' := fun s => (hl (algebraMap S P s)).trans (i.commutes s) }
  let f := AlgHom.liftEquiv S K (L.Bf J) (K ⊗[S] P) l'
  let g := Algebra.TensorProduct.map (AlgHom.id K K) j
  have hf (x : P) : f (1 ⊗ₜ j x) = 1 ⊗ₜ x :=
    (AlgHom.liftEquiv_tmul l' 1 (j x)).trans ((one_smul K _).trans (hl x))
  have hfg : f.comp g = AlgHom.id K (K ⊗[S] P) :=
    Algebra.TensorProduct.ext_ring (AlgHom.ext hf)
  have hgf : g.comp f = AlgHom.id K (K ⊗[S] L.Bf J) := by
    apply Algebra.TensorProduct.ext_ring
    let r : L.Bf J →ₐ[S] K ⊗[S] L.Bf J := Algebra.TensorProduct.includeRight
    have unique := extend_fractional L J (g.toRingHom.comp i.toRingHom)
      (fun p s => (hu p s).map g)
    have eq : (g.comp f).toRingHom.comp r.toRingHom = r.toRingHom :=
      unique.unique (fun x => congrArg g (hf x)) (fun _ => rfl)
    exact AlgHom.ext (RingHom.congr_fun eq)
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf⟩

/-- Paper: ADII Proposition 10.3.1 (proof), p. 34. At the cyclotomic point the
filtration factor is the unit ideal. The order-`m` factor gives the diagonal
and all other factors are units. -/
private theorem map_Un_at_zeta (U : ToricPresentation e R) (m : ℕ) [NeZero m] (hm : 1 < m)
    {C : Type} [CommRing C] (k : CyclotomicField m ℚ →+* C) (f : U.toAmbient.Bf U.J →+* C)
    (hf : ∀ s, f (U.scalar s) = k (evalZeta m s)) (n : ℕ) :
    (U.Un n).map f = U.diagonalIdeal.map f ^ (n / m) := by
  have hh : IsUnit (f (U.scalar h)) := (hf h).symm ▸ (evalZeta_h_unit m hm).map k
  have hF : (U.fractional.F n).map f = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f (h_pow_mem_F U.fractional n))
      ((map_pow f (U.scalar h) n).symm ▸ hh.pow n)
  have hother (j : ℕ) (hj : j ∈ Finset.Icc 2 n) (hne : j ≠ m) :
      (U.cyclotomicFactor j).map f = ⊤ := by
    have hj' : 0 < j := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hj).1
    have hu := isUnit_iff_ne_zero.mpr ((evalZeta_cycl_eq_zero_iff m hj').not.mpr hne)
    rw [cyclotomicFactor, Ideal.map_sup, Ideal.map_span, Set.image_singleton, hf,
      Ideal.span_singleton_eq_top.mpr (hu.map k), top_sup_eq]
  have hsame : (U.cyclotomicFactor m).map f = U.diagonalIdeal.map f := by
    have hz := (evalZeta_cycl_eq_zero_iff m (NeZero.pos m)).mpr rfl
    rw [cyclotomicFactor, Ideal.map_sup, Ideal.map_span, Set.image_singleton, hf, hz, map_zero,
      Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq, Ideal.map_mul, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_eq_top.mpr hh, Ideal.top_mul]
  rw [Un_eq, Ideal.map_mul, hF, Ideal.top_mul]
  change Ideal.mapHom f (∏ j ∈ Finset.Icc 2 n, U.cyclotomicFactor j ^ (n / j)) = _
  rw [map_prod, Finset.prod_eq_single m]
  · rw [Ideal.mapHom_apply, Ideal.map_pow, hsame]
  · intro j hj hne
    rw [Ideal.mapHom_apply, Ideal.map_pow, hother j hj hne, ← Ideal.one_eq_top, one_pow]
  · -- If `n < m` the product has no order-`m` factor and the exponent is zero.
    intro hnot
    have hlt : n < m := lt_of_not_ge fun hle => hnot (Finset.mem_Icc.mpr ⟨hm, hle⟩)
    rw [Nat.div_eq_of_lt hlt, pow_zero, map_one]

end CyclotomicBaseChange

/-- Paper: ADII Proposition 10.3.1, p. 34. At a root of unity of order `m > 1` which is
not a prime power, `(B/U_n) ⊗_S k_m = P_{k_m}/(J P_{k_m})^{⌊n/m⌋}`, with
`k_m = ℚ(ζ_m)` and `P_{k_m} = P ⊗_S k_m`, compatibly with the maps from `P`. The
case `⌊n/m⌋ = 0` uses the convention `J⁰ = P_{k_m}`. -/
theorem Un_baseChange (U : ToricPresentation e R) (m : ℕ) [NeZero m] (hm : 1 < m)
    (hnp : ¬ IsPrimePow m) (n : ℕ) :
    letI := (evalZeta m).toAlgebra
    letI : Algebra S (U.toAmbient.Bf U.J) :=
      ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
    let K := CyclotomicField m ℚ
    let Jk : Ideal (K ⊗[S] P[e]) := U.J.map Algebra.TensorProduct.includeRight.toRingHom
    ∃ φ : K ⊗[S] (U.toAmbient.Bf U.J ⧸ U.Un n) ≃ₐ[K] (K ⊗[S] P[e]) ⧸ Jk ^ (n / m),
      ∀ x : P[e], φ (1 ⊗ₜ Ideal.Quotient.mk _ (algebraMap P[e] _ x)) =
        Ideal.Quotient.mk _ (1 ⊗ₜ x) := by
  let := (evalZeta m).toAlgebra
  let : Algebra S (U.toAmbient.Bf U.J) :=
    ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
  let K := CyclotomicField m ℚ
  let Jk : Ideal (K ⊗[S] P[e]) := U.J.map Algebra.TensorProduct.includeRight.toRingHom
  obtain ⟨φ, hφ⟩ := fractional_tensor_equiv U.toAmbient U.J K
    (fun p s => denoms_units_at_zeta U.toAmbient m hnp p s.property)
  let i : U.toAmbient.Bf U.J →ₐ[S] K ⊗[S] U.toAmbient.Bf U.J := Algebra.TensorProduct.includeRight
  let f := φ.toRingEquiv.toRingHom.comp i.toRingHom
  have hf (s : S) : f (U.scalar s) = algebraMap K (K ⊗[S] P[e]) (evalZeta m s) :=
    (hφ (algebraMap S P[e] s)).trans (Algebra.TensorProduct.tmul_one_eq_one_tmul s).symm
  have hJ : U.diagonalIdeal.map f = Jk := by
    rw [diagonalIdeal, Ideal.map_map]
    exact congrArg (fun g : P[e] →+* K ⊗[S] P[e] => U.J.map g) (RingHom.ext hφ)
  have hI : Jk ^ (n / m) = ((U.Un n).map i.toRingHom).map φ.toRingEquiv.toRingHom := by
    rw [Ideal.map_map, U.map_Un_at_zeta m hm _ f hf n, hJ]
  let t := Algebra.TensorProduct.tensorQuotientEquiv (R := S) K (U.toAmbient.Bf U.J) K (U.Un n)
  refine ⟨t.trans (Ideal.quotientEquivAlg _ _ φ hI), fun x => ?_⟩
  exact congrArg (Ideal.Quotient.mk (Jk ^ (n / m))) (hφ x)

/-! ### The exact image on the special fibre -/

/-- Paper: ADII §10.3, p. 34. The ideal `U_{⌈n/3⌉} ∩ ρ⁻¹(n! Ī^{[n]})`. -/
@[expose] def UcapH (U : ToricPresentation e R) (n : ℕ) : Ideal (U.toAmbient.Bf U.J) :=
  U.Un (n ⌈/⌉ 3) ⊓ ((pdSystem (R := U.toPresentation.C)
    U.toPresentation.specialEnvelope.object.dividedPowers).level n).comap U.fractional.rho

/-- Paper: ADII §10.3, p. 34. `U_n` lies in the intersection, by Proposition 10.3.1 and
Theorem 3.3.2. -/
theorem Un_le_UcapH (U : ToricPresentation e R) (n : ℕ) : U.Un n ≤ U.UcapH n := by
  have hH : U.fractional.H n ≤ ((pdSystem (R := U.toPresentation.C)
      U.toPresentation.specialEnvelope.object.dividedPowers).level n).comap U.fractional.rho := by
    intro x hx
    have hmem : U.fractional.rho x ∈ U.fractional.rho '' (U.fractional.H n : Set _) :=
      ⟨x, hx, rfl⟩
    rw [U.fractional.rho_image_H] at hmem
    exact hmem
  rw [UcapH]
  refine le_inf (U.Un_antitone ?_) (Ideal.map_le_iff_le_comap.mp ?_)
  · rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  · exact (U.map_rho_Un n).le.trans
      (Ideal.map_le_iff_le_comap.mpr ((U.fractional.G_le_H n).trans hH))

/-- Paper: ADII §10.3, p. 34. The intersection contains `H_n`. -/
theorem H_le_UcapH (U : ToricPresentation e R) (n : ℕ) : U.fractional.H n ≤ U.UcapH n := by
  rw [UcapH]
  refine le_inf ((U.fractional.H_le_G n).trans (U.G_le_Un _)) ?_
  intro x hx
  have hmem : U.fractional.rho x ∈ U.fractional.rho '' (U.fractional.H n : Set _) :=
    ⟨x, hx, rfl⟩
  rw [U.fractional.rho_image_H] at hmem
  exact hmem

/-- Paper: ADII §10.3, p. 34. The intersection has the exact image `n! Ī^{[n]}`. -/
theorem map_rho_UcapH (U : ToricPresentation e R) (n : ℕ) :
    (U.UcapH n).map U.fractional.rho = (pdSystem (R := U.toPresentation.C)
      U.toPresentation.specialEnvelope.object.dividedPowers).level n := by
  refine le_antisymm ?_ ?_
  · rw [UcapH]
    exact Ideal.map_le_iff_le_comap.mpr inf_le_right
  · intro y hy
    have hmem : y ∈ U.fractional.rho '' (U.fractional.H n : Set _) := by
      rw [U.fractional.rho_image_H]
      exact hy
    obtain ⟨x, hx, rfl⟩ := hmem
    exact Ideal.mem_map_of_mem _ (U.H_le_UcapH n hx)

/-! ### The unweighted proposal -/

/-- Paper: ADII §10.3, p. 34. The unweighted proposal
`F^n B ∏_{j ∣ n, j prime power} (t_j B + JB)^{v(j,n)}`. -/
@[expose] def unweighted (U : ToricPresentation e R) (n : ℕ) : Ideal (U.toAmbient.Bf U.J) :=
  U.fractional.F n * ∏ j ∈ (Finset.Icc 2 n).filter (fun j => j ∣ n ∧ IsPrimePow j),
    (Ideal.span {U.scalar (cycl j)} ⊔ U.diagonalIdeal) ^ v j n

/-- Paper: ADII §10.3, p. 34. For `S[T] → S`, `T ↦ 0`, the fraction `u = T²/(q+1)`
exists in `B` and belongs to `F²B`. -/
theorem unweighted_fraction (U : ToricPresentation 1 S)
    (hU : U.ε = MvPolynomial.aeval (fun _ => 0)) :
    ∃ u ∈ U.fractional.F 2,
      U.scalar (Polynomial.X + 1) * u = algebraMap P[1] _ (MvPolynomial.X 0 ^ 2) := by
  sorry

/-- Paper: ADII §10.3, p. 34. For `S[T] → S`, `T ↦ 0`, the image of `Tu` in the
classical divided power algebra is `T·T^{[2]} = 3T^{[3]}`. -/
theorem rho_T_mul_fraction (U : ToricPresentation 1 S)
    (hU : U.ε = MvPolynomial.aeval (fun _ => 0)) (u : U.toAmbient.Bf U.J)
    (hu : U.scalar (Polynomial.X + 1) * u = algebraMap P[1] _ (MvPolynomial.X 0 ^ 2)) :
    U.fractional.rho (algebraMap P[1] _ (MvPolynomial.X 0) * u) =
      (3 : ℕ) • (show U.toPresentation.C from
        U.toPresentation.specialEnvelope.object.dividedPowers.dpow 3
          (U.fractional.rho (algebraMap P[1] _ (MvPolynomial.X 0)))) := by
  sorry

/-- Paper: ADII §10.3, p. 34. Failure of the unweighted proposal on the special fibre: for
`S[T] → S`, `T ↦ 0`, at `n = 2` the unweighted ideal contains `Tu`, whose image
`3T^{[3]}` does not belong to `2 Ī^{[2]}`. -/
theorem unweighted_fails (U : ToricPresentation 1 S)
    (hU : U.ε = MvPolynomial.aeval (fun _ => 0)) (u : U.toAmbient.Bf U.J)
    (hu : U.scalar (Polynomial.X + 1) * u = algebraMap P[1] _ (MvPolynomial.X 0 ^ 2)) :
    algebraMap P[1] _ (MvPolynomial.X 0) * u ∈ U.unweighted 2 ∧
      U.fractional.rho (algebraMap P[1] _ (MvPolynomial.X 0) * u) ∉
        (pdSystem (R := U.toPresentation.C)
          U.toPresentation.specialEnvelope.object.dividedPowers).level 2 := by
  sorry

/-- Paper: ADII §10.3, p. 34. Non-vacuity witness: the presentation `S[T] → S`,
`T ↦ 0`, exists. -/
theorem exists_line_at_zero :
    ∃ U : ToricPresentation 1 S, U.ε = MvPolynomial.aeval (fun _ => 0) :=
  ToricPresentation.exists_of_eval inferInstance _
    (fun s => ⟨MvPolynomial.C s, by simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]⟩)

end Masullo.ADII.ToricPresentation

namespace Masullo.ADII.Hab

open CategoryTheory _root_.Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Example 10.3.1 -/

section SweepHelpersLimit

private theorem sw_isUnit_of {A : Type} [CommRing A] (F : Masullo.System A) (x : A)
    (hx : ∀ n, IsUnit (Ideal.Quotient.mk (F.level n) x)) : IsUnit (F.of x) := by
  choose u hu using hx
  have hmem : (fun n => ((u n)⁻¹ : (A ⧸ F.level n)ˣ).val) ∈ F.limit := by
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    have h1 : F.step n (u (n + 1)).val = (u n).val := by
      rw [hu, hu, Masullo.System.step, Ideal.Quotient.factor_mk]
    have h2 : Units.map (F.step n).toMonoidHom (u (n + 1)) = u n := Units.ext h1
    rw [← h2]
    rfl
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext (funext fun n => ?_)⟩
  have hval : (F.of x).val n = (u n).val := (hu n).symm
  exact (congrArg (· * ((u n)⁻¹ : (A ⧸ F.level n)ˣ).val) hval).trans (Units.mul_inv _)

end SweepHelpersLimit

local notation "Z½" => Localization.Away (2 : ℤ)

/-- Paper: ADII Example 10.3.1, p. 35. The ring `ℤ[1/2]` is smooth over `ℤ`. -/
theorem half_smooth : smoothRings (CommRingCat.of Z½) := by
  have h : Algebra.Smooth ℤ Z½ := Algebra.Smooth.of_isLocalization_Away (2 : ℤ)
  unfold smoothRings
  convert h
  exact Subsingleton.elim _ _

/-- Paper: ADII Example 10.3.1, p. 35. The smooth algebra `A = ℤ[1/2]`. -/
@[expose] def half : SmoothZ := ⟨CommRingCat.of Z½, half_smooth⟩

/-- Paper: ADII Example 10.3.1, p. 35. The constant lift `P → S ⊗_ℤ A` with the
generators `2, 1/2` of `A = ℤ[1/2]`, whose variables are `T = X₀` and `Z = X₁`. -/
@[expose] def IsHalfPresentation (U : ToricPresentation 2 (S ⊗[ℤ] half.obj)) : Prop :=
  U.ε (MvPolynomial.X 0) = 1 ⊗ₜ (2 : half.obj) ∧
    ∃ z : half.obj, 2 * z = 1 ∧ U.ε (MvPolynomial.X 1) = 1 ⊗ₜ z

section SweepHelpersHalf

private theorem sw_half_fractions {e : ℕ} (U : ToricPresentation e (S ⊗[ℤ] half.obj))
    (i j : Fin e) (hT : U.ε (MvPolynomial.X i) = 1 ⊗ₜ (2 : half.obj)) (z : half.obj)
    (hz : 2 * z = 1) (hZ : U.ε (MvPolynomial.X j) = 1 ⊗ₜ z) :
    ∃ u w : U.toAmbient.Bf U.J,
      U.scalar (Polynomial.X + 1) * u =
        algebraMap P[e] _ (MvPolynomial.X i ^ 2 - 2) ∧
      U.scalar (Polynomial.X + 1) * w =
        algebraMap P[e] _ (2 * MvPolynomial.X j ^ 2 - 1) := by
  have h12 : (1 : S) ⊗ₜ[ℤ] (2 : half.obj) = (2 : S ⊗[ℤ] half.obj) := by
    have h := map_ofNat (Algebra.TensorProduct.includeRight (R := ℤ) (A := S) (B := half.obj)) 2
    rwa [Algebra.TensorProduct.includeRight_apply] at h
  have hJ1 : (MvPolynomial.X i - 2 : P[e]) ∈ U.J := by
    refine RingHom.mem_ker.mpr ?_
    show U.ε (MvPolynomial.X i - 2) = 0
    rw [map_sub, hT, map_ofNat, h12, sub_self]
  have hJ3 : (2 * MvPolynomial.X j - 1 : P[e]) ∈ U.J := by
    refine RingHom.mem_ker.mpr ?_
    show U.ε (2 * MvPolynomial.X j - 1) = 0
    rw [map_sub, map_mul, map_ofNat, hZ, ← h12, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      hz, map_one, Algebra.TensorProduct.one_def, sub_self]
  obtain ⟨p, hp⟩ : ∃ p : Nat.Primes, p.val = 2 := ⟨⟨2, Nat.prime_two⟩, rfl⟩
  have hq : qInt p.val = Polynomial.X + 1 := by
    rw [hp, qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      add_comm]
  have ha1 : U.toAmbient.lambda.adams p.val (1 : P[e]) = 1 :=
    U.toAmbient.special.adams_apply_one p.property.ne_zero
  have ha2 : U.toAmbient.lambda.adams p.val (2 : P[e]) = 2 := by
    have hsm := map_nsmul (U.toAmbient.lambda.adams p.val) 2 (1 : P[e])
    rw [ha1] at hsm
    simpa only [nsmul_eq_mul, Nat.cast_ofNat, mul_one] using hsm
  have hA1 : U.toAmbient.lambda.adams p.val (MvPolynomial.X i - 2 : P[e]) =
      MvPolynomial.X i ^ 2 - 2 := by
    rw [map_sub, U.toric p i, ha2, hp]
  have hA3 : U.toAmbient.lambda.adams p.val (2 * MvPolynomial.X j - 1 : P[e]) =
      2 * MvPolynomial.X j ^ 2 - 1 := by
    rw [map_sub, ha1, U.toAmbient.special.adams_mul, ha2, U.toric p j, hp]
  obtain ⟨u, hu⟩ := U.sw_exists_fraction p _ hJ1
  obtain ⟨w, hw⟩ := U.sw_exists_fraction p _ hJ3
  refine ⟨u, w, ?_, ?_⟩
  · rw [← hq, hu, hA1]
  · rw [← hq, hw, hA3]

private theorem sw_half_isUnit_quotient {e : ℕ} (U : ToricPresentation e (S ⊗[ℤ] half.obj))
    (i j : Fin e) (hT : U.ε (MvPolynomial.X i) = 1 ⊗ₜ (2 : half.obj)) (z : half.obj)
    (hz : 2 * z = 1) (hZ : U.ε (MvPolynomial.X j) = 1 ⊗ₜ z) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk (U.Un n) (U.scalar (cycl 2))) := by
  obtain ⟨u, w, hu, hw⟩ := sw_half_fractions U i j hT z hz hZ
  have hc2 : cycl 2 = Polynomial.X + 1 := Polynomial.cyclotomic_two ℤ
  rw [hc2]
  obtain ⟨t, ht⟩ : ∃ t, t = U.scalar (Polynomial.X + 1) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = U.scalar h := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : U.toAmbient.Bf U.J, T = algebraMap P[e] _ (MvPolynomial.X i) :=
    ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : U.toAmbient.Bf U.J, Z = algebraMap P[e] _ (MvPolynomial.X j) :=
    ⟨_, rfl⟩
  have hu' : t * u = T ^ 2 - 2 := by rw [ht, hTd, hu, map_sub, map_pow, map_ofNat]
  have hw' : t * w = 2 * Z ^ 2 - 1 := by
    rw [ht, hZd, hw, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have h2 : t - η = 2 := by
    have hS : (Polynomial.X + 1 : S) - h = 2 := by rw [h]; ring
    rw [ht, hη, ToricPresentation.scalar, ToricPresentation.scalar, ← map_sub, ← map_sub, hS,
      map_ofNat, map_ofNat]
  have h12 : (1 : S) ⊗ₜ[ℤ] (2 : half.obj) = (2 : S ⊗[ℤ] half.obj) := by
    have h := map_ofNat (Algebra.TensorProduct.includeRight (R := ℤ) (A := S) (B := half.obj)) 2
    rwa [Algebra.TensorProduct.includeRight_apply] at h
  have hJ1 : (MvPolynomial.X i - 2 : P[e]) ∈ U.J := by
    refine RingHom.mem_ker.mpr ?_
    show U.ε (MvPolynomial.X i - 2) = 0
    rw [map_sub, hT, map_ofNat, h12, sub_self]
  have hJ2 : (MvPolynomial.X i * MvPolynomial.X j - 1 : P[e]) ∈ U.J := by
    refine RingHom.mem_ker.mpr ?_
    show U.ε (MvPolynomial.X i * MvPolynomial.X j - 1) = 0
    rw [map_sub, map_mul, hT, hZ, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hz, map_one,
      Algebra.TensorProduct.one_def, sub_self]
  have hti : IsCoprime (Ideal.span {t}) (Ideal.span {η}) := by
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨t * (Z ^ 2 - w), Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t),
      η * (-Z ^ 2), Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self η), ?_⟩
    linear_combination (Z ^ 2) * h2 - hw'
  have htJ : IsCoprime (Ideal.span {t}) U.diagonalIdeal := by
    rw [Ideal.isCoprime_iff_exists]
    have m1 : algebraMap P[e] (U.toAmbient.Bf U.J) (MvPolynomial.X i - 2) ∈ U.diagonalIdeal :=
      Ideal.mem_map_of_mem _ hJ1
    have m2 : algebraMap P[e] (U.toAmbient.Bf U.J) (MvPolynomial.X i * MvPolynomial.X j - 1) ∈
        U.diagonalIdeal := Ideal.mem_map_of_mem _ hJ2
    rw [map_sub, map_ofNat, ← hTd] at m1
    rw [map_sub, map_mul, map_one, ← hTd, ← hZd] at m2
    refine ⟨t * (u * Z), Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t),
      (T - 2) * (-(T + 1) * Z) + (T * Z - 1) * (-1),
      Ideal.add_mem _ (Ideal.mul_mem_right _ _ m1) (Ideal.mul_mem_right _ _ m2), ?_⟩
    linear_combination Z * hu'
  have hF : IsCoprime (Ideal.span {t}) (U.fractional.F n) := by
    have hpow : IsCoprime (Ideal.span {t}) (Ideal.span {η} ^ n) := hti.pow_right
    rw [Ideal.isCoprime_iff_sup_eq] at hpow ⊢
    refine top_le_iff.mp (hpow.symm.le.trans (sup_le_sup_left ?_ _))
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, hη]
    exact U.sw_h_pow_mem_F n
  have hc : ∀ j, IsCoprime (Ideal.span {t}) (U.cyclotomicFactor j) := by
    intro j
    have hmul : IsCoprime (Ideal.span {t}) (Ideal.span {η} * U.diagonalIdeal) :=
      hti.mul_right htJ
    rw [Ideal.isCoprime_iff_sup_eq] at hmul ⊢
    refine top_le_iff.mp (hmul.symm.le.trans (sup_le_sup_left ?_ _))
    rw [ToricPresentation.cyclotomicFactor, ← hη]
    exact le_sup_right
  have hUn : IsCoprime (Ideal.span {t}) (U.Un n) := by
    rw [U.Un_eq]
    exact hF.mul_right (IsCoprime.prod_right fun j _ => (hc j).pow_right)
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.mp hUn
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (U.Un n) c) ?_
  rw [← ht, ← map_mul, ← map_one (Ideal.Quotient.mk (U.Un n)), Ideal.Quotient.eq]
  have hneg : t * c - 1 = -j := by linear_combination hij
  rw [hneg]
  exact (U.Un n).neg_mem hj

end SweepHelpersHalf

/-- Paper: ADII Example 10.3.1, p. 35. Non-vacuity witness: such a presentation exists. -/
theorem exists_halfPresentation : ∃ U : ToricPresentation 2 (S ⊗[ℤ] half.obj), IsHalfPresentation U := by
  let _ : Algebra.Smooth ℤ half.obj := half.property
  let z : half.obj := (IsLocalization.Away.invSelf (2 : ℤ) : Z½)
  have hz : (2 : half.obj) * z = 1 := by
    have h2 : algebraMap ℤ Z½ 2 * IsLocalization.Away.invSelf (2 : ℤ) = 1 :=
      IsLocalization.Away.mul_invSelf (2 : ℤ)
    rw [map_ofNat] at h2
    exact h2
  let ε := MvPolynomial.aeval (R := S)
    (![(1 : S) ⊗ₜ[ℤ] (2 : half.obj), (1 : S) ⊗ₜ[ℤ] z] : Fin 2 → S ⊗[ℤ] half.obj)
  have hε0 : ε (MvPolynomial.X 0) = (1 : S) ⊗ₜ[ℤ] (2 : half.obj) := by
    simp only [ε, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  have hε1 : ε (MvPolynomial.X 1) = (1 : S) ⊗ₜ[ℤ] z := by
    simp only [ε, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsurj : ∀ y : Z½, ∃ (n : ℤ) (k : ℕ), y * (2 : Z½) ^ k = (n : Z½) := by
    intro y
    obtain ⟨⟨n, ⟨_, k, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (2 : ℤ)) y
    exact ⟨n, k, by simpa only [map_pow, map_ofNat, eq_intCast] using hy⟩
  have hr (x : half.obj) : (1 : S) ⊗ₜ[ℤ] x ∈ ε.range := by
    obtain ⟨n, k, h1⟩ := hsurj x
    have h1' : x * (2 : half.obj) ^ k = (n : half.obj) := h1
    have hxe : x = n • z ^ k := by
      calc x = x * ((2 : half.obj) * z) ^ k := by rw [hz, one_pow, mul_one]
        _ = (x * 2 ^ k) * z ^ k := by rw [mul_pow, mul_assoc]
        _ = n • z ^ k := by rw [h1', zsmul_eq_mul]
    have heq : ε (n • MvPolynomial.X 1 ^ k) = (1 : S) ⊗ₜ[ℤ] x := by
      rw [map_zsmul, map_pow, hε1, Algebra.TensorProduct.tmul_pow, one_pow, hxe]
      exact (TensorProduct.tmul_smul n (1 : S) (z ^ k)).symm
    exact ⟨_, heq⟩
  have hε : Function.Surjective ε := by
    intro y
    show y ∈ ε.range
    induction y using TensorProduct.inductionOn with
    | tmul p x =>
      have hx : p ⊗ₜ[ℤ] x = algebraMap S (S ⊗[ℤ] half.obj) p * (1 ⊗ₜ[ℤ] x) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, Algebra.algebraMap_self_apply]
      exact hx.symm ▸ ε.range.mul_mem (ε.range.algebraMap_mem p) (hr x)
    | add y w hy hw => exact ε.range.add_mem hy hw
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval (inferInstance : Algebra.Smooth S _) ε hε
  exact ⟨U, (DFunLike.congr_fun hU _).trans hε0, z, hz, (DFunLike.congr_fun hU _).trans hε1⟩

/-- Paper: ADII Example 10.3.1, p. 35. The primewise fractions give
`T² − 2 = (q+1)u` and `2Z² − 1 = (q+1)w` in `B`. -/
theorem half_fractions {U : ToricPresentation 2 (S ⊗[ℤ] half.obj)} (hU : IsHalfPresentation U) :
    ∃ u w : U.toAmbient.Bf U.J,
      U.scalar (Polynomial.X + 1) * u =
        algebraMap P[2] _ (MvPolynomial.X 0 ^ 2 - 2) ∧
      U.scalar (Polynomial.X + 1) * w =
        algebraMap P[2] _ (2 * MvPolynomial.X 1 ^ 2 - 1) := by
  obtain ⟨hT, z, hz, hZ⟩ := hU
  exact sw_half_fractions U 0 1 hT z hz hZ

/-- Paper: ADII Example 10.3.1, p. 35. All factors of (10.3.1) become the unit ideal
modulo `t₂ = q + 1`, so `t₂` is invertible in every `B/U_n`. -/
theorem half_isUnit_quotient {U : ToricPresentation 2 (S ⊗[ℤ] half.obj)} (hU : IsHalfPresentation U)
    (n : ℕ) : IsUnit (Ideal.Quotient.mk (U.Un n) (U.scalar (cycl 2))) := by
  obtain ⟨hT, z, hz, hZ⟩ := hU
  exact sw_half_isUnit_quotient U 0 1 hT z hz hZ n

/-- Paper: ADII Example 10.3.1, p. 35. `t₂` is invertible in the inverse limit
`lim_n B/U_n`. -/
theorem half_isUnit_limit {U : ToricPresentation 2 (S ⊗[ℤ] half.obj)} (hU : IsHalfPresentation U) :
    IsUnit (U.USystem.of (U.scalar (cycl 2))) :=
  sw_isUnit_of U.USystem _ (fun n => half_isUnit_quotient hU n)

/-- Paper: ADII Example 10.3.1, p. 35. The generating sets of `ℤ[1/2]` containing both labels
`2` and `1/2` are cofinal: every finite generating set is contained in one. In particular
such generating sets exist, witnessing the joint hypotheses of `half_isUnit_nerve`. -/
theorem half_generatingSets_cofinal (V₀ : generatingSets half.obj) :
    ∃ V : generatingSets half.obj, V₀.val ⊆ V.val ∧ (2 : half.obj) ∈ V.val ∧
      ∃ z ∈ V.val, (2 : half.obj) * z = 1 := by
  classical
  let z : half.obj := (IsLocalization.Away.invSelf (2 : ℤ) : Z½)
  have hz : (2 : half.obj) * z = 1 := by
    have h2 : algebraMap ℤ Z½ 2 * IsLocalization.Away.invSelf (2 : ℤ) = 1 :=
      IsLocalization.Away.mul_invSelf (2 : ℤ)
    rw [map_ofNat] at h2
    exact h2
  have h0 : Algebra.adjoin ℤ ((V₀.val : Finset half.obj) : Set half.obj) = ⊤ := V₀.property
  refine ⟨⟨insert 2 (insert z V₀.val), ?_⟩,
    fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
    Finset.mem_insert_self _ _, z, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hz⟩
  refine top_le_iff.mp (h0.symm.le.trans (Algebra.adjoin_mono ?_))
  intro x hx
  exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_coe.mp hx)))

/-- Paper: ADII Example 10.3.1, p. 35. The generating sets containing both labels `2` and
`1/2` are cofinal, and in every simplicial degree of such a generating set `t₂` is
invertible in `lim_n B/U_n`. This is the input for the vanishing of the derived
fibre at `−1`. -/
theorem half_isUnit_nerve (V : generatingSets half.obj) (h2 : (2 : half.obj) ∈ V.val)
    (hhalf : ∃ z ∈ V.val, (2 : half.obj) * z = 1) (a : ℕ) :
    IsUnit (((stage half V).blocks a).USystem.of (((stage half V).blocks a).scalar (cycl 2))) := by
  sorry

end Masullo.ADII.Hab

/-! ### The `U`-completed nerve of Example 10.3.1 -/

namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section UEnvelope

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-- Paper: ADII §10.3, p. 34. Since `a_r ∈ G_r ⊂ U_r`, the scalar `a_r` lies in `U_r`. -/
theorem a_mem_Un (U : ToricPresentation e R) (r : ℕ) : U.scalar (a r) ∈ U.Un r :=
  U.G_le_Un r (a_mem_G U.fractional r)

/-- Paper: ADII §10.3, p. 34 and Example 10.3.1, p. 35. The maps `S/(a_r) → B/U_r` on
compatible residues, making `lim_n B/U_n` an `ℋ`-algebra. -/
@[expose] def toULimit (U : ToricPresentation e R) : Habiro →+* U.USystem.limit :=
  habiroSystem.map U.USystem ((algebraMap P[e] _).comp (algebraMap S P[e])) id monotone_id
    (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (U.a_mem_Un r)))

/-- Paper: ADII Example 10.3.1, p. 35. The `U`-completion `lim_n B/U_n` as an `ℋ`-algebra. -/
@[expose] def UEnvelope (U : ToricPresentation e R) : CommAlgCat.{0} Habiro :=
  letI := U.toULimit.toAlgebra
  CommAlgCat.of Habiro U.USystem.limit

/-! ### Ring maps out of the actual fractional algebra -/

open CategoryTheory.Limits in
private theorem sw_Bf_ringHom_ext (U : ToricPresentation e R) {B : Type} [CommRing B]
    (f g : U.toAmbient.Bf U.J →+* B)
    (hfg : ∀ (p : Nat.Primes) (x : U.toAmbient.Ef U.J p),
      f (U.toAmbient.includeFraction U.J p x) = g (U.toAmbient.includeFraction U.J p x)) :
    f = g := by
  let : Algebra P[e] B := (f.comp (algebraMap P[e] (U.toAmbient.Bf U.J))).toAlgebra
  have hcoeff : ∀ x : P[e], g (algebraMap P[e] (U.toAmbient.Bf U.J) x) =
      f (algebraMap P[e] (U.toAmbient.Bf U.J) x) := by
    intro x
    rw [← (U.toAmbient.includeFraction U.J ⟨2, Nat.prime_two⟩).commutes x]
    exact (hfg _ _).symm
  let f' : U.toAmbient.Bf U.J →ₐ[P[e]] B := { f with commutes' := fun _ => rfl }
  let g' : U.toAmbient.Bf U.J →ₐ[P[e]] B := { g with commutes' := hcoeff }
  have hcat : (CommAlgCat.ofHom f' : U.toAmbient.Bf U.J ⟶ CommAlgCat.of P[e] B) =
      CommAlgCat.ofHom g' := by
    refine Sigma.hom_ext (f := fun p : Nat.Primes => CommAlgCat.of P[e] (U.toAmbient.Ef U.J p))
      _ _ (fun p => ?_)
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    exact hfg p x
  exact RingHom.ext fun x => congrArg (fun φ => φ.hom x) hcat

private theorem sw_localized_coeff {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (p : Nat.Primes) (x : P[e]) :
    g.localized p (algebraMap P[e] (Localization (U.toAmbient.denoms p)) x) =
      algebraMap P[k] (Localization (V.toAmbient.denoms p)) (g.toRingHom x) :=
  IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
    (g.maps_denoms p) x

private theorem sw_fractionalMap_coeff {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    fractionalMap g (algebraMap P[e] _ x) = algebraMap P[k] _ (g.toRingHom x) := by
  obtain ⟨p⟩ : Nonempty Nat.Primes := ⟨⟨2, Nat.prime_two⟩⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes x, fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  congr 1
  exact Subtype.ext (sw_localized_coeff g p x)

private theorem sw_fractionalMap_id (U : ToricPresentation e R) :
    fractionalMap (PresentationMap.id U.toAmbient U.J) = RingHom.id _ := by
  refine sw_Bf_ringHom_ext U _ _ (fun p x => ?_)
  rw [fractionalMap_includeFraction, RingHom.id_apply]
  congr 1
  refine Subtype.ext ?_
  have hloc : (PresentationMap.id U.toAmbient U.J).localized p = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (U.toAmbient.denoms p) (RingHom.ext fun y => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply, sw_localized_coeff]
    simp only [PresentationMap.id, TauCeti.PreLambdaHom.coe_toRingHom,
      TauCeti.PreLambdaHom.coe_id, id_eq]
  exact RingHom.congr_fun hloc x.val

private theorem sw_fractionalMap_comp {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {W : ToricPresentation l R''} (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    fractionalMap (g.comp f) = (fractionalMap g).comp (fractionalMap f) := by
  refine sw_Bf_ringHom_ext U _ _ (fun p x => ?_)
  rw [RingHom.comp_apply, fractionalMap_includeFraction, fractionalMap_includeFraction,
    fractionalMap_includeFraction]
  congr 1
  refine Subtype.ext ?_
  have hloc : (g.comp f).localized p = (g.localized p).comp (f.localized p) := by
    refine IsLocalization.ringHom_ext (U.toAmbient.denoms p) (RingHom.ext fun y => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, sw_localized_coeff,
      sw_localized_coeff, sw_localized_coeff]
    simp only [PresentationMap.comp, TauCeti.PreLambdaHom.coe_toRingHom,
      TauCeti.PreLambdaHom.comp_apply]
  exact RingHom.congr_fun hloc x.val

/-- Paper: ADII Example 10.3.1, p. 35 (with §10.4, p. 35). A map of presentations carrying
`J` into `J'` preserves `F^n`, the scalars `t_j`, `h` and `JB`, hence carries `U_n` into
`U'_n` on the actual fractional algebras. -/
theorem fractionalMap_Un {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (n : ℕ) : U.Un n ≤ (V.Un n).comap (fractionalMap g) := by
  sorry

/-- Paper: ADII Example 10.3.1, p. 35. The induced ring map on `U`-completions. -/
@[expose] def UEnvelopeRingHom {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J) :
    U.UEnvelope →+* V.UEnvelope :=
  U.USystem.map V.USystem (fractionalMap g) id monotone_id (fractionalMap_Un g hg)

/-- Paper: ADII Example 10.3.1, p. 35. The induced map on `U`-completions is `ℋ`-linear. -/
theorem UEnvelopeRingHom_commutes {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (x : Habiro) :
    UEnvelopeRingHom g hg (algebraMap Habiro U.UEnvelope x) =
      algebraMap Habiro V.UEnvelope x := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (Subtype.val (x : habiroSystem.limit) n)
  show Ideal.quotientMap (V.Un n) (fractionalMap g) _
      (Ideal.quotientMap (U.Un n) ((algebraMap P[e] _).comp (algebraMap S P[e])) _
        (Subtype.val (x : habiroSystem.limit) n)) =
    Ideal.quotientMap (V.Un n) ((algebraMap P[k] _).comp (algebraMap S P[k])) _
      (Subtype.val (x : habiroSystem.limit) n)
  rw [← hs]
  show Ideal.Quotient.mk (V.Un n) (fractionalMap g (algebraMap P[e] _ (algebraMap S P[e] s))) =
    Ideal.Quotient.mk (V.Un n) (algebraMap P[k] _ (algebraMap S P[k] s))
  rw [sw_fractionalMap_coeff, g.over]

/-- Paper: ADII Example 10.3.1, p. 35. Cofaces, codegeneracies and change-of-label maps act
on `lim_n B/U_n` by `ℋ`-algebra maps. -/
@[expose] def UEnvelopeMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J) :
    U.UEnvelope ⟶ V.UEnvelope :=
  CommAlgCat.ofHom (R := Habiro) (X := (U.UEnvelope : Type)) (Y := (V.UEnvelope : Type))
    (show U.UEnvelope →ₐ[Habiro] V.UEnvelope from
      { UEnvelopeRingHom g hg with commutes' := UEnvelopeRingHom_commutes g hg })

/-- Paper: ADII Example 10.3.1, p. 35. The identity acts as the identity on `lim_n B/U_n`. -/
theorem UEnvelopeMap_id (U : ToricPresentation e R) :
    UEnvelopeMap (PresentationMap.id U.toAmbient U.J) (id_mem_J U) = 𝟙 U.UEnvelope := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Subtype.val (x : U.USystem.limit) n)
  show Ideal.quotientMap (U.Un n) (fractionalMap (PresentationMap.id U.toAmbient U.J)) _
      (Subtype.val (x : U.USystem.limit) n) = Subtype.val (x : U.USystem.limit) n
  rw [← hb]
  show Ideal.Quotient.mk (U.Un n) (fractionalMap (PresentationMap.id U.toAmbient U.J) b) =
    Ideal.Quotient.mk (U.Un n) b
  rw [sw_fractionalMap_id, RingHom.id_apply]

/-- Paper: ADII Example 10.3.1, p. 35. Composition of maps of presentations acts by
composition on `lim_n B/U_n`. -/
theorem UEnvelopeMap_comp {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {W : ToricPresentation l R''} (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    (hf : ∀ x ∈ U.J, f.toRingHom x ∈ V.J) (hg : ∀ x ∈ V.J, g.toRingHom x ∈ W.J)
    (hgf : ∀ x ∈ U.J, (g.comp f).toRingHom x ∈ W.J) :
    UEnvelopeMap (g.comp f) hgf = UEnvelopeMap f hf ≫ UEnvelopeMap g hg := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Subtype.val (x : U.USystem.limit) n)
  show Ideal.quotientMap (W.Un n) (fractionalMap (g.comp f)) _
      (Subtype.val (x : U.USystem.limit) n) =
    Ideal.quotientMap (W.Un n) (fractionalMap g) _
      (Ideal.quotientMap (V.Un n) (fractionalMap f) _ (Subtype.val (x : U.USystem.limit) n))
  rw [← hb]
  show Ideal.Quotient.mk (W.Un n) (fractionalMap (g.comp f) b) =
    Ideal.Quotient.mk (W.Un n) (fractionalMap g (fractionalMap f b))
  rw [sw_fractionalMap_comp, RingHom.comp_apply]

end UEnvelope

end Masullo.ADII.ToricPresentation

namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor Pretriangulated
local notation "S" => Polynomial ℤ

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: ADII Example 10.3.1, p. 35. The `U`-completions `lim_n B/U_n` as envelope data;
their nerve (10.1.2) is "the resulting complex" of Example 10.3.1. -/
@[expose] def UData : EnvelopeData where
  obj U := U.UEnvelope
  map g hg := ToricPresentation.UEnvelopeMap g hg
  map_id U := ToricPresentation.UEnvelopeMap_id U
  map_comp f g hf hg hgf := ToricPresentation.UEnvelopeMap_comp f g hf hg hgf

/-- Paper: ADII Example 10.3.1, p. 35. The derived fibre at `q = −1` of the `U`-completed
complex of `A = ℤ[1/2]` vanishes: for any derived cyclotomic completion `C` of
`E(A)` built from `lim_n B/U_n`, the derived quotient `C ⊗ᴸ_ℋ ℋ/(t₂)`, `t₂ = q + 1`,
is zero. -/
theorem half_U_fibre_vanishes {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal UData half) C) :
    let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro (cycl 2)}))
    IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj C).obj M) := by
  sorry

/-- Paper: ADII Example 10.3.1, p. 35. In particular the rational fibre at `q = −1`, over
`k₂ = ℚ(ζ₂) ≅ ℚ` through `q ↦ ζ₂ = −1`, vanishes, whereas the expected rational de Rham
complex of `Spec(ℤ[1/2] ⊗_ℤ ℚ) = Spec(ℚ)` is `ℚ[0]`. -/
theorem half_U_rational_fibre_vanishes {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal UData half) C) :
    let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      ((ModuleCat.restrictScalars (zetaHom 2)).obj
        (ModuleCat.of (CyclotomicField 2 ℚ) (CyclotomicField 2 ℚ)))
    IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj C).obj M) := by
  sorry

end Masullo.ADII.Hab
