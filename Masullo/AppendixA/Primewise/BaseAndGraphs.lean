module

public import Masullo.AppendixA.CoordinateChange.ParameterLifts
public import Masullo.Foundations.Completion.Tower
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
public import StacksFrontier.RingTheory.Koszul.Defs
import Masullo.AppendixA.Primewise.BaseAndGraphs_Imports

/-! Complete, Appendix A.

ADI v1, §4.1, p. 40: Definition 4.1.1 through Lemma 4.1.3.

The base at a prime `S_(p) = ℤ_(p)[q]`, `A_p = ℤ_p[[h]]` and `d = [p]_q`, the precision
ideals `(pᵃ, hᵐ)` with their towers, and the polynomial graph presentation of a homomorphism
of smooth algebras together with its regular list (4.1.3). -/

public section
noncomputable section
namespace Masullo.ADI.Primewise

open Masullo.ADII (h qInt)
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ

local instance instPrimeFactSec4a (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Definition 4.1.1: the base at a prime -/

section Base

variable (p : Nat.Primes)

/-- Paper: Complete Definition A.4.1.1, p. 506. The integers prime to `p`, viewed in `S = ℤ[q]`.
Inverting them turns `S` into `S_(p) = ℤ_(p)[q]`. -/
@[expose] def primeToDenoms : Submonoid S :=
  (Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n}).map (Int.castRingHom S)

/-- Paper: Complete Definition A.4.1.1, p. 506. The base ring `S_(p) = ℤ_(p)[q]`, the localization of
`S = ℤ[q]` at the integers prime to `p`. -/
def Sp : Type := Localization (primeToDenoms p)

instance instCommRingSpSec4a : CommRing (Sp p) :=
  inferInstanceAs (CommRing (Localization (primeToDenoms p)))

instance instAlgebraSpSec4a : Algebra S (Sp p) :=
  inferInstanceAs (Algebra S (Localization (primeToDenoms p)))

instance instIsLocalizationSpSec4a : IsLocalization (primeToDenoms p) (Sp p) :=
  inferInstanceAs (IsLocalization (primeToDenoms p) (Localization (primeToDenoms p)))

/-- Paper: Complete Definition A.4.1.1, p. 506. A polynomial lies in the denominator monoid exactly
when it is a constant integer prime to `p`. -/
theorem mem_primeToDenoms (s : S) :
    s ∈ primeToDenoms p ↔ ∃ n : ℤ, ¬ (p.val : ℤ) ∣ n ∧ (n : S) = s := by
  have hp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m, ?_, rfl⟩
    induction hm using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact fun h1 ↦ hp.not_isUnit (isUnit_of_dvd_one h1)
    | mul x y _ _ hx hy => exact fun hxy ↦ (hp.dvd_or_dvd hxy).elim hx hy
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, Submonoid.subset_closure hn, rfl⟩

/-- Paper: Complete Definition A.4.1.1, p. 506. Integers prime to `p` are units of `S_(p)`. -/
theorem isUnit_intCast_Sp (n : ℤ) (hn : ¬ (p.val : ℤ) ∣ n) : IsUnit (n : Sp p) := by
  have := IsLocalization.map_units (Sp p)
    (⟨(n : S), (mem_primeToDenoms p _).mpr ⟨n, hn, rfl⟩⟩ : primeToDenoms p)
  simpa only [map_intCast] using this

/-- Paper: Complete Definition A.4.1.1, p. 506. The prime itself is not inverted: `p` is not a unit
in `S_(p)`, so the base is a genuine localization at `p` rather than a `ℚ`-algebra. -/
theorem not_isUnit_p_Sp : ¬ IsUnit ((p.val : ℕ) : Sp p) := by
  let φ : S →+* ZMod p.val := Polynomial.eval₂RingHom (Int.castRingHom _) 0
  have hφ : ∀ y : primeToDenoms p, IsUnit (φ y) := by
    rintro ⟨y, hy⟩
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p y).mp hy
    rw [isUnit_iff_ne_zero]
    simpa only [φ, map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hn
  intro hu
  have := hu.map (IsLocalization.lift hφ : Sp p →+* ZMod p.val)
  rw [map_natCast, ZMod.natCast_self] at this
  exact not_isUnit_zero this

/-- `S_(p)` is a nonzero ring, since `p` is not a unit in it. -/
private theorem s4a_nontrivial_Sp : Nontrivial (Sp p) := by
  refine ⟨⟨0, 1, fun h01 ↦ not_isUnit_p_Sp p ⟨1, ?_⟩⟩⟩
  have : ∀ x : Sp p, x = 0 := fun x ↦ by rw [← mul_one x, ← h01, mul_zero]
  exact (this _).trans (this _).symm

/-- Paper: Complete Definition A.4.1.1, p. 506. The structure map `S → A_p = ℤ_p[[h]]` substitutes
`q = 1 + h`, where `h` is the power series variable. -/
@[expose] def toAp : S →+* PowerSeries (PadicInt p.val) :=
  Polynomial.eval₂RingHom ((PowerSeries.C (R := PadicInt p.val)).comp (Int.castRingHom _))
    (1 + PowerSeries.X)

/-- Paper: Complete Definition A.4.1.1, p. 506. The parameter `h = q − 1` maps to the variable of `A_p`. -/
theorem toAp_h : toAp p h = PowerSeries.X := by
  simp [toAp, Masullo.ADII.h]

/-- Paper: Complete Definition A.4.1.1, p. 506. The distinguished element `d = [p]_q` satisfies
`h · d = (1 + h)ᵖ − 1` in `S`, which is the printed quotient `((1 + h)ᵖ − 1)/h`
since `h` is a nonzerodivisor of `S`. -/
theorem h_mul_qInt : h * qInt p.val = (1 + h) ^ p.val - 1 := by
  rw [Masullo.ADII.qInt_eq_sum, Masullo.ADII.h, add_sub_cancel, mul_geom_sum]

/-- Paper: Complete Definition A.4.1.1, p. 506. `d = [p]_q` reduces to `p` at `h = 0`, so it is
neither zero nor a unit in `A_p`. -/
theorem toAp_qInt_constantCoeff :
    PowerSeries.constantCoeff (toAp p (qInt p.val)) =
      (p.val : PadicInt p.val) := by
  simp [Masullo.ADII.qInt_eq_sum, toAp]

/-- Paper: Complete Definition A.4.1.1, p. 506. The ideal `(p, h)` of an `S`-algebra. -/
@[expose] def phIdeal (A : Type*) [CommRing A] [Algebra S A] : Ideal A :=
  Ideal.span {(p.val : A), algebraMap S A h}

/-- Paper: Complete Definition A.4.1.4, p. 506. The rectangular ideal `(pᵃ, hᵐ)` of precision `(a, m)`.
At `a = 0` or `m = 0` it is the unit ideal; the printed precisions are positive. -/
@[expose] def rectIdeal (A : Type*) [CommRing A] [Algebra S A] (a m : ℕ) : Ideal A :=
  Ideal.span {(p.val : A) ^ a, (algebraMap S A h) ^ m}

section RectIdeal

variable (A : Type*) [CommRing A] [Algebra S A]

/-- Paper: Complete Definition A.4.1.4, p. 506. Raising either precision shrinks the rectangular ideal. -/
theorem rectIdeal_anti {a a' m m' : ℕ} (ha : a ≤ a') (hm : m ≤ m') :
    rectIdeal p A a' m' ≤ rectIdeal p A a m := by
  rw [rectIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  constructor
  · rw [SetLike.mem_coe, ← pow_mul_pow_sub _ ha]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [SetLike.mem_coe, ← pow_mul_pow_sub _ hm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- Paper: Complete Definition A.4.1.4, p. 506. A ring map compatible with the parameter `h`
carries rectangular ideals into rectangular ideals of the same precision. -/
theorem rectIdeal_le_comap {B : Type*} [CommRing B] [Algebra S B] (F : A →+* B)
    (hF : F (algebraMap S A h) = algebraMap S B h) (a m : ℕ) :
    rectIdeal p A a m ≤ (rectIdeal p B a m).comap F := by
  rw [rectIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  constructor
  · rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, hF]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

end RectIdeal

/-- Paper: Complete Definition A.4.1.4, p. 506. The tower `a ↦ A/(pᵃ, hᵐ)` at fixed `h`-precision `m`. -/
@[expose] def rectSystem (A : Type*) [CommRing A] [Algebra S A] (m : ℕ) : System A where
  level a := rectIdeal p A a m
  anti _ _ hab := rectIdeal_anti p A hab le_rfl

/-- Paper: Complete Definition A.4.1.4, p. 506. The diagonal tower `n ↦ A/(pⁿ, hⁿ)`. Its inverse limit
is the `(p, h)`-adic completion; it is cofinal with the iterated limit over `a` and then `m`. -/
@[expose] def diagSystem (A : Type*) [CommRing A] [Algebra S A] : System A where
  level n := rectIdeal p A n n
  anti _ _ hab := rectIdeal_anti p A hab hab

/-- Paper: Complete Definitions A.4.1.1 and A.4.1.4, p. 506. Non-vacuity of the precision ideals: `(p, h)` is
a proper ideal of `S`, equal to the rectangular ideal at precision `(1, 1)`, and the
rectangular ideals at positive precisions are proper. -/
theorem rectIdeal_witness : phIdeal p S ≠ ⊤ ∧ rectIdeal p S 1 1 = phIdeal p S ∧
    ∀ a m : ℕ, 0 < a → 0 < m → rectIdeal p S a m ≠ ⊤ := by
  let φ : S →+* ZMod p.val := Polynomial.eval₂RingHom (Int.castRingHom _) 1
  have hle : phIdeal p S ≤ RingHom.ker φ := by
    rw [phIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, Algebra.algebraMap_self, RingHom.id_apply]
      simp [φ, Masullo.ADII.h]
  have hne : phIdeal p S ≠ ⊤ := fun htop ↦
    (RingHom.ker_ne_top φ) (top_le_iff.mp (htop ▸ hle))
  have h11 : rectIdeal p S 1 1 = phIdeal p S := by
    rw [rectIdeal, phIdeal, pow_one, pow_one]
  refine ⟨hne, h11, fun a m ha hm htop ↦ hne ?_⟩
  rw [← h11]
  exact top_le_iff.mp (htop ▸ rectIdeal_anti p S ha hm)

section ApEquiv

/-! Private helpers for `exists_apEquiv`. Under the Taylor shift `q ↦ 1 + h`, membership in
`(pⁿ, hⁿ)` is read off from the first `n` Taylor coefficients at `q = 1` modulo `pⁿ`; a point of
the inverse limit is then the same as a compatible family of such coefficients, which assemble
into a power series over the `p`-adically complete ring `ℤ_p`. -/

open Polynomial

private theorem s4a_mem_span_pow_iff (n : ℕ) (f : S) :
    f ∈ Ideal.span {((p.val : ℕ) : S) ^ n, X ^ n} ↔ ∀ k < n, ((p.val : ℤ)) ^ n ∣ f.coeff k := by
  constructor
  · intro hf k hk
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hf
    rw [coeff_add, mul_comm v, coeff_X_pow_mul', ite_eq_right (fun h ↦ absurd h (by omega)),
      add_zero,
      ← C_eq_natCast, ← C_pow, coeff_mul_C]
    exact Dvd.intro_left _ rfl
  · intro hf
    rw [f.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    by_cases hk : k < n
    · obtain ⟨c, hc⟩ := hf k hk
      rw [hc, C_mul, C_pow, mul_assoc]
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl ?_)))
      simp only [map_natCast]
    · rw [← Nat.add_sub_cancel' (not_lt.mp hk), pow_add, ← mul_assoc, mul_comm _ (X ^ n),
        mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem s4a_mem_rectIdeal_iff (n : ℕ) (g : S) :
    g ∈ rectIdeal p S n n ↔ ∀ k < n, ((p.val : ℤ)) ^ n ∣ (taylor 1 g).coeff k := by
  rw [← s4a_mem_span_pow_iff]
  have hτ : ∀ x : S, taylor 1 x = taylorEquiv (1 : ℤ) x := fun _ ↦ rfl
  have hspan : (rectIdeal p S n n).map (taylorEquiv (1 : ℤ)) =
      Ideal.span {((p.val : ℕ) : S) ^ n, X ^ n} := by
    have hX : taylorEquiv (1 : ℤ) (X - 1 : S) = X := by
      rw [map_sub, map_one, ← hτ, taylor_X, map_one, add_sub_cancel_right]
    rw [rectIdeal, Ideal.map_span, Set.image_pair, map_pow, map_pow, map_natCast,
      Algebra.algebraMap_self, RingHom.id_apply, Masullo.ADII.h, hX]
  rw [hτ, ← hspan, Ideal.mem_map_of_equiv]
  constructor
  · intro hg; exact ⟨g, hg, rfl⟩
  · rintro ⟨x, hx, hxg⟩
    rwa [(taylorEquiv (1 : ℤ)).injective hxg] at hx

private theorem s4a_taylor_coeff_mul (k : ℕ) (g g' : S) :
    (taylor 1 (g * g')).coeff k =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (taylor 1 g).coeff ij.1 * (taylor 1 g').coeff ij.2 := by
  rw [taylor_mul, coeff_mul]

private theorem s4a_coeff_toAp (g : S) (k : ℕ) :
    PowerSeries.coeff k (toAp p g) = (((taylor 1 g).coeff k : ℤ) : PadicInt p.val) := by
  have : toAp p = (Polynomial.coeToPowerSeries.ringHom).comp
      ((mapRingHom (Int.castRingHom (PadicInt p.val))).comp (taylorEquiv (1 : ℤ)).toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [toAp]
    · have hτ : ∀ x : S, taylorEquiv (1 : ℤ) x = taylor 1 x := fun _ ↦ rfl
      simp [toAp, hτ, taylor_X, add_comm]
  have hτ : ∀ x : S, taylorEquiv (1 : ℤ) x = taylor 1 x := fun _ ↦ rfl
  rw [this, RingHom.comp_apply, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe, coe_mapRingHom, coeff_map, eq_intCast]
  rfl

private def s4a_cf (n k : ℕ) (y : S ⧸ rectIdeal p S n n) : ZMod (p.val ^ n) :=
  ((taylor 1 (Ideal.Quotient.mk_surjective y).choose).coeff k : ZMod (p.val ^ n))

private theorem s4a_dvd_iff_zmod (n : ℕ) (a b : ℤ) :
    ((p.val : ℤ)) ^ n ∣ a - b ↔ (a : ZMod (p.val ^ n)) = (b : ZMod (p.val ^ n)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← neg_sub, dvd_neg]
  push_cast; rfl

private theorem s4a_cf_mk {n k : ℕ} (hk : k < n) (g : S) :
    s4a_cf p n k (Ideal.Quotient.mk _ g) = ((taylor 1 g).coeff k : ZMod (p.val ^ n)) := by
  have hg := (Ideal.Quotient.mk_surjective (I := rectIdeal p S n n)
    (Ideal.Quotient.mk _ g)).choose_spec
  rw [Ideal.Quotient.eq, s4a_mem_rectIdeal_iff] at hg
  have := hg k hk
  rw [map_sub, coeff_sub, s4a_dvd_iff_zmod] at this
  exact this

private theorem s4a_cf_inj {n : ℕ} (y y' : S ⧸ rectIdeal p S n n)
    (hyy : ∀ k < n, s4a_cf p n k y = s4a_cf p n k y') : y = y' := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective y'
  refine Ideal.Quotient.eq.mpr ((s4a_mem_rectIdeal_iff p n _).mpr fun k hk ↦ ?_)
  have := hyy k hk
  rw [s4a_cf_mk p hk, s4a_cf_mk p hk] at this
  rw [map_sub, coeff_sub, s4a_dvd_iff_zmod]
  exact this

private theorem s4a_cf_add {n k : ℕ} (hk : k < n) (y y' : S ⧸ rectIdeal p S n n) :
    s4a_cf p n k (y + y') = s4a_cf p n k y + s4a_cf p n k y' := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_add, s4a_cf_mk p hk, s4a_cf_mk p hk, s4a_cf_mk p hk, map_add, coeff_add, Int.cast_add]

private theorem s4a_cf_mul {n k : ℕ} (hk : k < n) (y y' : S ⧸ rectIdeal p S n n) :
    s4a_cf p n k (y * y') = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      s4a_cf p n ij.1 y * s4a_cf p n ij.2 y' := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_mul, s4a_cf_mk p hk, s4a_taylor_coeff_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Int.cast_mul, s4a_cf_mk p (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega),
    s4a_cf_mk p (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]


private theorem s4a_cf_limit (x : (diagSystem p S).limit) {k N M : ℕ} (hk : k < N) (hNM : N ≤ M)
    (g : S)
    (hg : Ideal.Quotient.mk _ g = x.val M) :
    s4a_cf p N k (x.val N) = ((taylor 1 g).coeff k : ZMod (p.val ^ N)) := by
  rw [← (diagSystem p S).compat x hNM, ← hg, Ideal.Quotient.factor_mk]
  exact s4a_cf_mk p hk g

private def s4a_Rep (f : PowerSeries (PadicInt p.val)) (x : (diagSystem p S).limit) : Prop :=
  ∀ n k, k < n → PadicInt.toZModPow n (PowerSeries.coeff k f) = s4a_cf p n k (x.val n)

private theorem s4a_toZModPow_down {a b : PadicInt p.val} {m M : ℕ} (hmM : m ≤ M)
    (h : PadicInt.toZModPow M a = PadicInt.toZModPow M b) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  rw [← PadicInt.cast_toZModPow m M hmM, h, PadicInt.cast_toZModPow m M hmM]

private theorem s4a_smod_iff (m : ℕ) (a b : PadicInt p.val) :
    a ≡ b [SMOD ((IsLocalRing.maximalIdeal (PadicInt p.val)) ^ m •
      ⊤ : Submodule (PadicInt p.val) (PadicInt p.val))] ↔
      PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

private theorem s4a_rep_exists (x : (diagSystem p S).limit) : ∃ f, s4a_Rep p f x := by
  have hz : ∀ k, ∃ z : PadicInt p.val, ∀ n, k < n →
      PadicInt.toZModPow n z = s4a_cf p n k (x.val n) := by
    intro k
    let s : ℕ → PadicInt p.val := fun n ↦
      ((taylor 1 (Ideal.Quotient.mk_surjective (x.val (n + k + 1))).choose).coeff k : ℤ)
    have hs : ∀ n N, k < N → N ≤ n + k + 1 →
        PadicInt.toZModPow N (s n) = s4a_cf p N k (x.val N) := fun n N hN hNM ↦ by
      rw [map_intCast, s4a_cf_limit p x hN hNM _
        (Ideal.Quotient.mk_surjective (x.val (n + k + 1))).choose_spec]
    have hcompat : ∀ {m n}, m ≤ n → s m ≡ s n [SMOD ((IsLocalRing.maximalIdeal
        (PadicInt p.val)) ^ m • ⊤ : Submodule (PadicInt p.val) (PadicInt p.val))] := by
      intro m n hmn
      rw [s4a_smod_iff]
      refine s4a_toZModPow_down p (M := m + k + 1) (by omega) ?_
      rw [hs m _ (by omega) le_rfl, hs n _ (by omega) (by omega)]
    obtain ⟨z, hz⟩ := (IsAdicComplete.toIsPrecomplete (I := IsLocalRing.maximalIdeal
      (PadicInt p.val)) (M := PadicInt p.val)).prec hcompat
    refine ⟨z, fun n hn ↦ ?_⟩
    rw [← (s4a_smod_iff p n _ _).mp (hz n), hs n n hn (by omega)]
  choose z hz using hz
  exact ⟨PowerSeries.mk z, fun n k hk ↦ by rw [PowerSeries.coeff_mk, hz k n hk]⟩

private theorem s4a_rep_unique {f f' : PowerSeries (PadicInt p.val)} {x : (diagSystem p S).limit}
    (hf : s4a_Rep p f x)
    (hf' : s4a_Rep p f' x) : f = f' := by
  refine PowerSeries.ext fun k ↦ ?_
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ s4a_toZModPow_down p (M := n + k + 1) (by omega) ?_
  rw [hf _ k (by omega), hf' _ k (by omega)]

private theorem s4a_rep_inj {f : PowerSeries (PadicInt p.val)} {x y : (diagSystem p S).limit}
    (hx : s4a_Rep p f x)
    (hy : s4a_Rep p f y) : x = y :=
  Subtype.ext (funext fun n ↦ s4a_cf_inj p _ _ fun k hk ↦ (hx n k hk).symm.trans (hy n k hk))

private theorem s4a_rep_of (s : S) : s4a_Rep p (toAp p s) ((diagSystem p S).of s) := fun n k hk ↦ by
  rw [s4a_coeff_toAp, map_intCast]
  exact (s4a_cf_mk p hk s).symm

private theorem s4a_rep_add {f f' : PowerSeries (PadicInt p.val)} {x x' : (diagSystem p S).limit}
    (hx : s4a_Rep p f x)
    (hx' : s4a_Rep p f' x') : s4a_Rep p (f + f') (x + x') := fun n k hk ↦ by
  rw [map_add, map_add, hx n k hk, hx' n k hk]
  exact (s4a_cf_add p hk _ _).symm

private theorem s4a_rep_mul {f f' : PowerSeries (PadicInt p.val)} {x x' : (diagSystem p S).limit}
    (hx : s4a_Rep p f x)
    (hx' : s4a_Rep p f' x') : s4a_Rep p (f * f') (x * x') := fun n k hk ↦ by
  rw [PowerSeries.coeff_mul, map_sum]
  refine Eq.trans ?_ (s4a_cf_mul p hk _ _).symm
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [map_mul, hx n _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega),
    hx' n _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]

private theorem s4a_rep_surj (f : PowerSeries (PadicInt p.val)) : ∃ x, s4a_Rep p f x := by
  let P : ℕ → S := fun n ↦ ∑ k ∈ Finset.range n,
    C ((PadicInt.toZModPow n (PowerSeries.coeff k f)).val : ℤ) * X ^ k
  let g : ℕ → S := fun n ↦ taylor (-1) (P n)
  have hg : ∀ n k, k < n → (taylor 1 (g n)).coeff k =
      ((PadicInt.toZModPow n (PowerSeries.coeff k f)).val : ℤ) := by
    intro n k hk
    simp only [g, taylor_taylor, add_neg_cancel, taylor_zero, P, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hk)]
  have hgz : ∀ n k, k < n → (((taylor 1 (g n)).coeff k : ℤ) : ZMod (p.val ^ n)) =
      PadicInt.toZModPow n (PowerSeries.coeff k f) := by
    intro n k hk
    rw [hg n k hk, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨⟨fun n ↦ Ideal.Quotient.mk _ (g n), ?_⟩, fun n k hk ↦ (hgz n k hk).symm.trans
    (s4a_cf_mk p hk _).symm⟩
  unfold System.limit
  rw [TauCeti.mem_ringTowerLimit]
  intro n
  rw [System.step, Ideal.Quotient.factor_mk]
  refine Ideal.Quotient.eq.mpr ((s4a_mem_rectIdeal_iff p n _).mpr fun k hk ↦ ?_)
  rw [map_sub, coeff_sub, s4a_dvd_iff_zmod, hgz n k hk]
  have := hgz (n + 1) k (by omega)
  have := congrArg (ZMod.castHom (pow_dvd_pow p.val (Nat.le_succ n)) (ZMod (p.val ^ n))) this
  rwa [map_intCast, ZMod.castHom_apply, PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)] at this

end ApEquiv

/-- Paper: Complete Definition A.4.1.1, p. 506. The `(p, h)`-adic completion of `S` is `A_p = ℤ_p[[h]]`,
compatibly with `q ↦ 1 + h`. The model `(diagSystem p S).limit` carries the action of `A_p`
on all completed `S`-algebras below. -/
theorem exists_apEquiv : ∃ e : (diagSystem p S).limit ≃+* PowerSeries (PadicInt p.val),
    ∀ s : S, e ((diagSystem p S).of s) = toAp p s := by
  choose Φ hΦ using s4a_rep_exists p
  let φ : (diagSystem p S).limit →+* PowerSeries (PadicInt p.val) :=
    { toFun := Φ
      map_one' := s4a_rep_unique p (hΦ 1) (by simpa only [map_one] using s4a_rep_of p 1)
      map_mul' := fun x y ↦ s4a_rep_unique p (hΦ (x * y)) (s4a_rep_mul p (hΦ x) (hΦ y))
      map_zero' := s4a_rep_unique p (hΦ 0) (by simpa only [map_zero] using s4a_rep_of p 0)
      map_add' := fun x y ↦ s4a_rep_unique p (hΦ (x + y)) (s4a_rep_add p (hΦ x) (hΦ y)) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ s4a_rep_inj p (hΦ x) (?_ : s4a_Rep p (Φ x) y), fun f ↦ ?_⟩
    · have : Φ x = Φ y := hxy
      rw [this]; exact hΦ y
    · obtain ⟨x, hx⟩ := s4a_rep_surj p f
      exact ⟨x, s4a_rep_unique p (hΦ x) hx⟩
  exact ⟨RingEquiv.ofBijective φ hbij, fun s ↦ s4a_rep_unique p (hΦ _) (s4a_rep_of p s)⟩


end Base

/-! ### Definition 4.1.2 and Lemma 4.1.3: polynomial graph presentations -/

section Graph

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Definition A.4.1.1, p. 506. Extension of scalars from `S` to `S_(p)` on a polynomial
presentation keeps its variables. -/
@[expose] def toSp (e : ℕ) : P[e] →ₐ[S] Pₚ[e] :=
  MvPolynomial.mapAlgHom (Algebra.ofId S (Sp p))

/-- Paper: Complete Definition A.4.1.1, p. 506. A presentation `ε : P → R` over `S`, after extension of
scalars, as the `S_(p)`-algebra map `S_(p)[x] → S_(p) ⊗_S R`. -/
@[expose] def epsAt {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R) :
    Pₚ[T.vars] →ₐ[Sp p] Sp p ⊗[S] R :=
  MvPolynomial.aeval fun j ↦ (1 : Sp p) ⊗ₜ[S] T.data.ε (MvPolynomial.X j)

section EpsAt

variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)

/-- `epsAt` restricted to polynomials over `S` is `1 ⊗ ε`. -/
private theorem s4a_epsAt_toSp (a : P[T.vars]) :
    epsAt p T (toSp p _ a) = (1 : Sp p) ⊗ₜ[S] T.data.ε a := by
  have : ((epsAt p T).restrictScalars S).comp (toSp p T.vars) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p)).comp T.data.ε := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [epsAt, toSp]
  exact AlgHom.congr_fun this a

/-- The extended presentation `ε : S_(p)[x] → S_(p) ⊗_S R` is surjective. -/
private theorem s4a_epsAt_surjective : Function.Surjective (epsAt p T) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s r =>
    obtain ⟨a, rfl⟩ := T.data.onto r
    refine ⟨s • toSp p _ a, ?_⟩
    rw [map_smul, s4a_epsAt_toSp, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

/-- Right exactness: the kernel of the extended presentation is generated by the extended
equations. -/
private theorem s4a_ker_epsAt {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R) :
    RingHom.ker (epsAt p T).toRingHom =
      Ideal.span (Set.range fun k ↦ toSp p _ (T.data.equation k)) := by
  set J := Ideal.span (Set.range fun k ↦ toSp p _ (T.data.equation k))
  apply le_antisymm
  · let φ0 : P[T.vars] →ₐ[S] Pₚ[T.vars] ⧸ J := (Ideal.Quotient.mkₐ S J).comp (toSp p T.vars)
    have hker : RingHom.ker T.data.ε.toRingHom ≤ RingHom.ker φ0.toRingHom := by
      rw [← T.data.generates, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
    have hφ0 : ∀ a ∈ RingHom.ker T.data.ε.toRingHom, φ0 a = 0 := fun a ha ↦ hker ha
    let φR : R →ₐ[S] Pₚ[T.vars] ⧸ J := (Ideal.Quotient.liftₐ _ φ0 hφ0).comp
      (Ideal.quotientKerAlgEquivOfSurjective T.data.onto).symm.toAlgHom
    have hφR : ∀ a, φR (T.data.ε a) = φ0 a := fun a ↦ by
      have hs : (Ideal.quotientKerAlgEquivOfSurjective T.data.onto).symm (T.data.ε a) =
          Ideal.Quotient.mk _ a := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      change Ideal.Quotient.liftₐ _ φ0 hφ0
        ((Ideal.quotientKerAlgEquivOfSurjective T.data.onto).symm (T.data.ε a)) = φ0 a
      rw [hs]
      rfl
    let ψ : Sp p ⊗[S] R →ₐ[Sp p] Pₚ[T.vars] ⧸ J :=
      Algebra.TensorProduct.lift (Algebra.ofId (Sp p) _) φR fun _ _ ↦ Commute.all _ _
    have hψ : ψ.comp (epsAt p T) = Ideal.Quotient.mkₐ (Sp p) J := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [ψ, epsAt, hφR, φ0, toSp]
    intro z hz
    rw [RingHom.mem_ker] at hz
    have := AlgHom.congr_fun hψ z
    rw [AlgHom.comp_apply] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk (Sp p), ← this]
    change ψ ((epsAt p T).toRingHom z) = 0
    rw [hz, map_zero]
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      s4a_epsAt_toSp]
    have hk : T.data.equation k ∈ RingHom.ker T.data.ε.toRingHom :=
      T.data.generates ▸ Ideal.subset_span ⟨k, rfl⟩
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
    rw [hk, TensorProduct.tmul_zero]

end EpsAt

section RegularHelpers

/-! Generic regular-sequence facts in polynomial rings, for Lemma 4.1.3. -/

open MvPolynomial

private theorem s4a_vars_weaklyRegular {D : Type*} [CommRing D] (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) D)
      (List.ofFn (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) D))) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro j hj
  have hj' : j < n := by simpa only [List.length_ofFn] using hj
  let t : Set (Fin n) := {i | i.val < j}
  have he : Ideal.ofList ((List.ofFn (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) D))).take j) =
      Ideal.span (X '' t) := by
    rw [← Fin.ofFn_take_eq_take_ofFn hj'.le]
    apply congrArg Ideal.span
    ext x
    change x ∈ List.ofFn (Fin.take j hj'.le (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) D))) ↔
      x ∈ X '' t
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨Fin.castLE hj'.le i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact List.mem_ofFn.mpr ⟨⟨i.val, hi⟩, rfl⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, he, List.getElem_ofFn]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro b hb
  rw [smul_eq_mul, mem_ideal_span_X_image] at hb
  rw [mem_ideal_span_X_image]
  intro m hm
  have hm' : Finsupp.single (⟨j, hj'⟩ : Fin n) 1 + m ∈ (X (⟨j, hj'⟩ : Fin n) * b).support := by
    rw [support_X_mul]
    exact Finset.mem_map_of_mem _ hm
  obtain ⟨i, hi, hne⟩ := hb _ hm'
  refine ⟨i, hi, ?_⟩
  have hij : (⟨j, hj'⟩ : Fin n) ≠ i := fun h ↦ by
    subst h
    exact lt_irrefl _ (show j < j from hi)
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hij.symm, zero_add] at hne

private theorem s4a_C_append_X_weaklyRegular {B : Type*} [CommRing B] {r : ℕ} (n : ℕ)
    (w : Fin r → B)
    (hw : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn w)) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) B)
      (List.ofFn (Fin.append (fun k ↦ C (w k)) (fun i ↦ (X i : MvPolynomial (Fin n) B)))) := by
  rw [List.ofFn_fin_append, RingTheory.Sequence.isWeaklyRegular_append_iff]
  have hC : List.ofFn (fun k ↦ (C (w k) : MvPolynomial (Fin n) B)) =
      (List.ofFn w).map (algebraMap B (MvPolynomial (Fin n) B)) := by
    rw [List.map_ofFn]; rfl
  refine ⟨hC ▸ hw.of_flat, ?_⟩
  let J := Ideal.ofList (List.ofFn w)
  have hI : (Ideal.ofList (List.ofFn (fun k ↦ (C (w k) : MvPolynomial (Fin n) B))) • ⊤ :
      Submodule (MvPolynomial (Fin n) B) (MvPolynomial (Fin n) B)) = Ideal.map C J := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hC, ← Ideal.map_ofList]; rfl
  let E := (Ideal.quotEquivOfEq hI).trans
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin n) J).symm.toRingEquiv
  have hE : ∀ (i : Fin n) (z : MvPolynomial (Fin n) B ⧸ (Ideal.ofList (List.ofFn
      (fun k ↦ (C (w k) : MvPolynomial (Fin n) B))) • ⊤ :
        Submodule (MvPolynomial (Fin n) B) (MvPolynomial (Fin n) B))),
      E ((X i : MvPolynomial (Fin n) B) • z) = (X i : MvPolynomial (Fin n) (B ⧸ J)) • E z := by
    intro i z
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← Submodule.Quotient.mk_smul]
    change E (Ideal.Quotient.mk _ (X i * z)) = X i * E (Ideal.Quotient.mk _ z)
    rw [map_mul, map_mul]
    congr 1
    simp only [E, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, AlgEquiv.coe_toRingEquiv]
    rw [AlgEquiv.symm_apply_eq]
    simp [quotientEquivQuotientMvPolynomial]
  refine (E.toAddEquiv.isWeaklyRegular_congr ?_).mpr (s4a_vars_weaklyRegular (D := B ⧸ J) n)
  refine List.forall₂_iff_get.mpr ⟨by simp, fun k h₁ h₂ ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact hE _


private theorem s4a_C_append_X_sub_weaklyRegular {B : Type*} [CommRing B] {r n : ℕ} (w : Fin r → B)
    (c : Fin n → B)
    (h : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) B)
      (List.ofFn (Fin.append (fun k ↦ C (w k)) (fun i ↦ (X i : MvPolynomial (Fin n) B))))) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) B)
      (List.ofFn (Fin.append (fun k ↦ C (w k))
        (fun i ↦ (X i - C (c i) : MvPolynomial (Fin n) B)))) := by
  let τm : MvPolynomial (Fin n) B →ₐ[B] MvPolynomial (Fin n) B := aeval fun i ↦ X i - C (c i)
  let τp : MvPolynomial (Fin n) B →ₐ[B] MvPolynomial (Fin n) B := aeval fun i ↦ X i + C (c i)
  have h1 : τm.comp τp = AlgHom.id B _ := algHom_ext fun i ↦ by simp [τm, τp]
  have h2 : τp.comp τm = AlgHom.id B _ := algHom_ext fun i ↦ by simp [τm, τp]
  let τ := AlgEquiv.ofAlgHom τm τp h1 h2
  have hl : List.ofFn (Fin.append (fun k ↦ C (w k))
      (fun i ↦ (X i - C (c i) : MvPolynomial (Fin n) B))) =
      (List.ofFn (Fin.append (fun k ↦ C (w k))
        (fun i ↦ (X i : MvPolynomial (Fin n) B)))).map τ := by
    rw [List.map_ofFn]
    congr 1
    funext k
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ ?_) k
    · simp [τ, τm]
    · simp [τ, τm]
  rw [hl]
  exact (τ.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun r _ x ↦ map_mul τ r x))).mp h

private theorem s4a_equation_toSp_weaklyRegular {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    {g : Chart S R d}
    (T : FramedPresentation g) :
    RingTheory.Sequence.IsWeaklyRegular Pₚ[T.vars]
      (List.ofFn fun k ↦ toSp p _ (T.data.equation k)) := by
  let : Algebra P[T.vars] Pₚ[T.vars] := MvPolynomial.algebraMvPolynomial
  have : IsLocalization ((primeToDenoms p).map (C : S →+* P[T.vars])) Pₚ[T.vars] :=
    MvPolynomial.isLocalization _ _
  have : Module.Flat P[T.vars] Pₚ[T.vars] :=
    IsLocalization.flat _ ((primeToDenoms p).map (C : S →+* P[T.vars]))
  have h : RingTheory.Sequence.IsWeaklyRegular Pₚ[T.vars]
      ((List.ofFn T.data.equation).map (algebraMap P[T.vars] Pₚ[T.vars])) :=
    (RingTheory.Sequence.IsRegular.toIsWeaklyRegular T.regular).of_flat
  rw [List.map_ofFn] at h
  exact h

private theorem s4a_nontrivial_tensor {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    {g : Chart S R d}
    (T : FramedPresentation g) : Nontrivial (Sp p ⊗[S] R) := by
  have hof : Ideal.ofList (List.ofFn T.data.equation) = Ideal.span (Set.range T.data.equation) :=
    congrArg Ideal.span (Set.ext fun a ↦ List.mem_ofFn' _ a)
  have hR : Nontrivial R := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    apply (RingTheory.Sequence.IsRegular.top_ne_smul T.regular)
    have h1 : (1 : P[T.vars]) ∈ RingHom.ker T.data.ε.toRingHom := by
      rw [RingHom.mem_ker]; exact Subsingleton.elim _ _
    rw [← T.data.generates, ← hof] at h1
    rw [Ideal.smul_eq_mul, Ideal.mul_top, (Ideal.eq_top_iff_one _).mpr h1]
  have := T.data.smooth
  have hinj : Function.Injective (algebraMap S (Sp p)) := by
    refine IsLocalization.injective (Sp p) (M := primeToDenoms p) fun s hs ↦ ?_
    obtain ⟨n, hn, rfl⟩ := (mem_primeToDenoms p s).mp hs
    refine mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr fun h0 ↦ hn ?_)
    rw [h0]; exact dvd_zero _
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := R)
    (Algebra.linearMap S (Sp p)) hinj
  have hne : ((1 : S) ⊗ₜ[S] (1 : R)) ≠ 0 := fun h0 ↦ by
    have := congrArg (TensorProduct.lid S R) h0
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at this
    exact one_ne_zero this
  refine nontrivial_of_ne 1 0 fun h0 ↦ hne (hi ?_)
  rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one, map_zero]
  exact h0

private theorem s4a_koszul_cast {R : Type*} [CommRing R] {m n : ℕ} (h : m = n) (f : Fin n → R)
    (hf : Koszul.IsKoszulRegular f) : Koszul.IsKoszulRegular (f ∘ Fin.cast h) := by
  subst h
  simpa using hf

private theorem s4a_koszul_of_weaklyRegular {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R)
    (hf : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn f)) : Koszul.IsKoszulRegular f :=
  (Koszul.isKoszulRegularOn_self_iff f).mp
    (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 hf)

private theorem s4a_flat_poly (N : ℕ) : Module.Flat S Pₚ[N] := by
  have : Module.Flat S (Sp p) := IsLocalization.flat (Sp p) (primeToDenoms p)
  exact Module.Flat.trans S (Sp p) Pₚ[N]

private theorem s4a_flat_tensor {R : Type} [CommRing R] [Algebra S R] [Algebra.Smooth S R] :
    Module.Flat S (Sp p ⊗[S] R) := by
  have : Module.Flat S (Sp p) := IsLocalization.flat (Sp p) (primeToDenoms p)
  exact Module.Flat.trans S (Sp p) (Sp p ⊗[S] R)

private theorem s4a_h_ne_zero : (Masullo.ADII.h : S) ≠ 0 := by
  rw [Masullo.ADII.h, ← Polynomial.C_1]
  exact Polynomial.X_sub_C_ne_zero 1

end RegularHelpers

variable {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
  {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂}
  (T₁ : FramedPresentation g₁) (T₂ : FramedPresentation g₂) (f : R₁ →ₐ[S] R₂)

/-- Paper: Complete Definition A.4.1.2, p. 506. The source endpoint: the factor inclusion of `P₁`
into `P_f = P₁ ⊗ P₂`, whose variables come first. -/
@[expose] def sourceInclusion : Pₚ[T₁.vars] →ₐ[Sp p] Pₚ[T₁.vars + T₂.vars] :=
  MvPolynomial.rename (Fin.castAdd T₂.vars)

/-- Paper: Complete Definition A.4.1.2, p. 506. The target endpoint: the factor inclusion of `P₂`
into `P_f`, on the disjoint second block of variables. -/
@[expose] def targetInclusion : Pₚ[T₂.vars] →ₐ[Sp p] Pₚ[T₁.vars + T₂.vars] :=
  MvPolynomial.rename (Fin.natAdd T₁.vars)

/-- Paper: Complete Definition A.4.1.2, p. 506. The augmentation `ε_f : P_f → R₂` of the polynomial graph
presentation, over `S_(p)`. The ambient `P_f = P₁ ⊗_{S_(p)} P₂` is the polynomial ring on the
disjoint union of the two sets of variables; `ε_f` sends a source variable `x` to `f(ε₁(x))`
and a target variable `y` to `ε₂(y)`.
Deviation: `R₂` stands for its extension of scalars `S_(p) ⊗_S R₂`, as the paper keeps the
same letters after this extension (p. 40). -/
@[expose] def graphAug : Pₚ[T₁.vars + T₂.vars] →ₐ[Sp p] Sp p ⊗[S] R₂ :=
  MvPolynomial.aeval (Fin.append
    (fun i ↦ (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i)))
    (fun j ↦ (1 : Sp p) ⊗ₜ[S] T₂.data.ε (MvPolynomial.X j)))

/-- Paper: Complete Definition A.4.1.2, p. 506. The graph ideal `I_f = ker(ε_f)`. -/
@[expose] def graphIdeal : Ideal Pₚ[T₁.vars + T₂.vars] :=
  RingHom.ker (graphAug p T₁ T₂ f).toRingHom

private theorem s4a_graphAug_source (a : Pₚ[T₁.vars]) :
    graphAug p T₁ T₂ f (sourceInclusion p T₁ T₂ a) =
      Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) f
        (epsAt p T₁.toPolynomialPresentation a) := by
  have : (graphAug p T₁ T₂ f).comp (sourceInclusion p T₁ T₂) =
      (Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) f).comp
        (epsAt p T₁.toPolynomialPresentation) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [graphAug, sourceInclusion, epsAt]
  exact AlgHom.congr_fun this a

private theorem s4a_graphAug_target (b : Pₚ[T₂.vars]) :
    graphAug p T₁ T₂ f (targetInclusion p T₁ T₂ b) = epsAt p T₂.toPolynomialPresentation b := by
  have : (graphAug p T₁ T₂ f).comp (targetInclusion p T₁ T₂) =
      epsAt p T₂.toPolynomialPresentation := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [graphAug, targetInclusion, epsAt]
  exact AlgHom.congr_fun this b

/-- Paper: Complete Definition A.4.1.2, p. 506, display (A.4.1.2). On a pure tensor
`ε_f(a ⊗ b) = f(ε₁(a)) ε₂(b)`, for `a, b` extended from the presentations over `S`. -/
theorem graphAug_tmul (a : P[T₁.vars]) (b : P[T₂.vars]) :
    graphAug p T₁ T₂ f (sourceInclusion p T₁ T₂ (toSp p _ a) * targetInclusion p T₁ T₂ (toSp p _ b)) =
      (1 : Sp p) ⊗ₜ[S] (f (T₁.data.ε a) * T₂.data.ε b) := by
  rw [map_mul, s4a_graphAug_source, s4a_graphAug_target,
    s4a_epsAt_toSp p T₁.toPolynomialPresentation, s4a_epsAt_toSp p T₂.toPolynomialPresentation,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Paper: Complete Definition A.4.1.2, p. 506. On the quotient the source endpoint induces `f`. -/
theorem graphAug_source (a : Pₚ[T₁.vars]) :
    graphAug p T₁ T₂ f (sourceInclusion p T₁ T₂ a) =
      Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) f (epsAt p T₁.toPolynomialPresentation a) :=
  s4a_graphAug_source p T₁ T₂ f a

/-- Paper: Complete Definition A.4.1.2, p. 506. On the quotient the target endpoint induces `1_{R₂}`. -/
theorem graphAug_target (b : Pₚ[T₂.vars]) :
    graphAug p T₁ T₂ f (targetInclusion p T₁ T₂ b) = epsAt p T₂.toPolynomialPresentation b :=
  s4a_graphAug_target p T₁ T₂ f b

/-- Paper: Complete Definition A.4.1.2, p. 506. The graph augmentation is surjective (`ε_f : P_f ↠ R₂`),
already on the target factor. -/
theorem graphAug_surjective : Function.Surjective (graphAug p T₁ T₂ f) := by
  intro x
  obtain ⟨b, rfl⟩ := s4a_epsAt_surjective p T₂.toPolynomialPresentation x
  exact ⟨_, graphAug_target p T₁ T₂ f b⟩

/-- Paper: Complete Lemma A.4.1.3, p. 506, display (A.4.1.3). The list `(v₂, (x − x̃)_x)`: the regular list
of `ε₂` on the target block, followed by one difference for each source variable `x`
and its chosen lift `x̃ ∈ P₂`. -/
@[expose] def graphList (lift : Fin T₁.vars → Pₚ[T₂.vars]) :
    Fin (T₂.data.arity + T₁.vars) → Pₚ[T₁.vars + T₂.vars] :=
  Fin.append (fun k ↦ targetInclusion p T₁ T₂ (toSp p _ (T₂.data.equation k)))
    (fun i ↦ MvPolynomial.X (Fin.castAdd T₂.vars i) - targetInclusion p T₁ T₂ (lift i))

section GraphRegular

open MvPolynomial

private theorem s4a_span_graphList (lift : Fin T₁.vars → Pₚ[T₂.vars])
    (hlift : ∀ i, epsAt p T₂.toPolynomialPresentation (lift i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
    Ideal.span (Set.range (graphList p T₁ T₂ lift)) = graphIdeal p T₁ T₂ f := by
  have hgen : Ideal.span (Set.range (graphList p T₁ T₂ lift)) ≤ graphIdeal p T₁ T₂ f := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, graphIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine Fin.addCases (fun k ↦ ?_) (fun i ↦ ?_) k
    · rw [graphList, Fin.append_left, graphAug_target, s4a_epsAt_toSp p T₂.toPolynomialPresentation]
      have hk : T₂.data.equation k ∈ RingHom.ker T₂.data.ε.toRingHom :=
        T₂.data.generates ▸ Ideal.subset_span ⟨k, rfl⟩
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
      exact (congrArg _ hk).trans (TensorProduct.tmul_zero _ _)
    · rw [graphList, Fin.append_right, map_sub, graphAug_target, hlift, graphAug, aeval_X,
        Fin.append_left, sub_self]
  let ρ : Pₚ[T₁.vars + T₂.vars] →ₐ[Sp p] Pₚ[T₂.vars] := aeval (Fin.append lift X)
  let tI := targetInclusion p T₁ T₂
  have hsub : ∀ z, z - tI (ρ z) ∈ Ideal.span (Set.range (graphList p T₁ T₂ lift)) := by
    intro z
    induction z using MvPolynomial.induction_on with
    | C a =>
      rw [show ρ (C a) = C a from aeval_C _ _, show tI (C a) = C a from rename_C _ _, sub_self]
      exact zero_mem _
    | add a b ha hb =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem ha hb
    | mul_X a v ha =>
      have hv : X v - tI (ρ (X v)) ∈ Ideal.span (Set.range (graphList p T₁ T₂ lift)) := by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) v
        · refine Ideal.subset_span ⟨Fin.natAdd _ i, ?_⟩
          rw [graphList, Fin.append_right]
          simp only [ρ, aeval_X, Fin.append_left, tI]
        · rw [show ρ (X (Fin.natAdd _ j)) = X j by simp only [ρ, aeval_X, Fin.append_right],
            show tI (X j) = X (Fin.natAdd _ j) from rename_X _ _, sub_self]
          exact zero_mem _
      have : a * X v - tI (ρ (a * X v)) =
          (a - tI (ρ a)) * X v + tI (ρ a) * (X v - tI (ρ (X v))) := by
        rw [map_mul, map_mul]; ring
      rw [this]
      exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hv)
  refine le_antisymm hgen fun z hz ↦ ?_
  have h0 : graphAug p T₁ T₂ f (tI (ρ z)) = 0 := by
    have h1 := hgen (hsub z)
    rw [graphIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub] at h1
    rw [graphIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hz
    rw [hz, zero_sub, neg_eq_zero] at h1
    exact h1
  rw [graphAug_target] at h0
  have hρ : ρ z ∈ RingHom.ker (epsAt p T₂.toPolynomialPresentation).toRingHom := h0
  rw [s4a_ker_epsAt] at hρ
  have ht : tI (ρ z) ∈ Ideal.span (Set.range (graphList p T₁ T₂ lift)) := by
    have := Ideal.mem_map_of_mem tI hρ
    rw [Ideal.map_span] at this
    refine Ideal.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨Fin.castAdd _ k, by rw [graphList, Fin.append_left]⟩
  rw [← sub_add_cancel z (tI (ρ z))]
  exact add_mem (hsub z) ht

private theorem s4a_graphList_regular (lift : Fin T₁.vars → Pₚ[T₂.vars])
    (hlift : ∀ i, epsAt p T₂.toPolynomialPresentation (lift i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
    Ideal.span (Set.range (graphList p T₁ T₂ lift)) = graphIdeal p T₁ T₂ f ∧
      RingTheory.Sequence.IsRegular Pₚ[T₁.vars + T₂.vars] (List.ofFn (graphList p T₁ T₂ lift)) := by
  have hspan := s4a_span_graphList p T₁ T₂ f lift hlift
  refine ⟨hspan, ⟨?_, ?_⟩⟩
  · let Ψ : Pₚ[T₁.vars + T₂.vars] ≃ₐ[Sp p] MvPolynomial (Fin T₁.vars) Pₚ[T₂.vars] :=
      (renameEquiv (Sp p) finSumFinEquiv.symm).trans (sumAlgEquiv (Sp p) _ _)
    have hΨx : ∀ i, Ψ (X (Fin.castAdd T₂.vars i)) = X i := fun i ↦ by
      simp [Ψ, finSumFinEquiv_symm_apply_castAdd, sumAlgEquiv_X_inl]
    have hΨt : ∀ b, Ψ (targetInclusion p T₁ T₂ b) = C b := by
      have : Ψ.toAlgHom.comp (targetInclusion p T₁ T₂) =
          IsScalarTower.toAlgHom (Sp p) Pₚ[T₂.vars] (MvPolynomial (Fin T₁.vars) Pₚ[T₂.vars]) :=
        algHom_ext fun j ↦ by
          simp [Ψ, targetInclusion, finSumFinEquiv_symm_apply_natAdd, sumAlgEquiv_X_inr,
            MvPolynomial.algebraMap_eq]
      exact fun b ↦ AlgHom.congr_fun this b
    have hl : (List.ofFn (graphList p T₁ T₂ lift)).map Ψ =
        List.ofFn (Fin.append (fun k ↦ C (toSp p _ (T₂.data.equation k)))
          (fun i ↦ (X i - C (lift i) : MvPolynomial (Fin T₁.vars) Pₚ[T₂.vars]))) := by
      rw [List.map_ofFn]
      congr 1
      funext k
      refine Fin.addCases (fun k ↦ ?_) (fun i ↦ ?_) k
      · simp only [Function.comp_apply, graphList, Fin.append_left, hΨt]
      · simp only [Function.comp_apply, graphList, Fin.append_right, map_sub, hΨt, hΨx]
    have hreg := s4a_C_append_X_sub_weaklyRegular _ (fun i ↦ lift i)
      (s4a_C_append_X_weaklyRegular T₁.vars _ (s4a_equation_toSp_weaklyRegular p T₂))
    rw [← hl] at hreg
    exact (AddEquiv.isWeaklyRegular_congr (e := Ψ.toAddEquiv)
      (as := List.ofFn (graphList p T₁ T₂ lift)) (bs := (List.ofFn (graphList p T₁ T₂ lift)).map Ψ)
      (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun r _ x ↦ map_mul Ψ r x))).mpr hreg
  · have hof : Ideal.ofList (List.ofFn (graphList p T₁ T₂ lift)) =
        Ideal.span (Set.range (graphList p T₁ T₂ lift)) :=
      congrArg Ideal.span (Set.ext fun a ↦ List.mem_ofFn' _ a)
    have := s4a_nontrivial_tensor p T₂
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hof, hspan]
    intro htop
    have h1 : (1 : Pₚ[T₁.vars + T₂.vars]) ∈ graphIdeal p T₁ T₂ f := htop ▸ Submodule.mem_top
    rw [graphIdeal, RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1

private theorem s4a_koszul_quotient {k : ℕ} (c : Fin k → S)
    (hc : RingTheory.Sequence.IsWeaklyRegular S (List.ofFn c))
    (lift : Fin T₁.vars → Pₚ[T₂.vars])
    (hlift : ∀ i, epsAt p T₂.toPolynomialPresentation (lift i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
    Koszul.IsKoszulRegular (fun j ↦ Ideal.Quotient.mk
      (Ideal.span (Set.range fun i ↦ algebraMap S Pₚ[T₁.vars + T₂.vars] (c i)))
      (graphList p T₁ T₂ lift j)) := by
  set A := Pₚ[T₁.vars + T₂.vars]
  let cA : Fin k → A := fun i ↦ algebraMap S A (c i)
  have := s4a_flat_poly p (T₁.vars + T₂.vars)
  have hcA : Koszul.IsKoszulRegular cA :=
    Koszul.isKoszulRegular_map_of_flat c (s4a_koszul_of_weaklyRegular c hc)
  obtain ⟨hspan, hreg⟩ := s4a_graphList_regular p T₁ T₂ f lift hlift
  -- weak regularity of `graphList ++ cA`
  have hweak : RingTheory.Sequence.IsWeaklyRegular A
      (List.ofFn (Fin.append (graphList p T₁ T₂ lift) cA)) := by
    rw [List.ofFn_fin_append, RingTheory.Sequence.isWeaklyRegular_append_iff]
    refine ⟨hreg.toIsWeaklyRegular, ?_⟩
    have hI : (Ideal.ofList (List.ofFn (graphList p T₁ T₂ lift)) • ⊤ : Submodule A A) =
        RingHom.ker (graphAug p T₁ T₂ f).toRingHom := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact (congrArg Ideal.span (Set.ext fun a ↦ List.mem_ofFn' _ a)).trans hspan
    let E := (Ideal.quotEquivOfEq hI).trans
      (Ideal.quotientKerAlgEquivOfSurjective (graphAug_surjective p T₁ T₂ f)).toRingEquiv
    have := T₂.data.smooth
    have := s4a_flat_tensor p (R := R₂)
    have hR : RingTheory.Sequence.IsWeaklyRegular (Sp p ⊗[S] R₂) (List.ofFn c) :=
      ((TensorProduct.rid S (Sp p ⊗[S] R₂)).isWeaklyRegular_congr _).mp
        hc.isWeaklyRegular_lTensor
    refine (E.toAddEquiv.isWeaklyRegular_congr ?_).mpr hR
    refine List.forall₂_iff_get.mpr ⟨by simp, fun j h₁ h₂ x ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul]
    change E (Ideal.Quotient.mk _ (cA _) * Ideal.Quotient.mk _ x) = _
    refine (map_mul E _ _).trans (Eq.trans ?_ (Algebra.smul_def _ _).symm)
    congr 1
    change graphAug p T₁ T₂ f (algebraMap S A (c _)) = _
    rw [IsScalarTower.algebraMap_apply S (Sp p) A, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  have happ : Koszul.IsKoszulRegular (Fin.append cA (graphList p T₁ T₂ lift)) := by
    refine (Koszul.regularity_of_generators_of_eq_span_range _ _ rfl).2.2
      ⟨_, ?_, s4a_koszul_cast (Nat.add_comm _ _) _ (s4a_koszul_of_weaklyRegular _ hweak)⟩
    have hr : ∀ {m n : ℕ} (a : Fin m → A) (b : Fin n → A),
        Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
      intro m n a b
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
        · exact Or.inl ⟨i, (Fin.append_left a b i).symm⟩
        · exact Or.inr ⟨i, (Fin.append_right a b i).symm⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨Fin.castAdd n i, Fin.append_left a b i⟩
        · exact ⟨Fin.natAdd m i, Fin.append_right a b i⟩
    have hs : ∀ {m n : ℕ} (h : m = n), Function.Surjective (Fin.cast h) :=
      fun h i ↦ ⟨Fin.cast h.symm i, Fin.ext rfl⟩
    rw [(hs _).range_comp, hr, hr, Set.union_comm]
  exact Koszul.koszulRegular_quotient_of_koszulRegular_append cA _ hcA happ

end GraphRegular

/-- Paper: Complete Lemma A.4.1.3, p. 506. For lifts `x̃` of `f(ε₁(x))` the list (A.4.1.3) generates the graph
ideal and is a regular sequence in `P_f`, including properness of the quotient. -/
theorem graphList_regular (lift : Fin T₁.vars → Pₚ[T₂.vars])
    (hlift : ∀ i, epsAt p T₂.toPolynomialPresentation (lift i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
    Ideal.span (Set.range (graphList p T₁ T₂ lift)) = graphIdeal p T₁ T₂ f ∧
      RingTheory.Sequence.IsRegular Pₚ[T₁.vars + T₂.vars] (List.ofFn (graphList p T₁ T₂ lift)) :=
  s4a_graphList_regular p T₁ T₂ f lift hlift

/-- Paper: Complete Lemma A.4.1.3, p. 506. The Koszul complex of the list (A.4.1.3) remains exact in positive
degrees after reduction modulo `h`. -/
theorem graphList_koszul_mod_h (lift : Fin T₁.vars → Pₚ[T₂.vars])
    (hlift : ∀ i, epsAt p T₂.toPolynomialPresentation (lift i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
    Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk
      (Ideal.span {algebraMap S Pₚ[T₁.vars + T₂.vars] h}) (graphList p T₁ T₂ lift k)) := by
  have hc : RingTheory.Sequence.IsWeaklyRegular S (List.ofFn fun _ : Fin 1 ↦ Masullo.ADII.h) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact (IsRegular.of_ne_zero s4a_h_ne_zero).isSMulRegular
  have := s4a_koszul_quotient p T₁ T₂ f _ hc lift hlift
  rwa [Set.range_const] at this


/-- Paper: Complete Lemma A.4.1.3, p. 506. The Koszul complex of the list (A.4.1.3) remains exact in positive
degrees after reduction modulo `(p, h)`. -/
theorem graphList_koszul_mod_ph (lift : Fin T₁.vars → Pₚ[T₂.vars])
    (hlift : ∀ i, epsAt p T₂.toPolynomialPresentation (lift i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
    Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk
      (phIdeal p Pₚ[T₁.vars + T₂.vars]) (graphList p T₁ T₂ lift k)) := by
  have hpS : Prime ((p.val : ℕ) : S) := by
    rw [← map_natCast Polynomial.C, Polynomial.prime_C_iff]
    exact Nat.prime_iff_prime_int.mp p.property
  have hc : RingTheory.Sequence.IsWeaklyRegular S
      (List.ofFn ![((p.val : ℕ) : S), Masullo.ADII.h]) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨(IsRegular.of_ne_zero hpS.ne_zero).isSMulRegular, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun g hg ↦ ?_
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hg
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ?_
    have hdvd : ((p.val : ℕ) : S) ∣ Masullo.ADII.h * g :=
      ⟨y, by simpa only [smul_eq_mul] using hy.symm⟩
    rcases hpS.dvd_or_dvd hdvd with hd | ⟨z, rfl⟩
    · exfalso
      obtain ⟨q, hq⟩ := hd
      have := congrArg (fun r : S ↦ r.coeff 1) hq
      simp only [Masullo.ADII.h, Polynomial.coeff_sub, Polynomial.coeff_X_one,
        Polynomial.coeff_one, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul] at this
      exact (Nat.prime_iff_prime_int.mp p.property).not_isUnit
        (isUnit_of_dvd_one ⟨q.coeff 1, by simpa using this⟩)
    · exact ⟨z, Submodule.mem_top, rfl⟩
  have := s4a_koszul_quotient p T₁ T₂ f _ hc lift hlift
  have hr : Set.range (fun i ↦ algebraMap S Pₚ[T₁.vars + T₂.vars]
      (![((p.val : ℕ) : S), Masullo.ADII.h] i)) =
      {((p.val : ℕ) : Pₚ[T₁.vars + T₂.vars]), algebraMap S _ Masullo.ADII.h} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (map_natCast _ _)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, map_natCast _ _⟩
      · exact ⟨1, rfl⟩
  rwa [hr] at this


-- Lemma 4.1.3 also claims the same conclusions for the graph of any finite string of composable
-- maps; that form is stated as `AffineDiagram.idealAt_regular` in `Sec4g` (§4.2, Definition 4.2.3).

/-- Paper: Complete Lemma A.4.1.3, p. 506. Lifts as in Lemma 4.1.3 exist, since `ε₂` is surjective. -/
theorem exists_graphLift : ∃ lift : Fin T₁.vars → Pₚ[T₂.vars], ∀ i,
    epsAt p T₂.toPolynomialPresentation (lift i) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i)) :=
  ⟨fun _ ↦ (s4a_epsAt_surjective p T₂.toPolynomialPresentation _).choose,
    fun _ ↦ (s4a_epsAt_surjective p T₂.toPolynomialPresentation _).choose_spec⟩

/-- Paper: Complete Definition A.4.1.2, p. 506. Joint non-vacuity: the graph of the identity of the
polynomial line, for a framed presentation with one normal variable, has a proper
nonzero graph ideal and a nonempty regular list. -/
theorem graph_witness : ∃ T : FramedPresentation (Graph.identityChart 1),
    graphIdeal p T T (AlgHom.id S _) ≠ ⊥ ∧ graphIdeal p T T (AlgHom.id S _) ≠ ⊤ ∧
      0 < T.data.arity := by
  have hp := s4a_nontrivial_Sp p
  obtain ⟨T, hT⟩ := FramedPresentation.exists_of_chart (Graph.identityChart 1)
  refine ⟨T, ?_, ?_, hT⟩
  · have hv : 0 < T.vars := by
      have := Fintype.card_congr T.auxiliary
      rw [Fintype.card_fin] at this
      have h2 := Fintype.card_subtype_le (fun j : Fin T.vars ↦ j ∉ Set.range T.coord)
      rw [Fintype.card_fin] at h2
      omega
    let i : Fin T.vars := ⟨0, hv⟩
    have hne : (Fin.castAdd T.vars i : Fin (T.vars + T.vars)) ≠ Fin.natAdd T.vars i := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd, i] at this
      omega
    intro hbot
    have hmem : (MvPolynomial.X (Fin.castAdd T.vars i) - MvPolynomial.X (Fin.natAdd T.vars i) :
        Pₚ[T.vars + T.vars]) ∈ graphIdeal p T T (AlgHom.id S _) := by
      rw [graphIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
        graphAug, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Fin.append_left, Fin.append_right,
        AlgHom.id_apply, sub_self]
    rw [hbot, Ideal.mem_bot, sub_eq_zero] at hmem
    exact hne (MvPolynomial.X_injective hmem)
  · intro htop
    let ψ : Sp p ⊗[S] P[1] →ₐ[Sp p] Sp p :=
      (Algebra.TensorProduct.rid S (Sp p) (Sp p)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p))
          (MvPolynomial.aeval (fun _ ↦ (0 : S))))
    have h1 : (1 : Pₚ[T.vars + T.vars]) ∈ graphIdeal p T T (AlgHom.id S _) :=
      htop ▸ Submodule.mem_top
    rw [graphIdeal, RingHom.mem_ker, map_one] at h1
    have := congrArg ψ h1
    rw [map_one, map_zero] at this
    exact one_ne_zero this

end Graph

end Masullo.ADI.Primewise
