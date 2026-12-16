module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Fractions

/-! The two kernel calculations for the filtration by powers of h. The
source is allowed to have integral torsion and need only be h-regular. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory
open scoped TensorProduct Pointwise
open RelFrame.Precision (gen gen_smul gen_induction map_gen)

variable {P : Type} [CommRing P] (t : P)
local notation "Q[" n "]" => P ⧸ (Ideal.span (singleton t : Set P) ^ n)
local notation "B[" n "]" => (Q[n]) ⊗[ℤ] ℚ
local notation "π[" n "]" => Ideal.Quotient.mk (Ideal.span (singleton t : Set P) ^ n)
local notation "f[" n "]" => RingHom.comp (algebraMap (Q[n]) (B[n])) (π[n])
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

theorem nil_pow (n : ℕ) : (f[n]) (t ^ n) = 0 := by
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n), map_zero]

private theorem cancel_int (n : ℕ) (N : ModuleCat.{0} P) (k : ℤ) (hk : k ≠ 0) :
    Function.Bijective (fun x : ↥(M[f[n],N]) => k • x) := by
  let q : ℚ →+* B[n] := Algebra.TensorProduct.includeRight.toRingHom
  have h : IsUnit (k : B[n]) := by
    rw [← map_intCast q]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map q
  simpa only [Int.cast_smul_eq_zsmul] using
    (h.smul_bijective : Function.Bijective (fun x : ↥(M[f[n],N]) => (k : B[n]) • x))

variable (N : ModuleCat.{0} P) (m n : ℕ)

theorem reduce_surj (p : ↥(M[f[m],N]) →+ ↥(M[f[n],N]))
    (hp : ∀ x, p (gen (f[m]) N x) = gen (f[n]) N x) :
    Function.Surjective p := by
  intro y
  obtain ⟨k, hk, x, hx⟩ := denominator t N n y
  obtain ⟨z, hz⟩ := (cancel_int t m N k hk).2 (gen (f[m]) N x)
  refine ⟨z, (cancel_int t n N k hk).1 ?_⟩
  change k • p z = k • y
  change k • z = _ at hz
  rw [← map_zsmul, hz, hp, hx]

theorem reduce_ker (p : ↥(M[f[m],N]) →+ ↥(M[f[n],N]))
    (hp : ∀ x, p (gen (f[m]) N x) = gen (f[n]) N x)
    (y : ↥(M[f[m],N])) : p y = 0 ↔ ∃ z, (f[m]) (t ^ n) • z = y := by
  constructor
  · intro hy
    obtain ⟨k, hk, x, hx⟩ := denominator t N m y
    obtain ⟨l, hl, a, ha⟩ := denominator_zero t N n x
      (by rw [← hp, ← hx, map_zsmul, hy, smul_zero])
    obtain ⟨z, hz⟩ := (cancel_int t m N (l*k) (mul_ne_zero hl hk)).2 (gen (f[m]) N a)
    refine ⟨z, (cancel_int t m N (l*k) (mul_ne_zero hl hk)).1 ?_⟩
    change (l*k) • ((f[m]) (t ^ n) • z) = (l*k) • y
    change (l*k) • z = _ at hz
    rw [smul_comm, hz, ← gen_smul, ha, map_zsmul, ← hx, mul_smul]
  · rintro ⟨z, rfl⟩
    obtain ⟨k, hk, x, hx⟩ := denominator t N m z
    apply (cancel_int t n N k hk).1
    change k • p ((f[m]) (t ^ n) • z) = k • (0 : ↥(M[f[n],N]))
    rw [← map_zsmul, smul_comm, hx, ← gen_smul, hp, gen_smul, nil_pow, zero_smul, smul_zero]

private theorem power_injective (ht : IsSMulRegular N t) (k : ℕ) :
    IsSMulRegular N (t ^ k) := by
  induction k with
  | zero => intro x y h; simpa only [pow_zero, one_smul] using h
  | succ k ih =>
    intro x y h
    change t ^ (k+1) • x = t ^ (k+1) • y at h
    rw [pow_succ, mul_smul, mul_smul] at h
    exact ht (ih h)

theorem reduce_ann (ht : IsSMulRegular N t)
    (a : ↥(M[f[m+1],N]) →+ ↥(M[f[1],N]))
    (ha : ∀ x, a (gen (f[m+1]) N x) = gen (f[1]) N x)
    (y : ↥(M[f[m+1],N])) : (f[m+1]) (t ^ m) • y = 0 ↔ a y = 0 := by
  constructor
  · intro hy
    obtain ⟨k, hk, x, hx⟩ := denominator t N (m+1) y
    have he : gen (f[m+1]) N (t ^ m • x) = 0 := by
      rw [gen_smul, ← hx, smul_comm, hy, smul_zero]
    obtain ⟨l, hl, z, hz⟩ := denominator_zero t N (m+1) _ he
    rw [pow_succ, mul_smul, smul_comm l] at hz
    have hb : t • z = l • x := power_injective t N ht m hz
    apply (cancel_int t 1 N (l*k) (mul_ne_zero hl hk)).1
    change (l*k) • a y = (l*k) • (0 : ↥(M[f[1],N]))
    have hnil : (f[1]) t = 0 := by simpa only [pow_one] using nil_pow t 1
    rw [mul_smul, ← map_zsmul, hx, ha, ← map_zsmul, ← hb, gen_smul, hnil, zero_smul, smul_zero]
  · intro hy
    obtain ⟨z, rfl⟩ := (reduce_ker t N _ _ a ha y).mp hy
    rw [pow_one, ← mul_smul, ← map_mul, ← pow_succ, nil_pow, zero_smul]

end Masullo.ADII.Scholze.RelativeTotal.Precision
