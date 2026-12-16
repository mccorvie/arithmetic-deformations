module

public import Masullo.AppendixA.Relative.Construction.IntegralFractions

/-! Complete A.7.3.6. Kernel and annihilator calculations after
inverting a fixed integer, adapted from PrecisionModel.Layers. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.FiniteLayer

open CategoryTheory Masullo.ADII.Scholze
open RelativeTotal.Precision (lower down_gen down_smul)
open scoped TensorProduct Pointwise
open RelFrame.Precision (gen gen_smul gen_induction map_gen)

variable {P : Type} [CommRing P] (t : P) (l : ℕ)
local notation "Q[" n "]" => P ⧸ (Ideal.span (singleton t : Set P) ^ n)
local notation "B[" n "]" => Localization.Away (l : Q[n])
local notation "π[" n "]" => Ideal.Quotient.mk (Ideal.span (singleton t : Set P) ^ n)
local notation "f[" n "]" => RingHom.comp (algebraMap (Q[n]) (B[n])) (π[n])
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

theorem nil_pow (n : ℕ) : (f[n]) (t ^ n) = 0 := by
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n), map_zero]

private theorem cancel_int (n : ℕ) (N : ModuleCat.{0} P) (k : ℤ) (hk : k ∈ Submonoid.powers (l : ℤ)) :
    Function.Bijective (fun x : ↥(M[f[n],N]) => k • x) := by
  have h : IsUnit (k : B[n]) := by
    obtain ⟨j,rfl⟩ := hk
    have hu : IsUnit (algebraMap (Q[n]) (B[n]) (l : Q[n])) := IsLocalization.Away.algebraMap_isUnit _
    rw [Int.cast_pow, Int.cast_natCast]
    rw [map_natCast] at hu
    exact hu.pow _
  simpa only [Int.cast_smul_eq_zsmul] using
    (h.smul_bijective : Function.Bijective (fun x : ↥(M[f[n],N]) => (k : B[n]) • x))

variable (N : ModuleCat.{0} P) (m n : ℕ)

theorem reduce_surj (p : ↥(M[f[m],N]) →+ ↥(M[f[n],N]))
    (hp : ∀ x, p (gen (f[m]) N x) = gen (f[n]) N x) :
    Function.Surjective p := by
  intro y
  obtain ⟨k, hk, x, hx⟩ := denominator t l N n y
  obtain ⟨z, hz⟩ := (cancel_int t l m N k hk).2 (gen (f[m]) N x)
  refine ⟨z, (cancel_int t l n N k hk).1 ?_⟩
  change k • p z = k • y
  change k • z = _ at hz
  rw [← map_zsmul, hz, hp, hx]

theorem reduce_ker (p : ↥(M[f[m],N]) →+ ↥(M[f[n],N]))
    (hp : ∀ x, p (gen (f[m]) N x) = gen (f[n]) N x)
    (y : ↥(M[f[m],N])) : p y = 0 ↔ ∃ z, (f[m]) (t ^ n) • z = y := by
  constructor
  · intro hy
    obtain ⟨k, hk, x, hx⟩ := denominator t l N m y
    obtain ⟨w, hl, a, ha⟩ := denominator_zero t l N n x
      (by rw [← hp, ← hx, map_zsmul, hy, smul_zero])
    obtain ⟨z, hz⟩ := (cancel_int t l m N (w*k) (Submonoid.mul_mem _ hl hk)).2 (gen (f[m]) N a)
    refine ⟨z, (cancel_int t l m N (w*k) (Submonoid.mul_mem _ hl hk)).1 ?_⟩
    change (w*k) • ((f[m]) (t ^ n) • z) = (w*k) • y
    change (w*k) • z = _ at hz
    rw [smul_comm, hz, ← gen_smul, ha, map_zsmul, ← hx, mul_smul]
  · rintro ⟨z, rfl⟩
    obtain ⟨k, hk, x, hx⟩ := denominator t l N m z
    apply (cancel_int t l n N k hk).1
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
    obtain ⟨k, hk, x, hx⟩ := denominator t l N (m+1) y
    have he : gen (f[m+1]) N (t ^ m • x) = 0 := by
      rw [gen_smul, ← hx, smul_comm, hy, smul_zero]
    obtain ⟨w, hl, z, hz⟩ := denominator_zero t l N (m+1) _ he
    rw [pow_succ, mul_smul, smul_comm w] at hz
    have hb : t • z = w • x := power_injective t N ht m hz
    apply (cancel_int t l 1 N (w*k) (Submonoid.mul_mem _ hl hk)).1
    change (w*k) • a y = (w*k) • (0 : ↥(M[f[1],N]))
    have hnil : (f[1]) t = 0 := by simpa only [pow_one] using nil_pow t l 1
    rw [mul_smul, ← map_zsmul, hx, ha, ← map_zsmul, ← hb, gen_smul, hnil, zero_smul, smul_zero]
  · intro hy
    obtain ⟨z, rfl⟩ := (reduce_ker t l N _ _ a ha y).mp hy
    rw [pow_one, ← mul_smul, ← map_mul, ← pow_succ, nil_pow, zero_smul]

end Masullo.ADI.Scholze.Construction.FiniteLayer
