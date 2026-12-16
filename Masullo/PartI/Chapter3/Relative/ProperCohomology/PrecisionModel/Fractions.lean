module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Transition
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.FractionRing

/-! Complete I.3.5.5.1, p. 108. Rationalizing the principal quotients
of modules. Clearing denominators keeps possible integral torsion. -/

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

section
variable (N : ModuleCat.{0} P)
section
variable {T : Type} [CommRing T] (s : P →+* T)

/-- An integer multiple comes from the module before localization. -/
theorem rat_denominator
    (hl : letI := s.toAlgebra; IsLocalization
      (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)) T) (y : ↥(M[s,N])) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ x : N, k • y = gen s N x := by
  let D := Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)
  let : Algebra P T := s.toAlgebra
  let g := TensorProduct.mk P (T) N 1
  have : IsLocalization D (T) := hl
  have : IsLocalizedModule D g := IsLocalization.tensorProduct_isLocalizedModule (M := ↥N) D (T)
  obtain ⟨⟨x, ⟨s, k, hk, rfl⟩⟩, h⟩ := IsLocalizedModule.surj D g y
  refine ⟨k, mem_nonZeroDivisors_iff_ne_zero.mp hk, x, ?_⟩
  let z : T ⊗[P] N := y
  change algebraMap ℤ P k • z = g x at h
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_smul_eq_zsmul] at h
  exact h

/-- A class killed by rationalization is killed by a nonzero integer. -/
theorem rat_zero
    (hl : letI := s.toAlgebra; IsLocalization
      (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)) T) (x : N) (hx : gen s N x = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ k • x = 0 := by
  let D := Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)
  let : Algebra P T := s.toAlgebra
  let g := TensorProduct.mk P (T) N 1
  have : IsLocalization D (T) := hl
  have : IsLocalizedModule D g := IsLocalization.tensorProduct_isLocalizedModule (M := ↥N) D (T)
  obtain ⟨⟨s, k, hk, rfl⟩, h⟩ := (IsLocalizedModule.eq_zero_iff D g).mp (show g x = 0 from hx)
  refine ⟨k, mem_nonZeroDivisors_iff_ne_zero.mp hk, ?_⟩
  change algebraMap ℤ P k • x = 0 at h
  simpa only [algebraMap_int_eq, eq_intCast, Int.cast_smul_eq_zsmul] using h

end

private theorem rat_loc (P : Type) [CommRing P] :
    letI := (algebraMap P (P ⊗[ℤ] ℚ)).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid P (nonZeroDivisors ℤ)) (P ⊗[ℤ] ℚ) := by
  rw [toAlgebra_algebraMap]
  exact IsLocalization.tensor ℚ _

private theorem quo_zero (n : ℕ) (x : N) (hx : gen (π[n]) N x = 0) :
    ∃ z : N, t ^ n • z = x := by
  let e := TensorProduct.quotTensorEquivQuotSMul N (Ideal.span (singleton t : Set P) ^ n)
  have he : Submodule.Quotient.mk (p := (Ideal.span (singleton t : Set P) ^ n) • (⊤ : Submodule P N)) x = 0 :=
    (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (Ideal.span (singleton t : Set P) ^ n) x).symm.trans
      ((congrArg e hx).trans (map_zero e))
  rw [Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at he
  simpa only [Submodule.mem_top, true_and] using he

private theorem quo_surj (n : ℕ) : Function.Surjective (gen (π[n]) N) := by
  intro y
  induction y using gen_induction (π[n]) N with
  | ht b x =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a • x, gen_smul _ _ a x⟩
  | ha x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩

end

variable (N : ModuleCat.{0} P)

theorem denominator (n : ℕ) (y : ↥(M[f[n],N])) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ x : N, k • y = gen (f[n]) N x := by
  let e := (ModuleCat.extendScalarsComp (π[n]) (algebraMap (Q[n]) (B[n]))).app N
  obtain ⟨k, hk, x, hx⟩ := rat_denominator _ _ (rat_loc (Q[n])) (e.hom y)
  obtain ⟨a, rfl⟩ := quo_surj t N n x
  refine ⟨k, hk, a, e.toLinearEquiv.injective ?_⟩
  rw [map_zsmul]
  exact hx.trans (ModuleCat.extendScalarsComp_hom_app_one_tmul (π[n])
    (algebraMap (Q[n]) (B[n])) N a).symm

theorem denominator_zero (n : ℕ) (x : N) (hx : gen (f[n]) N x = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ z : N, t ^ n • z = k • x := by
  let e := (ModuleCat.extendScalarsComp (π[n]) (algebraMap (Q[n]) (B[n]))).app N
  have he : gen (algebraMap (Q[n]) (B[n])) (M[π[n],N]) (gen (π[n]) N x) = 0 :=
    (ModuleCat.extendScalarsComp_hom_app_one_tmul (π[n])
      (algebraMap (Q[n]) (B[n])) N x).symm.trans ((congrArg e.hom hx).trans (map_zero _))
  obtain ⟨k, hk, h⟩ := rat_zero _ _ (rat_loc (Q[n])) _ he
  exact ⟨k, hk, quo_zero t N n _ ((map_zsmul _ _ _).trans h)⟩

end Masullo.ADII.Scholze.RelativeTotal.Precision
