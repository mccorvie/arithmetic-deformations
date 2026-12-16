module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Transition
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.FractionRing

/-! Complete A.7.3.6. Clearing powers of a fixed integer after
reduction modulo a power of the parameter. Adapted from
RelativeTotal.Precision.Fractions. -/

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

section
variable (N : ModuleCat.{0} P)
section
variable {T : Type} [CommRing T] (s : P →+* T)
local notation "Loc" => T
local notation "loc" => s
local notation "powers" => Submonoid.powers (l : ℤ)

private theorem loc_denominator (hl : letI := s.toAlgebra; IsLocalization.Away (l : P) T)
    (y : ↥(M[loc,N])) :
    ∃ k ∈ powers, ∃ x : N, k • y = gen loc N x := by
  let := s.toAlgebra
  have : IsLocalization.Away (l : P) T := hl
  let S := Submonoid.powers (l : P)
  let g := TensorProduct.mk P (Loc) N 1
  have : IsLocalizedModule S g := IsLocalization.tensorProduct_isLocalizedModule (M := ↥N) S (Loc)
  obtain ⟨⟨x, ⟨_, j, rfl⟩⟩, h⟩ := IsLocalizedModule.surj S g y
  refine ⟨(l : ℤ)^j, ⟨j, rfl⟩, x, ?_⟩
  let z : (Loc) ⊗[P] N := y
  change (l : P)^j • z = g x at h
  change ((l : ℤ)^j) • z = g x
  rw [← Int.cast_smul_eq_zsmul P, Int.cast_pow, Int.cast_natCast]
  exact h

private theorem loc_zero (hl : letI := s.toAlgebra; IsLocalization.Away (l : P) T)
    (x : N) (hx : gen loc N x = 0) :
    ∃ k ∈ powers, k • x = 0 := by
  let := s.toAlgebra
  have : IsLocalization.Away (l : P) T := hl
  let S := Submonoid.powers (l : P)
  let g := TensorProduct.mk P (Loc) N 1
  have : IsLocalizedModule S g := IsLocalization.tensorProduct_isLocalizedModule (M := ↥N) S (Loc)
  obtain ⟨⟨_,j,rfl⟩, h⟩ := (IsLocalizedModule.eq_zero_iff S g).mp (show g x = 0 from hx)
  refine ⟨(l : ℤ)^j, ⟨j,rfl⟩, ?_⟩
  rw [← Int.cast_smul_eq_zsmul P, Int.cast_pow, Int.cast_natCast]
  exact h

end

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
    ∃ k ∈ Submonoid.powers (l : ℤ), ∃ x : N, k • y = gen (f[n]) N x := by
  let e := (ModuleCat.extendScalarsComp (π[n]) (algebraMap (Q[n]) (B[n]))).app N
  obtain ⟨k, hk, x, hx⟩ := loc_denominator l _ _ (by rw [toAlgebra_algebraMap]; infer_instance) (e.hom y)
  obtain ⟨a, rfl⟩ := quo_surj t N n x
  refine ⟨k, hk, a, e.toLinearEquiv.injective ?_⟩
  rw [map_zsmul]
  exact hx.trans (ModuleCat.extendScalarsComp_hom_app_one_tmul (π[n])
    (algebraMap (Q[n]) (B[n])) N a).symm

theorem denominator_zero (n : ℕ) (x : N) (hx : gen (f[n]) N x = 0) :
    ∃ k ∈ Submonoid.powers (l : ℤ), ∃ z : N, t ^ n • z = k • x := by
  let e := (ModuleCat.extendScalarsComp (π[n]) (algebraMap (Q[n]) (B[n]))).app N
  have he : gen (algebraMap (Q[n]) (B[n])) (M[π[n],N]) (gen (π[n]) N x) = 0 :=
    (ModuleCat.extendScalarsComp_hom_app_one_tmul (π[n])
      (algebraMap (Q[n]) (B[n])) N x).symm.trans ((congrArg e.hom hx).trans (map_zero _))
  obtain ⟨k, hk, h⟩ := loc_zero l _ _ (by rw [toAlgebra_algebraMap]; infer_instance) _ he
  exact ⟨k, hk, quo_zero t N n _ ((map_zsmul _ _ _).trans h)⟩

end Masullo.ADI.Scholze.Construction.FiniteLayer
