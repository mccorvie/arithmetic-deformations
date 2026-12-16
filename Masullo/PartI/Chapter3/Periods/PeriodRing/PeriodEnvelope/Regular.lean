module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Adjunction
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Division
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Ideal.Span.Pair

/-! Regularity for the completed tensor of ADII Theorem 9.2.1, p. 24.
We first prove regularity of (p,h) on the original completed p-factor
using the integral special fibre. After flat base change, ξ divides the
image of h and the denominator reduces to ξ^p modulo p. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti RingTheory.Sequence
open scoped TensorProduct Pointwise

section Flat

private theorem pair_flat {B T : Type*} [CommRing B] [CommRing T]
    {x y : B} (h : IsWeaklyRegular B [x,y]) (f : B →+* T) (hf : f.Flat) :
    IsWeaklyRegular T [f x, f y] := by
  let := f.toAlgebra
  have : Module.Flat B T := hf
  exact h.of_flat (S := T)

private theorem pair_tensor {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (hf : (algebraMap R A).Flat) {x y : B}
    (h : IsWeaklyRegular B [x, y]) :
    let j := (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom
    IsWeaklyRegular (A ⊗[R] B) [j x, j y] := by
  intro j
  have : Module.Flat R A := RingHom.flat_algebraMap_iff.mp hf
  have h₁ : (algebraMap B (B ⊗[R] A)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  apply pair_flat h j
  have he : j = (Algebra.TensorProduct.comm R B A).toRingHom.comp
      (algebraMap B (B ⊗[R] A)) := RingHom.ext fun _ => rfl
  rw [he]
  exact h₁.comp (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R B A).bijective)

private theorem pair_denom {T : Type*} [CommRing T] {a b x : T} (h : IsWeaklyRegular T [a, b])
    (hx : x ∣ b) (n : ℕ) (c : T) : IsWeaklyRegular T [a, x ^ n + a * c] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have hr : IsSMulRegular (QuotSMulTop a T) x := by
    obtain ⟨y, hy⟩ := hx
    intro z w he
    apply h.2
    dsimp only at he ⊢
    rw [hy, mul_comm x, mul_smul, mul_smul, he]
  have hr' := hr.pow n
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at hr' ⊢
  intro z hz
  rw [smul_eq_mul, add_mul, mul_assoc a] at hz
  apply hr'
  exact (Ideal.add_mem_iff_left _ (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))).mp hz

private theorem bound_denom {T : Type*} [CommRing T] {a b x : T} (h : IsWeaklyRegular T [a, b])
    (hx : x ∣ b) {n : ℕ} (hn : n ≠ 0) (c : T) :
    DivisionBound (Ideal.span {a, x}) (x ^ n + a * c) := by
  apply (divisionBound_second (pair_denom h hx n c)).cofinal (k := 1 + n)
  · rw [Ideal.span_pair_add_left_mul, Ideal.span_insert, Ideal.span_insert a {x}]
    exact sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self x hn)) _
  · rw [Ideal.span_pair_add_left_mul]
    simpa only [pow_one] using Ideal.span_pair_pow_add_le_span_pow_pair a x 1 n

end Flat

local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes) {P : Type u} [CommRing P] [Algebra S P]
  {R : Type v} [CommRing R] [Algebra S R] (V : Setup P R)
local instance factRegular : Fact p.val.Prime := ⟨p.property⟩

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E

section Original

private theorem pair_original : IsWeaklyRegular V.B [parameter V.B, (p.val : V.B)] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨h_regular_B V, fun z hz => ?_⟩
  obtain ⟨e⟩ := integral_fiber V
  have hp := V.toPresentation.prime_regular_C (OrderRing.onB V) p
  let f := e.toRingHom.comp (reduction V.B 1)
  have hker : RingHom.ker f = Ideal.span {parameter V.B} := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff e.toRingHom e.injective]
    change Ideal.Quotient.mk (level (parameter V.B) 1) x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
  rw [← hker, RingHom.mem_ker] at hz ⊢
  apply hp
  change (p.val : V.toPresentation.C) * f z = (p.val : V.toPresentation.C) * 0
  rw [smul_eq_mul, map_mul, map_natCast] at hz
  rw [hz, mul_zero]

/-- The completed p-factor has weakly regular sequence (p,h), with h
given by the canonical Taylor algebra structure. -/
theorem factor_pair : IsWeaklyRegular F [(p.val : F), factorBase p V PowerSeries.X] := by
  let D := primeCompletion p V.B
  have hr : IsWeaklyRegular D [(p.val : D), parameter D] := by
    have he := completion_pair_swap (pair_original p V)
    dsimp only at he
    rw [map_natCast] at he
    exact he
  let e : D ≃ₐ[P] F := (V.primeFactorEquiv p).symm
  have he := pair_flat hr e.toRingHom (RingHom.Flat.of_bijective e.bijective)
  rw [map_natCast, show e.toRingHom (parameter D) = parameter F from e.commutes _] at he
  rw [factorBase_X]
  exact he

end Original

section Tensor

variable {A : Type*} [CommRing A] (ξ : A)

local notation "U" => A ⊗[Dp] F
local notation "i" => Algebra.TensorProduct.includeLeftRingHom (R := Dp) (A := A) (B := F)
local notation "j" => AlgHom.toRingHom (Algebra.TensorProduct.includeRight
  (R := Dp) (A := A) (B := F))
local notation "D" => AdicCompletion (tensorIdeal Dp p.val ξ F) U
local notation "l₁" => left Dp p.val ξ F

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A flat map of Taylor
coefficients with h in (ξ) gives the adic division estimate on the completed
tensor for any denominator congruent to ξ^p modulo p. -/
theorem denominator_bound (β : Dp →+* A) (hf : β.Flat)
    (hx : ξ ∣ β PowerSeries.X) (d : A) (hd : (p.val : A) ∣ d - ξ ^ p.val) :
    letI : Algebra Dp A := β.toAlgebra
    letI := (factorBase p V).toAlgebra
    DivisionBound (Ideal.span {(p.val : D), l₁ ξ}) (l₁ d) := by
  let : Algebra Dp A := β.toAlgebra
  let := (factorBase p V).toAlgebra
  have hpair : IsWeaklyRegular U [(p.val : U), i (β PowerSeries.X)] := by
    have he : i (β PowerSeries.X) = j (factorBase p V PowerSeries.X) :=
      RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := Dp) (A := A) (B := F)) PowerSeries.X
    rw [he, ← map_natCast j]
    exact pair_tensor (R := Dp) (A := A) (B := F) hf (factor_pair p V)
  have hu : DivisionBound (tensorIdeal Dp p.val ξ F) (i d) := by
    obtain ⟨c,hc⟩ := hd
    rw [sub_eq_iff_eq_add'.mp hc, map_add, map_pow, map_mul, map_natCast]
    exact bound_denom hpair (map_dvd i hx) p.property.ne_zero _
  have he : (tensorIdeal Dp p.val ξ F).map (algebraMap U D) =
      Ideal.span {(p.val : D), l₁ ξ} := by
    change Ideal.map (algebraMap U D) (Ideal.span {(p.val : U), i ξ}) = _
    rw [Ideal.map_span, Set.image_pair, map_natCast]
    rfl
  rw [← he]
  exact hu.completion (Submodule.fg_span (Set.toFinite _))

end Tensor
end Masullo.ADII.Scholze.PeriodEnvelope
