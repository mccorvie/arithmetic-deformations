module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.DualNumber

/-! A nonzero mixed coefficient in the third-order quotient with two dual variables. -/

noncomputable section
namespace Masullo.ADIV.Torus
open PowerSeries TrivSqZeroExt DualNumber

private theorem mixed {D : Type} [CommRing D] {t : D} (ht : t^2 ≠ 0) :
    (inlHom D[ε] D[ε] (inlHom D D t))^2 * (inlHom D[ε] D[ε] ε) * ε ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_mul]
  intro he
  have h := congrArg (fun z : D[ε][ε] => z.snd.snd) he
  change snd (snd (inl (inl (t^2) * ε : D[ε]) * ε : D[ε][ε])) = _ at h
  simp only [DualNumber.snd_mul, fst_inl,snd_inl, fst_eps,snd_eps,
    mul_one,zero_mul,add_zero,snd_zero] at h
  exact ht h

/-- Specialize the power series parameter to a nonzero second-order jet,
and supply the independent infinitesimals of the two scalings. -/
public theorem parameters :
    ∃ (K : Type) (_ : CommRing K) (_ : Algebra ℚ K)
      (β : PowerSeries (Localization.Away (2 : ℤ)) →+* K) (a b : K),
      β X ^ 3 = 0 ∧ a^2 = 0 ∧ b^2 = 0 ∧ β X ^ 2 * a * b ≠ 0 := by
  let I := Ideal.span {(X : PowerSeries ℚ)^3}
  let D := PowerSeries ℚ ⧸ I
  let φ := IsLocalization.Away.lift (S := Localization.Away (2 : ℤ)) (2 : ℤ) (g := algebraMap ℤ ℚ)
    (show IsUnit (algebraMap ℤ ℚ 2) by norm_num)
  let γ := (Ideal.Quotient.mk I).comp (PowerSeries.map φ)
  have he : γ X = Ideal.Quotient.mk I X := congrArg (Ideal.Quotient.mk I) (PowerSeries.map_X φ)
  have h₂ : γ X ^ 2 ≠ 0 := by
    rw [he,← map_pow,Ne,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    rintro ⟨z,hz⟩
    have h := congrArg (coeff 2) hz
    rw [coeff_X_pow_self,coeff_X_pow_mul',ite_eq_right (by decide : ¬ 3 ≤ 2)] at h
    exact one_ne_zero h
  have h₃ : γ X ^ 3 = 0 := by
    rw [he,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let i := inlHom D D
  let j := inlHom D[ε] D[ε]
  refine ⟨D[ε][ε],inferInstance,inferInstance,j.comp (i.comp γ),j ε,ε,?_,?_,
    eps_pow_two, mixed h₂⟩
  · rw [RingHom.comp_apply,RingHom.comp_apply,← map_pow,← map_pow,h₃,map_zero,map_zero]
  · rw [← map_pow,eps_pow_two,map_zero]

end Masullo.ADIV.Torus
