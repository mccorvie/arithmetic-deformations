module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Weights
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7848.
A cleared Jackson chain rule on polynomial coefficients. The telescoping
calculation works even if a presentation coordinate is a zero divisor. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) (i : Fin e)
local notation "T" => U.coeff
local notation "Y" => U.polynomial (MvPolynomial.X i)
local notation "γ" => shift U i
local notation "D" => U.partialOp i
local notation "H" => algebraMap S T h
local notation "q" => algebraMap S T Polynomial.X
local notation "δ(" m ")" => geometric m γ

private theorem D_one : D 1 = 0 := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  let L := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let B := U.toAmbient.Bf U.J
  let P := MvPolynomial (Fin e) S
  have hp (p : P) : D (U.polynomial p) = U.polynomial (jacksonPolynomial i p) := by
    change c.jacksonCcD U.toric i (L.HSystem.of (algebraMap P (completed B) p)) =
      L.HSystem.of (algebraMap P (completed B) (jacksonPolynomial i p))
    rw [c.jacksonCcD_of, c.jacksonD_coeff]
  have he := hp (MvPolynomial.X i ^ 0)
  rw [jacksonPolynomial_X_pow, pow_zero, map_one, qInt_eq_sum, Finset.range_zero,
    Finset.sum_empty, map_zero, zero_mul, map_zero] at he
  exact he

private theorem shift_mul (x y : T) : γ (x * y) = γ x * γ y := by
  rw [shift_apply, partial_mul, shift_apply, shift_apply]
  simp only [Algebra.smul_def]
  ring

private theorem shift_one : γ 1 = 1 := by
  rw [shift_apply, D_one, mul_zero, smul_zero, add_zero]

private theorem pow_mul (m : ℕ) (x y : T) : (γ ^ m) (x * y) = (γ ^ m) x * (γ ^ m) y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, shift_mul]; rfl

private theorem pow_one (m : ℕ) : (γ ^ m) 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, shift_one]

private theorem pow_var (m : ℕ) : (γ ^ m) Y = q ^ m * Y := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, shift_apply U i Y, partial_variable, ite_eq_left rfl, mul_one,
      map_add, map_smul, ih, Algebra.smul_def, show h = Polynomial.X - 1 from rfl, map_sub,
      map_one, pow_succ]
    ring

private theorem geom_succ (m : ℕ) (x : T) :
    δ(m+1) x = δ(m) x + q ^ m * (γ ^ m) x := by
  rw [geometric, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.smul_apply,
    Algebra.smul_def, map_pow]
  rfl

private theorem telescope (m : ℕ) (x : T) :
    (γ ^ m) x = x + H * Y * δ(m) (D x) := by
  induction m with
  | zero => simp only [geometric, pow_zero, Finset.range_zero, Finset.sum_empty,
      LinearMap.zero_apply, mul_zero, add_zero]; rfl
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, shift_apply, map_add, map_smul, pow_mul, pow_var, ih,
      geom_succ, Algebra.smul_def]
    ring

private theorem geom_partial_mul (m : ℕ) (x y : T) :
    δ(m) (D (x * y)) = δ(m) (D x) * y + (γ ^ m) x * δ(m) (D y) := by
  induction m with
  | zero => simp only [geometric, Finset.range_zero, Finset.sum_empty, LinearMap.zero_apply,
      zero_mul, mul_zero, add_zero]
  | succ m ih =>
    rw [geom_succ, ih, partial_mul, map_add, pow_mul, pow_mul, geom_succ, geom_succ,
      pow_succ (γ), mul_apply_eq_comp, shift_apply, map_add, map_smul, pow_mul, pow_var,
      telescope U i m y, Algebra.smul_def]
    ring

/-- Completed scalar map with the underlying toric ring as codomain. -/
@[expose] def baseMap : Sh →+* T := algebraMap Sh (coefficient U)

/-- Every S-linear operator on the toric coefficients respects the
completed scalar map of §I.1.6.4. -/
theorem map_scalar (f : Module.End S T) (a : Sh) (x : T) :
    f (baseMap U a * x) =
      baseMap U a * f x := by
  let j : Sh →+* T := algebraMap Sh (coefficient U)
  let : Algebra Sh T := j.toAlgebra
  have : IsScalarTower S Sh T :=
    IsScalarTower.of_algebraMap_eq fun r => (Parameter.scalar_poly U r).symm
  let I := Ideal.span {h}
  have : IsAdicComplete I T := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := T) I T).mp
    rw [show I = Ideal.span {h} from rfl, Ideal.map_span, Set.image_singleton]
    exact Parameter.complete U
  have he (y : T) : j a * y = a • y := (Algebra.smul_def a y).symm
  apply AdicCompletion.of_injective I T
  have hs := AdicCompletion.of_smul (I := I) (Submodule.fg_span_singleton _) a (N := T)
  change AdicCompletion.of I T (f (j a * x)) = AdicCompletion.of I T (j a * f x)
  rw [he, he, ← AdicCompletion.map_of, hs, map_smul, AdicCompletion.map_of, hs]

variable (b : ℤ) (s : IntegralOp U (qPow b))

/-- Evaluation of a substituted polynomial scalar through the completed base. -/
theorem scalar_apply (r : S) :
    s.s (algebraMap S T r) = baseMap U (qPow b (algebraMap S Sh r)) := by
  exact (congrArg s.s (Parameter.scalar_poly U r).symm).trans (s.scalar _)

private theorem q_subst :
    ∃ u : Tˣ, ↑u = q ∧ s.s q = ↑(u ^ b) := by
  obtain ⟨hq, he⟩ := qPow_X b
  let j : Sh →+* T := algebraMap Sh (coefficient U)
  refine ⟨Units.map j.toMonoidHom hq.unit, Parameter.scalar_poly U Polynomial.X, ?_⟩
  rw [scalar_apply, he, ← map_zpow]
  rfl

private theorem geom_h (m : ℕ) :
    H * algebraMap S T (qInt m) = q ^ m - 1 := by
  have he : h * qInt m = Polynomial.X ^ m - 1 := by
    rw [qInt_eq_sum, mul_comm]
    exact geom_sum_mul Polynomial.X m
  rw [← map_mul, he, map_sub, map_pow, map_one]

private theorem subst_h_pos (m : ℕ) (p : IntegralOp U (qPow m)) :
    p.s H = H * algebraMap S T (qInt m) := by
  obtain ⟨u, hu, hp⟩ := q_subst U m p
  rw [geom_h, show h = Polynomial.X - 1 from rfl, map_sub, map_one, map_sub, map_one, hp,
    zpow_natCast, Units.val_pow_eq_pow_val, hu]

private theorem subst_h_neg (m : ℕ) (p : IntegralOp U (qPow (-(m : ℤ)))) :
    p.s H * q ^ m = -(H * algebraMap S T (qInt m)) := by
  obtain ⟨u, hu, hp⟩ := q_subst U (-(m : ℤ)) p
  rw [geom_h, show h = Polynomial.X - 1 from rfl, map_sub, map_one, map_sub, map_one, hp,
    zpow_neg, zpow_natCast, ← hu, ← Units.val_pow_eq_pow_val, sub_mul, one_mul,
    Units.inv_mul, neg_sub]

local notation "C(" m ")" => algebraMap S T (qInt m)

private theorem mul_pos (m : ℕ) (p : IntegralOp U (qPow m)) (x y : T)
    (hx : δ(m) (D (p.s x)) = C(m) * p.s (D x))
    (hy : δ(m) (D (p.s y)) = C(m) * p.s (D y)) :
    δ(m) (D (p.s (x*y))) = C(m) * p.s (D (x*y)) := by
  have he : p.s (γ x) = (γ ^ m) (p.s x) := by
    rw [shift_apply, Algebra.smul_def, map_add, map_mul, map_mul, p.fix,
      subst_h_pos, telescope, hx]
    ring
  rw [map_mul, geom_partial_mul, hx, hy, partial_mul, map_add, map_mul, map_mul, he]
  ring

private theorem mul_neg (m : ℕ) (p : IntegralOp U (qPow (-(m : ℤ)))) (x y : T)
    (hx : δ(m) (D (p.s x)) = C(m) * (γ ^ m) (p.s (D x)))
    (hy : δ(m) (D (p.s y)) = C(m) * (γ ^ m) (p.s (D y))) :
    δ(m) (D (p.s (x*y))) = C(m) * (γ ^ m) (p.s (D (x*y))) := by
  have hsc (z : T) : (γ ^ m) (p.s H * z) = p.s H * (γ ^ m) z := by
    rw [scalar_apply, map_scalar]
  have he : (γ ^ m) (p.s (γ y)) = p.s y := by
    rw [shift_apply, Algebra.smul_def, map_add, map_mul, map_mul, p.fix, map_add, hsc,
      pow_mul, pow_var, ← mul_assoc, ← mul_assoc, subst_h_neg, telescope U i m (p.s y), hy]
    ring
  rw [map_mul, geom_partial_mul, hx, hy, mul_comm x y, partial_mul, map_add, map_mul,
    map_mul, map_add, pow_mul, pow_mul, he]
  ring

/-- The difference of the two sides after clearing the geometric factor.
It is additive and semilinear before passing to any quotient. -/
def defect : T →+ T :=
  (δ(b.natAbs)).toAddMonoidHom.comp ((D).toAddMonoidHom.comp s.s.toRingHom.toAddMonoidHom) -
    (denominator b γ).toAddMonoidHom.comp (s.s.toRingHom.toAddMonoidHom.comp (D).toAddMonoidHom)

theorem defect_apply (x : T) :
    defect U i b s x =
      δ(b.natAbs) (D (s.s x)) - denominator b γ (s.s (D x)) := by rfl

theorem defect_scalar (r : S) (x : T) :
    defect U i b s (algebraMap S T r * x) = s.s (algebraMap S T r) * defect U i b s x := by
  have hd : D (algebraMap S T r * x) = algebraMap S T r * D x := by
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  rw [defect_apply, defect_apply, hd, map_mul s.s, map_mul s.s, scalar_apply, map_scalar,
    map_scalar, map_scalar, mul_sub]

private theorem defect_mul (x y : T) (hx : defect U i b s x = 0) (hy : defect U i b s y = 0) :
    defect U i b s (x*y) = 0 := by
  rw [defect_apply, sub_eq_zero, denominator, LinearMap.smul_apply, Algebra.smul_def] at hx hy ⊢
  cases b with
  | ofNat m =>
    have he : (-Int.ofNat m).toNat = 0 := Int.toNat_neg_natCast m
    rw [he, pow_zero, one_apply_eq_self] at hx hy ⊢
    exact mul_pos U i m s x y hx hy
  | negSucc m =>
    exact mul_neg U i (m+1) s x y hx hy

private theorem geom_one (m : ℕ) : δ(m) 1 = C(m) := by
  rw [geometric, LinearMap.sum_apply, qInt_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [LinearMap.smul_apply, pow_one, Algebra.smul_def, mul_one]

/-- Paper: Proposition I.3.5.2.2, p. 101. The cleared chain rule holds on
polynomials in all presentation variables for arbitrary integer exponents. -/
theorem defect_polynomial (p : MvPolynomial (Fin e) S) :
    defect U i b s (U.polynomial p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    change defect U i b s (algebraMap S T r) = 0
    have ho : defect U i b s 1 = 0 := by
      rw [defect_apply, map_one, D_one, map_zero, map_zero, map_zero, sub_zero]
    simpa only [mul_one, ho, mul_zero] using defect_scalar U i b s r 1
  | add p t hp ht => rw [map_add, map_add, hp, ht, add_zero]
  | mul_X p j hp =>
    rw [map_mul]
    refine defect_mul U i b s _ _ hp ?_
    rw [defect_apply, s.fix, partial_variable]
    split
    · rw [map_one s.s, geom_one, denominator, LinearMap.smul_apply, pow_one,
        Algebra.smul_def, mul_one, sub_self]
    · rw [map_zero, map_zero, map_zero, sub_zero]

end Masullo.ADII.Scholze.QPowerCech
