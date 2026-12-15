module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Coefficients
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Taylor
import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Invertible factors on relative exterior symbols

ADII v1, equation (9.3.1), p. 27. Complete, equation (I.3.5.5.2), p. 108.
The factor on the output of the ordinary partial in direction `i` is
the truncated sum of `h^k yᵢ^k ∂ᵢ^k/(k+1)!`. We retain the final
vanishing summand so that the constant term is present even at precision zero.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open CategoryTheory
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "H(" R ")" => algebraMap S Ah(R) h

namespace Precision
variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable (L : RelFrame d e R E)

private def coordMul (i : Fin e) : Module.End R E :=
  LinearMap.mul R E (L.y (MvPolynomial.X i))

private theorem coord_deriv {i j : Fin e} (hij : i ≠ j) :
    Commute (L.ordinary i).toLinearMap (coordMul L j) := by
  apply LinearMap.ext
  intro x
  change L.ordinary i (L.y (MvPolynomial.X j) * x) =
    L.y (MvPolynomial.X j) * L.ordinary i x
  rw [Derivation.leibniz, ordinary_param, ite_eq_right (Ne.symm hij), smul_zero, add_zero,
    smul_eq_mul]

private theorem deriv_comm (i j : Fin e) :
    Commute (L.ordinary i).toLinearMap (L.ordinary j).toLinearMap :=
  LinearMap.ext (L.ordinary_commute i j)

private def term (i : Fin e) (k : ℕ) : Module.End R E :=
  coordMul L i ^ k * (L.ordinary i).toLinearMap ^ k

private theorem term_apply (i : Fin e) (k : ℕ) (x : E) :
    term L i k x = L.y (MvPolynomial.X i) ^ k * (⇑(L.ordinary i))^[k] x := by
  have hm (n : ℕ) (v : E) : (coordMul L i ^ n) v = L.y (MvPolynomial.X i) ^ n * v := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_mul]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]
      rfl
  rw [term, mul_apply_eq_comp, hm, pow_apply_eq_iterate]
  rfl

private theorem deriv_term {i j : Fin e} (hij : i ≠ j) (k : ℕ) :
    Commute (L.ordinary i).toLinearMap (term L j k) :=
  ((coord_deriv L hij).pow_right k).mul_right ((deriv_comm L i j).pow_right k)

private theorem term_comm {i j : Fin e} (hij : i ≠ j) (k l : ℕ) :
    Commute (term L i k) (term L j l) := by
  have hm : Commute (coordMul L i) (coordMul L j) := by
    apply LinearMap.ext
    intro x
    exact mul_left_comm (L.y (MvPolynomial.X i)) (L.y (MvPolynomial.X j)) x
  have hx := (hm.pow_right l).mul_right ((coord_deriv L hij.symm).symm.pow_right l)
  exact (hx.pow_left k).mul_left ((deriv_term L hij l).pow_left k)

variable {B : Type} [CommRing B] (c : R →+* B) (q : ℚ →+* B) (z : B)
local notation "M" => ModuleCat.of R E
local notation "V" => Functor.obj (ModuleCat.extendScalars c) M

/-- Extend an endomorphism with the same scalar convention as `ModuleCat.extendScalars`. -/
def extendEnd : Module.End R E →+* Module.End B ↥(V) :=
  letI := c.toAlgebra
  (Module.End.baseChangeHom R B E).toRingHom

/-- An extended endomorphism acts on the second tensor factor of each generator. -/
theorem extendEnd_gen (u : Module.End R E) (x : E) :
    extendEnd c u (gen c M x) = gen c M (u x) :=
  map_gen c (ModuleCat.ofHom u) x

/-- The truncated Taylor factor acting on the output in direction `i`. -/
def factor (m : ℕ) (i : Fin e) : Module.End B ↥(V) :=
  ∑ k ∈ Finset.range (m + 1),
    (z ^ k * q ((k + 1).factorial : ℚ)⁻¹) • extendEnd c (term L i k)

private theorem factor_apply (m : ℕ) (i : Fin e) (v : ↥(V)) :
    factor L c q z m i v =
      ∑ k ∈ Finset.range (m + 1),
        (z ^ k * q ((k + 1).factorial : ℚ)⁻¹) • extendEnd c (term L i k) v := by
  simp only [factor, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Taylor expansion of the correction on a constant generator. -/
theorem factor_gen (m : ℕ) (i : Fin e) (x : E) :
    factor L c q z m i (gen c M x) = ∑ k ∈ Finset.range (m + 1),
      (z ^ k * q ((k + 1).factorial : ℚ)⁻¹) •
        gen c M (L.y (MvPolynomial.X i) ^ k * (⇑(L.ordinary i))^[k] x) := by
  rw [factor_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [extendEnd_gen, term_apply]

private theorem commute_smul {P : Type} [AddCommGroup P] [Module B P]
    {a b : Module.End B P} (hab : Commute a b) (s : B) : Commute a (s • b) := by
  show a * (s • b) = (s • b) * a
  rw [mul_smul_comm, smul_mul_assoc, hab.eq]

private theorem factor_comm (m : ℕ) {i j : Fin e} (hij : i ≠ j) :
    Commute (factor L c q z m i) (factor L c q z m j) := by
  apply Commute.sum_left
  intro k _
  apply Commute.sum_right
  intro l _
  exact commute_smul (commute_smul ((term_comm L hij k l).map (extendEnd c)).symm _).symm _

private theorem deriv_factor (m : ℕ) {i j : Fin e} (hij : i ≠ j) :
    Commute (extendEnd c (L.ordinary i).toLinearMap) (factor L c q z m j) := by
  apply Commute.sum_right
  intro k _
  exact commute_smul ((deriv_term L hij k).map (extendEnd c)) _

/-- Each factor is the identity plus an endomorphism divisible by the nilpotent scalar. -/
theorem factor_isUnit (m : ℕ) (hz : z ^ m = 0) (i : Fin e) :
    IsUnit (factor L c q z m i) := by
  have ht : term L i 0 = 1 := by rw [term, pow_zero, pow_zero, one_mul]
  rw [factor, Finset.sum_range_succ', pow_zero, zero_add, Nat.factorial_one, Nat.cast_one,
    inv_one, map_one, one_mul, ht, map_one, one_smul]
  apply IsNilpotent.isUnit_add_one
  simp only [pow_succ' z, mul_assoc z, mul_smul, ← Finset.smul_sum]
  exact ⟨m, by rw [smul_pow, hz, zero_smul]⟩

/-- The product for a set of fibre parameters. -/
def wedge (m : ℕ) (s : Finset (Fin e)) : Module.End B ↥(V) :=
  s.noncommProd (factor L c q z m) (fun _ _ _ _ h => factor_comm L c q z m h)

/-- The correction in degree zero is the identity. -/
theorem wedge_empty (m : ℕ) : wedge L c q z m ∅ = 1 := by rfl

/-- Split off the correction for a newly inserted direction. -/
theorem wedge_insert (m : ℕ) (s : Finset (Fin e)) {i : Fin e} (hi : i ∉ s) :
    wedge L c q z m (insert i s) = factor L c q z m i * wedge L c q z m s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

/-- Every exterior coordinate correction is invertible at nilpotent precision. -/
theorem wedge_isUnit (m : ℕ) (hz : z ^ m = 0) (s : Finset (Fin e)) :
    IsUnit (wedge L c q z m s) :=
  Finset.noncommProd_induction _ _ _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    (fun i _ => factor_isUnit L c q z m hz i)

/-- At the special fibre the entire product acts by the identity. -/
theorem wedge_zero (m : ℕ) (s : Finset (Fin e)) : wedge L c q 0 m s = 1 := by
  have hu (i : Fin e) : factor L c q 0 m i = 1 := by
    rw [factor, Finset.sum_range_succ']
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, zero_smul, Finset.sum_const_zero,
      pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
      term, one_smul]
  induction s using Finset.induction_on with
  | empty => exact wedge_empty L c q 0 m
  | @insert i s hi ih => rw [wedge_insert L _ _ _ _ _ hi, hu, one_mul, ih]

/-- For an omitted index the ordinary derivative commutes with all retained factors. -/
theorem deriv_wedge (m : ℕ) (s : Finset (Fin e)) {i : Fin e} (hi : i ∉ s) :
    Commute (extendEnd c (L.ordinary i).toLinearMap) (wedge L c q z m s) :=
  Finset.noncommProd_commute _ _ _ _ fun _ hj =>
    deriv_factor L c q z m (fun he => hi (he.symm ▸ hj))

section Compatibility

variable {C : Type} [CommRing C] (c' : R →+* C) (q' : ℚ →+* C) (z' : C)
local notation "W" => Functor.obj (ModuleCat.extendScalars c') M

/-- The product commutes with reduction in precision. The last summand
at the higher level vanishes after the change of scalars. -/
theorem wedge_reduce (g : B →+* C) (u : ↥(V) →+ ↥(W))
    (hu : ∀ b x, u (b • x) = g b • u x)
    (hgen : ∀ x : E, u (gen c M x) = gen c' M x)
    (hq : ∀ r, g (q r) = q' r) (hz : g z = z') (m : ℕ) (hn : z' ^ m = 0)
    (s : Finset (Fin e)) (v : ↥(V)) :
    u (wedge L c q z (m + 1) s v) = wedge L c' q' z' m s (u v) := by
  have hterm (a : Module.End R E) (x : ↥(V)) :
      u (extendEnd c a x) = extendEnd c' a (u x) := by
    refine gen_induction c M (fun y => u (extendEnd c a y) = extendEnd c' a (u y)) ?_ ?_ x
    · intro b y
      rw [map_smul, hu, hu, map_smul, extendEnd_gen, hgen, hgen, extendEnd_gen]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, map_add, map_add]
  have hfac (i : Fin e) (x : ↥(V)) :
      u (factor L c q z (m + 1) i x) = factor L c' q' z' m i (u x) := by
    simp only [factor_apply, map_sum, hu, hterm, map_mul, map_pow, hz, hq]
    rw [Finset.sum_range_succ, pow_succ z' m, hn, zero_mul, zero_mul, zero_smul, add_zero]
  induction s using Finset.induction_on with
  | empty => rw [wedge_empty, wedge_empty, one_apply_eq_self, one_apply_eq_self]
  | @insert i s hi ih =>
    rw [wedge_insert L _ _ _ _ s hi, wedge_insert L _ _ _ _ s hi,
      mul_apply_eq_comp, mul_apply_eq_comp, hfac, ih]

end Compatibility

section Expansion

open PowerSeries

private theorem expansion {N : Type} [AddCommGroup N] [Module B N]
    (u : PowerSeries E →+ N) (hu : ∀ x, u (X * x) = z • u x)
    (m : ℕ) (hz : z ^ m = 0) (x : PowerSeries E) :
    u x = ∑ k ∈ Finset.range (m + 1), z ^ k • u (C (coeff k x)) := by
  have ht (n : ℕ) (y : PowerSeries E) :
      ∃ v : N, u y = (∑ k ∈ Finset.range n, z ^ k • u (C (coeff k y))) + z ^ n • v := by
    induction n generalizing y with
    | zero => exact ⟨u y, by rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih (PowerSeries.mk fun k => coeff (k + 1) y)
      refine ⟨v, ?_⟩
      conv_lhs => rw [eq_X_mul_shift_add_const y, map_add, hu, hv]
      simp only [smul_add, Finset.smul_sum, coeff_mk, Finset.sum_range_succ',
        pow_succ' z, mul_smul, pow_zero, one_smul, coeff_zero_eq_constantCoeff_apply]
      exact add_right_comm _ _ _
  obtain ⟨v, hv⟩ := ht (m + 1) x
  rwa [pow_succ z m, hz, zero_mul, zero_smul, add_zero] at hv

private theorem gen_expansion (f : Ah(R) →+* B) (m : ℕ) (hf : f H(R) ^ m = 0) (x : Ah(E)) :
    gen f (relCoeff R E) x = ∑ k ∈ Finset.range (m + 1),
      f H(R) ^ k • gen f (relCoeff R E) (constIncl E (coeff k (constLiftEquiv E x))) := by
  let u := (gen f (relCoeff R E)).comp (constLiftEquiv E).symm.toAddMonoidHom
  have hu (a : PowerSeries E) : u (X * a) = f H(R) • u a := by
    have hx : (constLiftEquiv E).symm X = H(E) :=
      (constLiftEquiv E).symm_apply_eq.mpr (constLiftEquiv_spec E).1.symm
    change gen f (relCoeff R E) ((constLiftEquiv E).symm (X * a)) = _
    rw [map_mul, hx, ← (baseMap R E).commutes h]
    exact gen_smul f (relCoeff R E) H(R) ((constLiftEquiv E).symm a)
  have hc (y : E) : u (C y) = gen f (relCoeff R E) (constIncl E y) :=
    congrArg (gen f (relCoeff R E))
      ((constLiftEquiv E).symm_apply_eq.mpr ((constLiftEquiv_spec E).2 y).symm)
  have he := expansion (f H(R)) u hu m hf (constLiftEquiv E x)
  simp only [hc] at he
  refine Eq.trans ?_ he
  exact congrArg (gen f (relCoeff R E)) ((constLiftEquiv E).symm_apply_apply x).symm

end Expansion

section Jackson

variable (f : Ah(R) →+* B)
local notation "r₀" => RingHom.comp f (constIncl R)
local notation "V₀" => Functor.obj (ModuleCat.extendScalars r₀) M
local notation "Y" => relCoeff R E

private theorem cancel_factorial (k : ℕ) (x : E) :
    q (k.factorial : ℚ)⁻¹ • gen c M ((k.factorial : E) * x) = gen c M x := by
  have he : q (k.factorial : ℚ)⁻¹ * (k.factorial : B) = 1 := by
    rw [← map_natCast q, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero),
      map_one]
  have hx : (k.factorial : E) * x = k.factorial • x := (nsmul_eq_mul _ _).symm
  rw [hx]
  have hgen : gen c M (k.factorial • x) = k.factorial • gen c M x :=
    map_nsmul (gen c M) k.factorial x
  rw [hgen, ← Nat.cast_smul_eq_nsmul B, smul_smul, he, one_smul]

private theorem factor_deriv_gen (m : ℕ) (i : Fin e) (x : E) :
    factor L c q z m i (gen c M (L.ordinary i x)) = ∑ k ∈ Finset.range (m + 1),
      z ^ k • gen c M
        (PowerSeries.coeff k (constLiftEquiv E (L.relPartial i (constIncl E x)))) := by
  rw [factor_gen]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Function.iterate_succ_apply, ← jackson_taylor,
    mul_smul, cancel_factorial]

private theorem jackson_gen (m : ℕ) (hf : f H(R) ^ m = 0) (i : Fin e) (x : E) :
    (ModuleCat.extendScalars f).map (L.relPartialBase i)
        ((constantsIso E f m hf).hom (gen r₀ M x)) =
      (constantsIso E f m hf).hom
        (factor L r₀ q (f H(R)) m i (extendEnd r₀ (L.ordinary i).toLinearMap (gen r₀ M x))) := by
  rw [constantsIso_gen, extendEnd_gen]
  refine (map_gen f (L.relPartialBase i) (constIncl E x)).trans ?_
  refine (gen_expansion f m hf (L.relPartial i (constIncl E x))).trans ?_
  change _ = (constantsIso E f m hf).hom (factor L r₀ q (f H(R)) m i (gen r₀ M (L.ordinary i x)))
  rw [factor_deriv_gen, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, constantsIso_gen]

/-- Paper: Complete equation (I.3.5.5.2), p. 108, fixed frame. The actual Jackson operator
on extended completed coefficients is the Taylor factor after the extended
ordinary derivative. -/
theorem jackson_factor (m : ℕ) (hf : f H(R) ^ m = 0) (i : Fin e) (v : ↥(V₀)) :
    (ModuleCat.extendScalars f).map (L.relPartialBase i) ((constantsIso E f m hf).hom v) =
      (constantsIso E f m hf).hom
        (factor L r₀ q (f H(R)) m i (extendEnd r₀ (L.ordinary i).toLinearMap v)) := by
  induction v using gen_induction r₀ M with
  | ht b x =>
    simp only [map_smul]
    exact congrArg (b • ·) (jackson_gen L q f m hf i x)
  | ha x y hx hy => simp only [map_add, hx, hy]

end Jackson
end Precision

end Masullo.ADII.Scholze.RelFrame
