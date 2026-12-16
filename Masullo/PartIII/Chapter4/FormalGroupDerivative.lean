module

public import Masullo.PartIII.Chapter4.DivisionSeries
public import Masullo.PartIII.Chapter1.Principalizers.FramedComplex
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.RingTheory.Smooth.Basic
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy
import Masullo.PartIII.Chapter4.FormalGroupDerivative_Imports

/-! Complete, Part III, Chapter 4, §§III.4.1.2–III.4.1.3 ("Change of coordinates for the formal
group derivative" and "The obstruction to functoriality"), pp. 305–309.

Covers:
* §III.4.1.2, (III.4.1.2.1), p. 305: the parameterized formal-group derivative operators `D_i(t)`
  and the framed complex `C_{G,g}(R) = (Ω•_{R/B}⟦h⟧, ∑_i dx_i ∧ D_i(h))` over `S = B⟦h⟧`
  (reusing `IntegralModel.framedComplex` from `FramedComplex.lean` and `intQuotient`,
  `localDivisionFactor`, `residueChar` from `DivisionSeries.lean`), together with its canonical
  derived reduction modulo `h` to the algebraic de Rham complex `Ω•_{R/B}`.
* Theorem III.4.1.2.1 (`3lt:ind`), p. 305: individual lifting of any `B`-linear cochain map
  `α : Ω•_{R/B} → Ω•_{R'/B}` to `C_{G,g}(R) ⟶ C_{G,g'}(R')` in `D(S)`, and independence of étale
  coordinates (isomorphism inducing the identity modulo `h`).
* Remark III.4.1.2.2, p. 307: nonuniqueness of individual self-comparisons on the polynomial line
  via the `(1 + h)` block-scaling automorphism on `x^p ↦ s_p x^{p-1} dx`.
* §III.4.1.2.4, pp. 307–308: the division-factor reduction `d_{v,j} ≡ σ_v^{j-1}(π_v) (mod d_{v,1})`
  for `j > 1` and valuation `e - 1` of `(s_p / d_{v,1}) mod d_{v,1}`.
* Theorem III.4.1.3.1 (`3lt:nofun`), pp. 308–309: obstruction to functoriality on polynomial
  `B`-algebras (and already on the point, line, and plane) whenever some finite place `v` of `F`
  is ramified over `p`, via the forced unital Frobenius lift `λ : B → V_w⟦h⟧/(s_p)` (III.4.1.3.2),
  together with the Minkowski corollary for every number field `F ≠ ℚ`.
* Example III.4.1.3.2, p. 309: "The smallest two levels" over `F = H = ℚ(√2)` at the dyadic place
  `v ∣ 2` (`Q = 2`, `e = 2`, `ϖ = π_v = √2`), serving also as a joint-hypothesis non-vacuity
  witness for the ramification obstruction.

All standing hypotheses from §§III.4.1.1–III.4.1.3 (`g : Ground F H`, `c : CoherentGenerators g`,
`M : IntegralModel c`, `t : FrameTaylor f`, `s : LocalGround g v w`, `hv`) are passed explicitly
rather than via proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory NumberField IsDedekindDomain
open scoped nonZeroDivisors

attribute [local instance] HasDerivedCategory.standard

/-! ### Parameterized formal-group derivative operators (Complete III.4.1.2, (III.4.1.2.1)) -/

section FormalGroupDerivativeOps

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.1.1–III.4.1.2, pp. 304–305. For natural numbers `n`, the integer
division series `s_n(h) = [n]_G(h) / h` of `DivisionSeries` coincides with the formal-module
scalar quotient `M.scalarQuotient (n : 𝓞 F)` of `FramedComplex`. -/
theorem IntegralModel.intQuotient_natCast_eq_scalarQuotient (n : ℕ) :
    M.intQuotient (n : ℤ) = M.scalarQuotient (n : 𝓞 F) := by
  simp only [IntegralModel.intQuotient, IntegralModel.scalarQuotient, Int.cast_natCast]

variable {d : ℕ} {R : Type*} [CommRing R] [Algebra (𝓞 H) R]

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. The parameterized formal-group directional
derivative `D_i(u) = ∑_{j ≥ 0} u^j ∑_{r=1}^{j+1} b_{jr} x_i^{r-1} ∂_i^{[r]}` on `R⟦h⟧` for a
formal parameter `u ∈ S = B⟦h⟧` (valid for `u.constantCoeff = 0`, where the inner sum over `j ≤ l`
is exact). At `u = h` this recovers `M.framedDirection t i`; at `u = 0` it is the ordinary
coordinate derivative `∂_i`. -/
@[expose] def IntegralModel.framedDirectionAt
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (u : PowerSeries (𝓞 H)) (i : Fin d) (a : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun k ↦
    ∑ l ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (l + 1),
        algebraMap (𝓞 H) R (PowerSeries.coeff l (u ^ j)) *
          ∑ r ∈ Finset.Icc 1 (j + 1),
            algebraMap (𝓞 H) R (M.newtonCoeff j r) * f (MvPolynomial.X i) ^ (r - 1) *
              PowerSeries.coeff r (t.lift i (PowerSeries.coeff (k - l) a))

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. At the formal parameter `u = h`,
`D_i(h)` agrees with the framed direction operator `M.framedDirection t i`. -/
theorem IntegralModel.framedDirectionAt_X
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (i : Fin d) (a : PowerSeries R) :
    M.framedDirectionAt t PowerSeries.X i a = M.framedDirection t i a := by
  apply PowerSeries.ext
  intro k
  simp only [IntegralModel.framedDirectionAt, IntegralModel.framedDirection, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · simp only [PowerSeries.coeff_X_pow_self, map_one, one_mul]
  · intro j _ hj
    simp only [PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hj), map_zero, zero_mul]
  · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]

/-- Paper: Complete III.4.1.2, p. 305. At `u = 0`, `D_i(0)` is the ordinary coordinate
derivative `∂_i = ∂_i^{[1]}` applied coefficientwise to `R⟦h⟧` (giving `d_g(0) = d`). -/
theorem IntegralModel.framedDirectionAt_zero
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (i : Fin d) (a : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (M.framedDirectionAt t 0 i a) =
      PowerSeries.coeff 1 (t.lift i (PowerSeries.coeff k a)) := by
  obtain ⟨_, _, _, hNewton⟩ := M.newtonInterpolation 0
  have h01 : M.newtonCoeff 0 1 = 1 := by
    have h := (hNewton 1).2
    rw [PowerSeries.coeff_zero_eq_constantCoeff, (M.scalarQuotient_spec _).2] at h
    simpa only [Nat.cast_one, map_one, Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_self, mul_one] using h.symm
  have hpower (l j : ℕ) (hj : j ≠ 0) :
      PowerSeries.coeff l ((0 : PowerSeries (𝓞 H)) ^ j) = 0 := by
    rw [zero_pow hj, map_zero]
  rw [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, PowerSeries.coeff_one, ite_true, map_one, Finset.Icc_self,
        Finset.sum_singleton, h01, Nat.sub_self, Nat.sub_zero, one_mul]
    · intro j _ hj
      simp only [hpower 0 j hj, map_zero, zero_mul]
    · simp only [Finset.mem_range, Nat.zero_lt_succ, not_true_eq_false, false_implies]
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · simp only [hj, pow_zero, PowerSeries.coeff_one, ite_eq_right hl, map_zero, zero_mul]
    · simp only [hpower l j hj, map_zero, zero_mul]
  · simp only [Finset.mem_range, Nat.zero_lt_succ, not_true_eq_false, false_implies]

/-- Paper: Complete III.4.1.2, p. 305. On a monomial `x_i^{n+1}`, the parameterized formal-group
derivative satisfies `D_i(u)(x_i^{n+1}) = s_{n+1}(u) x_i^n` whenever `u(0) = 0`. -/
theorem IntegralModel.framedDirectionAt_monomial
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {u : PowerSeries (𝓞 H)} (hu : u.constantCoeff = 0) (i : Fin d) (n : ℕ) :
    M.framedDirectionAt t u i (PowerSeries.C (f (MvPolynomial.X i) ^ (n + 1))) =
      ((M.intQuotient (n + 1 : ℕ)).subst u).map (algebraMap (𝓞 H) R) *
        PowerSeries.C (f (MvPolynomial.X i) ^ n) := by
  rw [M.intQuotient_natCast_eq_scalarQuotient]
  apply PowerSeries.ext
  intro k
  have hm (a : PowerSeries (𝓞 H)) :
      PowerSeries.coeff k (MvPowerSeries.map (algebraMap (𝓞 H) R) a) =
        algebraMap (𝓞 H) R (PowerSeries.coeff k a) :=
    PowerSeries.coeff_map _ _ _
  rw [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, hm,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hu),
    finsum_eq_sum_of_support_subset (s := Finset.range (k + 1))]
  · rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
        map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := congrArg (PowerSeries.coeff j) ((M.framedDirection_spec t i).2 n)
      rw [IntegralModel.framedDirection, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_map, Finset.sum_eq_single j] at h
      · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C] at h
        rw [h, smul_eq_mul, map_mul, mul_assoc, mul_left_comm]
      · intro l hl hlj
        have hs : j - l ≠ 0 := by rw [Finset.mem_range] at hl; omega
        simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero, mul_zero, Finset.sum_const_zero]
      · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]
    · intro l hl hlk
      have hs : k - l ≠ 0 := by rw [Finset.mem_range] at hl; omega
      simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero, mul_zero, Finset.sum_const_zero]
    · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]
  · intro j hj
    by_contra hn
    simp only [Finset.coe_range, Set.mem_Iio] at hn
    have hz := PowerSeries.nat_le_order_iff.mp
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j hu) k (by omega : k < j)
    exact hj (by dsimp only; rw [hz, smul_zero])

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. On a monomial `x_i^{n+1}`, the operator
`D_i(h)` gives `s_{n+1}(h) x_i^n` using `M.intQuotient`. -/
theorem IntegralModel.framedDirection_monomial_intQuotient
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (i : Fin d) (n : ℕ) :
    M.framedDirection t i (PowerSeries.C (f (MvPolynomial.X i) ^ (n + 1))) =
      (M.intQuotient (n + 1 : ℕ)).map (algebraMap (𝓞 H) R) *
        PowerSeries.C (f (MvPolynomial.X i) ^ n) := by
  rw [M.intQuotient_natCast_eq_scalarQuotient (n + 1)]
  exact (M.framedDirection_spec t i).2 n

section WeightedTaylorOperators

private theorem powerSeries_etale_hom_ext {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (hf : f.Etale) (l l' : B →+* PowerSeries C)
    (hcomp : l.comp f = l'.comp f)
    (h0 : PowerSeries.constantCoeff.comp l = PowerSeries.constantCoeff.comp l') : l = l' := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A (PowerSeries C) := (l.comp f).toAlgebra
  let : Algebra.Etale A B := hf.toAlgebra
  let L : B →ₐ[A] PowerSeries C := { toRingHom := l, commutes' := fun _ ↦ rfl }
  let L' : B →ₐ[A] PowerSeries C :=
    { toRingHom := l', commutes' := fun x ↦ (RingHom.congr_fun hcomp x).symm }
  let J : Ideal (PowerSeries C) := Ideal.span {PowerSeries.X}
  have hsep : (⨅ n : ℕ, J ^ n) = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    have hm (n : ℕ) : a ∈ J ^ n := (iInf_le (fun n : ℕ ↦ J ^ n) n) ha
    rw [Ideal.mem_bot]
    apply PowerSeries.ext
    intro k
    have hk := hm (k + 1)
    dsimp only [J] at hk
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hk
    exact (hk k k.lt_succ_self).trans (map_zero _).symm
  have hL : L = L' := by
    apply Algebra.FormallyUnramified.ext_of_iInf J hsep
    intro b
    apply Ideal.Quotient.eq.mpr
    dsimp only [J]
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub]
    exact sub_eq_zero.mpr (RingHom.congr_fun h0 b)
  exact congrArg AlgHom.toRingHom hL

private def swapTaylorSeries {B : Type*} [CommRing B] :
    PowerSeries (PowerSeries B) →+* PowerSeries (PowerSeries B) where
  toFun f := PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦
    PowerSeries.coeff n (PowerSeries.coeff m f)
  map_zero' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_zero]
  map_one' := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
      simp only [hn, hm, ite_true, ite_false, map_zero, PowerSeries.coeff_one]
  map_add' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_add]
  map_mul' f g := PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

private theorem coeff_coeff_swapTaylor {B : Type*} [CommRing B]
    (f : PowerSeries (PowerSeries B)) (r s : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff s (swapTaylorSeries f)) =
      PowerSeries.coeff s (PowerSeries.coeff r f) := by
  simp only [swapTaylorSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]

private theorem swapTaylor_C {B : Type*} [CommRing B] (f : PowerSeries B) :
    swapTaylorSeries (PowerSeries.C f) = f.map PowerSeries.C := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  rw [coeff_coeff_swapTaylor, PowerSeries.coeff_map]
  by_cases hm : m = 0 <;> simp only [PowerSeries.coeff_C, hm, ite_true, ite_false, map_zero]

private theorem swapTaylor_map_C {B : Type*} [CommRing B] (f : PowerSeries B) :
    swapTaylorSeries (f.map PowerSeries.C) = PowerSeries.C f := by
  rw [← swapTaylor_C]
  exact PowerSeries.ext fun n ↦ PowerSeries.ext fun m ↦ by rw [coeff_coeff_swapTaylor,
    coeff_coeff_swapTaylor]

private theorem swapTaylor_X {B : Type*} [CommRing B] :
    swapTaylorSeries (PowerSeries.X : PowerSeries (PowerSeries B)) =
      PowerSeries.C PowerSeries.X := by
  rw [← PowerSeries.map_X (PowerSeries.C (R := B)), swapTaylor_map_C]

private theorem taylor_coeff_commute {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (i j : Fin d) (r s : ℕ) (a : R) :
    PowerSeries.coeff r (t.lift i (PowerSeries.coeff s (t.lift j a))) =
      PowerSeries.coeff s (t.lift j (PowerSeries.coeff r (t.lift i a))) := by
  let U := PowerSeries (PowerSeries R)
  let swap : U →ₐ[𝓞 H] U :=
    { toRingHom := swapTaylorSeries
      commutes' := fun b ↦ by
        change swapTaylorSeries (algebraMap (𝓞 H) U b) = _
        simp only [U, PowerSeries.algebraMap_apply, swapTaylor_C, PowerSeries.map_C] }
  let G (l m : Fin d) : R →ₐ[𝓞 H] U :=
    (PowerSeries.mapAlgHom (t.lift l)).comp (t.lift m)
  have hG (l m k : Fin d) :
      G l m (f (MvPolynomial.X k)) =
        PowerSeries.C (PowerSeries.C (f (MvPolynomial.X k))) +
          (if l = k then PowerSeries.C PowerSeries.X else 0) +
          (if m = k then PowerSeries.X else 0) := by
    change (t.lift m (f (MvPolynomial.X k))).map (t.lift l).toRingHom = _
    rw [t.shift m, map_add, PowerSeries.map_C]
    change PowerSeries.C (t.lift l (f (MvPolynomial.X k))) +
      PowerSeries.map (t.lift l).toRingHom (if m = k then PowerSeries.X else 0) = _
    rw [t.shift l, map_add]
    by_cases hl : l = k <;> by_cases hm : m = k <;>
      simp only [hl, hm, ite_true, ite_false, PowerSeries.map_X, map_zero]
  have hcomp : (G i j).comp f = (swap.comp (G j i)).comp f := by
    apply MvPolynomial.algHom_ext
    intro k
    change G i j (f (MvPolynomial.X k)) = swapTaylorSeries (G j i (f (MvPolynomial.X k)))
    rw [hG i j k, hG j i k]
    simp only [map_add, swapTaylor_C, PowerSeries.map_C, swapTaylor_X,
      apply_ite swapTaylorSeries, map_zero, PowerSeries.map_X]
    ac_rfl
  have horigin : PowerSeries.constantCoeff.comp (G i j).toRingHom = (t.lift i).toRingHom := by
    apply RingHom.ext
    intro x
    change PowerSeries.constantCoeff (PowerSeries.map (t.lift i).toRingHom (t.lift j x)) =
      t.lift i x
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, t.origin]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hswap : PowerSeries.constantCoeff.comp (swap.comp (G j i)).toRingHom =
      (t.lift i).toRingHom := by
    apply RingHom.ext
    intro x
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.constantCoeff
      (swapTaylorSeries (PowerSeries.map (t.lift j).toRingHom (t.lift i x)))) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_swapTaylor,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact t.origin _ _
  have heq := powerSeries_etale_hom_ext f.toRingHom t.etale (G i j).toRingHom
    (swap.comp (G j i)).toRingHom (congrArg AlgHom.toRingHom hcomp) (horigin.trans hswap.symm)
  have h := congrArg (fun v : U ↦ PowerSeries.coeff r (PowerSeries.coeff s v))
    (RingHom.congr_fun heq a)
  change PowerSeries.coeff r (PowerSeries.coeff s ((t.lift j a).map (t.lift i).toRingHom)) =
    PowerSeries.coeff r (PowerSeries.coeff s
      (swapTaylorSeries ((t.lift i a).map (t.lift j).toRingHom))) at h
  simp only [coeff_coeff_swapTaylor, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at h
  exact h

private theorem taylor_coeff_mul_weight {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) {i j : Fin d} (hij : i ≠ j) (r n : ℕ) (b : 𝓞 H) (a : R) :
    PowerSeries.coeff r (t.lift i (algebraMap (𝓞 H) R b * f (MvPolynomial.X j)^n * a)) =
      algebraMap (𝓞 H) R b * f (MvPolynomial.X j)^n * PowerSeries.coeff r (t.lift i a) := by
  simp only [map_mul, map_pow, t.shift, ite_eq_right hij, add_zero, AlgHom.commutes,
    PowerSeries.algebraMap_apply]
  rw [← map_pow, ← map_mul, PowerSeries.coeff_C_mul]

private theorem convolution_sum_swap {U : Type*} [AddCommMonoid U] (k : ℕ)
    (F : ℕ → ℕ → U) :
    (∑ j ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k-j+1), F j l) =
      ∑ l ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k-l+1), F j l := by
  have h (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      Finset.range (k-j+1) = (Finset.range (k+1)).filter (fun l ↦ j+l ≤ k) := by
    rw [Finset.mem_range] at hj
    ext l
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    _ = ∑ j ∈ Finset.range (k+1), ∑ l ∈ Finset.range (k+1),
        if j+l ≤ k then F j l else 0 := by
      exact Finset.sum_congr rfl fun j hj ↦ by rw [h j hj, Finset.sum_filter]
    _ = ∑ l ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
        if l+j ≤ k then F j l else 0 := by
      rw [Finset.sum_comm]
      simp only [add_comm]
    _ = _ := Finset.sum_congr rfl fun l hl ↦ by rw [h l hl, Finset.sum_filter]

private def weightedTaylorDirection {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (u : PowerSeries (𝓞 H)) (i : Fin d) (l : ℕ) : Module.End (𝓞 H) R :=
  ∑ b ∈ (Finset.range (l + 1)).sigma (fun j ↦ Finset.Icc 1 (j + 1)),
    (algebraMap (𝓞 H) R (PowerSeries.coeff l (u ^ b.1) * M.newtonCoeff b.1 b.2) *
        f (MvPolynomial.X i) ^ (b.2 - 1)) •
      (((PowerSeries.coeff b.2).restrictScalars (𝓞 H)).comp (t.lift i).toLinearMap)

private theorem weightedTaylorDirection_commute {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (u : PowerSeries (𝓞 H)) {i j : Fin d} (hij : i ≠ j)
    (p q : ℕ) (a : R) :
    weightedTaylorDirection M t u i p (weightedTaylorDirection M t u j q a) =
      weightedTaylorDirection M t u j q (weightedTaylorDirection M t u i p a) := by
  simp only [weightedTaylorDirection, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
    smul_eq_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [taylor_coeff_mul_weight t hij, taylor_coeff_mul_weight t hij.symm,
    taylor_coeff_commute t i j]
  ring

private theorem framedDirectionAt_coeff {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R}
    (t : FrameTaylor f) (u : PowerSeries (𝓞 H)) (i : Fin d) (a : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (M.framedDirectionAt t u i a) =
      ∑ l ∈ Finset.range (k + 1),
        weightedTaylorDirection M t u i l (PowerSeries.coeff (k - l) a) := by
  simp only [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, weightedTaylorDirection,
    LinearMap.sum_apply, Finset.sum_sigma, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, smul_eq_mul, map_mul,
    Finset.mul_sum, mul_assoc]

end WeightedTaylorOperators

/-- Paper: Complete III.4.1.2, p. 305. For any formal parameter `u ∈ S` with `u(0) = 0`, the
operators `D_i(u)` corresponding to distinct coordinates commute. -/
theorem IntegralModel.framedDirectionAt_commute
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {u : PowerSeries (𝓞 H)} (hu : u.constantCoeff = 0) (i j : Fin d) :
    Function.Commute (M.framedDirectionAt t u i) (M.framedDirectionAt t u j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  · intro a
    apply PowerSeries.ext
    intro k
    simp only [framedDirectionAt_coeff, map_sum]
    rw [convolution_sum_swap]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsub_right_comm, weightedTaylorDirection_commute M t u hij]

end FormalGroupDerivativeOps

/-! ### Derived complexes and canonical reduction modulo `h` (Complete III.4.1.2, p. 305) -/

section DerivedReduction

universe u

/-- Paper: Complete III.4.1.2, p. 305; III.4.1.3, p. 308. Derived reduction modulo `h`,
defined as total derived extension of scalars `− ⊗ᴸ_{B⟦h⟧} B : D(B⟦h⟧) ⥤ D(B)` along the
constant-term quotient homomorphism `PowerSeries.constantCoeff : B⟦h⟧ →+* B` (`h ↦ 0`). -/
@[expose] def derivedModH (B : Type u) [CommRing B] :
    DerivedCategory (ModuleCat.{u} (PowerSeries B)) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (PowerSeries.constantCoeff (R := B))).functor

/-- Paper: Complete III.4.1.2, p. 305; III.4.1.3, p. 308. The ordinary algebraic de Rham complex
`Ω•_{R/B}` regarded as an object of the derived category `D(B)`. -/
@[expose] def deRhamDerivedComplex (B R : Type u) [CommRing B] [CommRing R] [Algebra B R] :
    DerivedCategory (ModuleCat.{u} B) :=
  DerivedCategory.Q.obj
    ((KaehlerDifferential.deRhamComplex B R).extend ComplexShape.embeddingUpNat)

variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]

/-- Paper: Complete III.4.1.2, (III.4.1.2.1), p. 305. The formal-group derivative complex
`C_{G,g}(R) = (Ω•_{R/B}⟦h⟧, ∑_i dx_i ∧ D_i(h))` regarded as an object of `D(S)`, where
`S = B⟦h⟧`. -/
@[expose] def IntegralModel.framedDerivedComplex
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))) :=
  DerivedCategory.Q.obj ((M.framedComplex t).extend ComplexShape.embeddingUpNat)

/-- Paper: Complete III.4.1.2, p. 305. In degree `k`, evaluation at `h = 0` followed by the
frame basis `dx_{I(0)} ∧ ⋯ ∧ dx_{I(k-1)}` defines an `S`-linear map from the degree-`k` term of
`C_{G,g}(R)` to `Ω^k_{R/B}` with scalars restricted along `PowerSeries.constantCoeff : S →+* B`. -/
@[expose] def framedDegreeToRestrictedDeRham
    (f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R) (k : ℕ) :
    ModuleCat.of (PowerSeries (𝓞 H)) ((Fin k ↪o Fin d) → PowerSeries R) ⟶
      (ModuleCat.restrictScalars.{u} (PowerSeries.constantCoeff (R := 𝓞 H))).obj
        ((KaehlerDifferential.deRhamComplex (𝓞 H) R).X k) :=
  ModuleCat.ofHom
    (R := PowerSeries (𝓞 H))
    (X := ModuleCat.of (PowerSeries (𝓞 H)) ((Fin k ↪o Fin d) → PowerSeries R))
    (Y := (ModuleCat.restrictScalars.{u} (PowerSeries.constantCoeff (R := 𝓞 H))).obj
      ((KaehlerDifferential.deRhamComplex (𝓞 H) R).X k))
    { toFun := fun a ↦
        ∑ I : Fin k ↪o Fin d,
          PowerSeries.constantCoeff (a I) •
            exteriorPower.ιMulti R k fun j ↦
              KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))
      map_add' := fun a b ↦ by
        change (∑ I : Fin k ↪o Fin d,
          PowerSeries.constantCoeff (a I + b I) •
            exteriorPower.ιMulti R k fun j ↦
              KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))) =
          (∑ I : Fin k ↪o Fin d,
            PowerSeries.constantCoeff (a I) •
              exteriorPower.ιMulti R k fun j ↦
                KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))) +
          (∑ I : Fin k ↪o Fin d,
            PowerSeries.constantCoeff (b I) •
              exteriorPower.ιMulti R k fun j ↦
                KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j))))
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ by
        change (∑ I : Fin k ↪o Fin d,
          PowerSeries.constantCoeff (s • a I) •
            exteriorPower.ιMulti R k fun j ↦
              KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))) =
          PowerSeries.constantCoeff s •
            ∑ I : Fin k ↪o Fin d,
              PowerSeries.constantCoeff (a I) •
                exteriorPower.ιMulti R k fun j ↦
                  KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j)))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        have hcoeff : PowerSeries.constantCoeff (s • a I) =
            algebraMap (𝓞 H) R (PowerSeries.constantCoeff s) *
              PowerSeries.constantCoeff (a I) := by
          change PowerSeries.constantCoeff
            (PowerSeries.map (algebraMap (𝓞 H) R) s * a I) = _
          rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff]
        rw [hcoeff, mul_smul, algebraMap_smul] }

/-- Paper: Complete III.4.1.2, p. 305. The adjoint `B`-linear map in degree `k` from
`C_{G,g}(R)^k ⊗_S B` to `Ω^k_{R/B}`. -/
@[expose] def framedDegreeReductionMap
    (f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R) (k : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} (PowerSeries.constantCoeff (R := 𝓞 H))).obj
        (ModuleCat.of (PowerSeries (𝓞 H)) ((Fin k ↪o Fin d) → PowerSeries R)) ⟶
      (KaehlerDifferential.deRhamComplex (𝓞 H) R).X k :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (PowerSeries.constantCoeff (R := 𝓞 H))).homEquiv _ _).symm
    (framedDegreeToRestrictedDeRham f k)

section ReducedFramedDifferential

private theorem frameTaylor_coeff_one_eq_coord
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (b : Module.Basis (Fin d) R (Ω[R⁄𝓞 H]))
    (hb : ∀ i, b i = KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X i)))
    (i : Fin d) (a : R) :
    PowerSeries.coeff 1 (t.lift i a) = b.coord i (KaehlerDifferential.D (𝓞 H) R a) := by
  classical
  let δ : Derivation (𝓞 H) R R :=
    { toFun := fun x ↦ PowerSeries.coeff 1 (t.lift i x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes, PowerSeries.algebraMap_apply,
          PowerSeries.coeff_C_mul, RingHom.id_apply]
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, PowerSeries.coeff_one,
          ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      leibniz' := fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, PowerSeries.coeff_one_mul,
          t.origin, smul_eq_mul]
        ring }
  let e : (Ω[R⁄𝓞 H] →ₗ[R] R) ≃ₗ[R] Derivation (𝓞 H) R R :=
    KaehlerDifferential.linearMapEquivDerivation (𝓞 H) R
  have he : e.symm δ = b.coord i := by
    apply b.ext
    intro j
    rw [hb, ← KaehlerDifferential.linearMapEquivDerivation_apply_apply,
      LinearEquiv.apply_symm_apply, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    change PowerSeries.coeff 1 (t.lift i (f (MvPolynomial.X j))) = _
    rw [t.shift, map_add, PowerSeries.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add]
    by_cases h : i = j
    · subst j
      simp only [ite_true, PowerSeries.coeff_one_X]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  have hδ := congrArg (fun g : Derivation (𝓞 H) R R ↦ g a)
    ((e.apply_symm_apply δ).symm.trans (congrArg e he))
  exact hδ

private theorem framedDifferential_constantCoeff
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (k : ℕ) (a : (Fin k ↪o Fin d) → PowerSeries R) (I : Fin (k+1) ↪o Fin d) :
    PowerSeries.constantCoeff (M.framedDifferential t k a I) =
      ∑ j : Fin (k+1), (-1 : R) ^ j.val *
        PowerSeries.coeff 1 (t.lift (I j) (PowerSeries.constantCoeff
          (a (j.succAboveOrderEmb.trans I)))) := by
  have hD (i : Fin d) (z : PowerSeries R) :
      PowerSeries.constantCoeff ((M.exists_framedLinear t).choose i z) =
        PowerSeries.coeff 1 (t.lift i (PowerSeries.constantCoeff z)) := by
    rw [(M.exists_framedLinear t).choose_spec, ← M.framedDirectionAt_X]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply z,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (M.framedDirectionAt t PowerSeries.X i z),
      ← M.framedDirectionAt_zero t i z 0]
    simp only [IntegralModel.framedDirectionAt, PowerSeries.coeff_mk, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero]
  simp only [IntegralModel.framedDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul, hD]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

attribute [local instance] Classical.propDecidable

-- Expand along the new first row. Each minor tests whether the remaining indices equal J.
private theorem exteriorBasis_coord_insert {T : Type*} [CommRing T]
    {W : Type*} [AddCommGroup W] [Module T W] {k d : ℕ} (b : Module.Basis (Fin d) T W)
    (I : Fin (k+1) ↪o Fin d) (J : Fin k ↪o Fin d) (ω : W) :
    (b.exteriorPower (k+1)).coord (Set.powersetCard.ofFinEmbEquiv I)
        (exteriorPower.ιMulti T (k+1) (Fin.cons ω fun j ↦ b (J j))) =
      ∑ j : Fin (k+1), if J = j.succAboveOrderEmb.trans I then
        (-1 : T) ^ j.val * b.coord (I j) ω else 0 := by
  classical
  rw [exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_succ_row_zero]
  simp only [Matrix.of_apply, Fin.cons_zero, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let L := j.succAboveOrderEmb.trans I
  let s := Set.powersetCard.ofFinEmbEquiv L
  let r := Set.powersetCard.ofFinEmbEquiv J
  have hm := exteriorPower.ιMultiDual_apply_ιMulti T k b s (fun i ↦ b (J i))
  simp only [s, Equiv.symm_apply_apply] at hm
  have hm' : (exteriorPower.ιMultiDual T k b s) (exteriorPower.ιMulti T k fun i ↦ b (J i)) =
      Matrix.det ((Matrix.of fun (i j : Fin (k+1)) ↦
        b.coord (I j) (Fin.cons (α := fun _ ↦ W) ω (fun i ↦ b (J i)) i)).submatrix
        Fin.succ j.succAbove) := hm
  rw [← hm']
  have hw : exteriorPower.ιMulti T k (fun i ↦ b (J i)) = exteriorPower.ιMulti_family T k b r := by
    rw [exteriorPower.ιMulti_family, show Set.powersetCard.ofFinEmbEquiv.symm r = J from
      Equiv.symm_apply_apply _ _]
    rfl
  rw [hw]
  by_cases h : J = L
  · have he : r = s := congrArg Set.powersetCard.ofFinEmbEquiv h
    rw [he, exteriorPower.ιMultiDual_apply_diag, mul_one, ite_eq_left h]
  · have he : s ≠ r := fun hr ↦ h (Set.powersetCard.ofFinEmbEquiv.injective hr.symm)
    rw [exteriorPower.ιMultiDual_apply_nondiag _ _ _ _ _ he, mul_zero, ite_eq_right h]

private theorem reducedDeRham_sum
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (b : Module.Basis (Fin d) R (Ω[R⁄𝓞 H]))
    (hb : ∀ i, b i = KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X i)))
    (k : ℕ) (a : (Fin k ↪o Fin d) → PowerSeries R) :
    KaehlerDifferential.deRhamDifferential (A := 𝓞 H) k
        (∑ J, PowerSeries.constantCoeff (a J) • exteriorPower.ιMulti R k
          fun j ↦ KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (J j)))) =
      ∑ I : Fin (k+1) ↪o Fin d, PowerSeries.constantCoeff (M.framedDifferential t k a I) •
        exteriorPower.ιMulti R (k+1)
          fun j ↦ KaehlerDifferential.D (𝓞 H) R (f (MvPolynomial.X (I j))) := by
  let B := 𝓞 H
  let D := KaehlerDifferential.deRhamDifferential (A := B) (B := R) k
  let forms (m : ℕ) (I : Fin m ↪o Fin d) :=
    exteriorPower.ιMulti R m fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (I j)))
  let c₀ (J : Fin k ↪o Fin d) := PowerSeries.constantCoeff (a J)
  let c₁ (I : Fin (k+1) ↪o Fin d) := PowerSeries.constantCoeff (M.framedDifferential t k a I)
  let b' := b.exteriorPower (k+1)
  let e : (Fin (k+1) ↪o Fin d) ≃ _ := Set.powersetCard.ofFinEmbEquiv
  apply b'.ext_elem
  intro s
  obtain ⟨I, rfl⟩ := e.surjective s
  change b'.coord (e I) (D (∑ J, c₀ J • forms k J)) =
    b'.coord (e I) (∑ L, c₁ L • forms (k+1) L)
  have hrow (J : Fin k ↪o Fin d) :
      b'.coord (e I) (D (c₀ J • forms k J)) =
        ∑ j : Fin (k+1), if J = j.succAboveOrderEmb.trans I then
          (-1 : R) ^ j.val * b.coord (I j) (KaehlerDifferential.D B R (c₀ J)) else 0 := by
    let w : Fin (k+1) → R := Fin.cons (c₀ J) (fun j ↦ f (MvPolynomial.X (J j)))
    have hw := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := B) k w
    change D (c₀ J • forms k J) = _ at hw
    have hv : (fun j ↦ KaehlerDifferential.D B R (w j)) =
        Fin.cons (KaehlerDifferential.D B R (c₀ J)) (fun j ↦ b (J j)) := by
      funext j
      refine Fin.cases rfl (fun m ↦ ?_) j
      exact (hb (J m)).symm
    rw [hw, hv]
    exact exteriorBasis_coord_insert b I J _
  have hb' (L : Fin (k+1) ↪o Fin d) : forms (k+1) L = b' (e L) := by
    dsimp only [b', e, forms]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
    exact congrArg (exteriorPower.ιMulti R (k+1)) (funext fun j ↦ (hb (L j)).symm)
  rw [map_sum, map_sum, map_sum]
  simp only [hrow, hb']
  rw [Finset.sum_comm]
  trans c₁ I
  · dsimp only [c₁, c₀]
    simp only [framedDifferential_constantCoeff, frameTaylor_coeff_one_eq_coord t b hb]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, e.injective.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ReducedFramedDifferential

/-- Paper: Complete III.4.1.2, p. 305. Because `d_g(0) = d` on an étale frame, the degreewise
reduction maps `C_{G,g}(R)^k ⊗_S B → Ω^k_{R/B}` commute with the differentials. -/
theorem IntegralModel.framedDegreeReduction_comm
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (k : ℕ) :
    let q := PowerSeries.constantCoeff (R := 𝓞 H)
    let extC := ((ModuleCat.extendScalars.{u, u, u} q).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (M.framedComplex t)
    framedDegreeReductionMap f k ≫ (KaehlerDifferential.deRhamComplex (𝓞 H) R).d k (k + 1) =
      extC.d k (k + 1) ≫ framedDegreeReductionMap f (k + 1) := by
  classical
  let B := 𝓞 H
  let q := PowerSeries.constantCoeff (R := B)
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} q
  let C := KaehlerDifferential.deRhamComplex B R
  let K := M.framedComplex t
  have hd : K.d k (k + 1) = ModuleCat.ofHom (M.framedDifferential t k) :=
    CochainComplex.of_d (fun i ↦ ModuleCat.of (PowerSeries B) ((Fin i ↪o Fin d) → PowerSeries R))
      (fun i ↦ ModuleCat.ofHom (M.framedDifferential t i)) k
  let kd := ModuleCat.ofHom (M.framedDifferential t k)
  let e₀ := framedDegreeToRestrictedDeRham f k
  let e₁ := framedDegreeToRestrictedDeRham f (k+1)
  let dR := C.d k (k+1)
  change framedDegreeReductionMap f k ≫ dR =
    (ModuleCat.extendScalars q).map (K.d k (k+1)) ≫ framedDegreeReductionMap f (k+1)
  rw [hd]
  suffices hh : e₀ ≫ (ModuleCat.restrictScalars q).map dR = kd ≫ e₁ by
    calc
      _ = (adj.homEquiv _ _).symm (e₀ ≫ (ModuleCat.restrictScalars q).map dR) :=
        (adj.homEquiv_naturality_right_symm e₀ dR).symm
      _ = (adj.homEquiv _ _).symm (kd ≫ e₁) := congrArg _ hh
      _ = _ := adj.homEquiv_naturality_left_symm kd e₁
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let A := MvPolynomial (Fin d) B
  let : Algebra A R := f.toRingHom.toAlgebra
  let : IsScalarTower B A R := IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  let : Algebra.Etale A R := t.etale.toAlgebra
  let b := ((KaehlerDifferential.mvPolynomialBasis B (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B A R)
  have hb (i : Fin d) : b i = KaehlerDifferential.D B R (f (MvPolynomial.X i)) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl

  change ((KaehlerDifferential.deRhamComplex B R).d k (k+1)).hom
    (∑ J, PowerSeries.constantCoeff (a J) • exteriorPower.ιMulti R k
      fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (J j)))) =
      ∑ I, PowerSeries.constantCoeff (M.framedDifferential t k a I) •
        exteriorPower.ιMulti R (k+1) fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (I j)))
  rw [KaehlerDifferential.deRhamComplex_d]
  exact reducedDeRham_sum M t b hb k a

/-- Paper: Complete III.4.1.2, p. 305. The canonical `B`-linear cochain map
`C_{G,g}(R) ⊗_S B ⟶ Ω•_{R/B}` induced by setting `h = 0` and mapping coordinates to the étale
basis `dx_{I(0)} ∧ ⋯ ∧ dx_{I(k-1)}`. -/
@[expose] def IntegralModel.framedComplexReductionHom
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    ((ModuleCat.extendScalars.{u, u, u} (PowerSeries.constantCoeff (R := 𝓞 H))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (M.framedComplex t) ⟶
      KaehlerDifferential.deRhamComplex (𝓞 H) R :=
  CochainComplex.ofHom
    (fun k ↦ framedDegreeReductionMap f k)
    (fun k ↦ (M.framedDegreeReduction_comm t k).symm)

section FramedDegreeBasis

private theorem framedDegreeReduction_bijective
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (k : ℕ) :
    Function.Bijective (framedDegreeReductionMap f k) := by
  classical
  let B := 𝓞 H
  let A := MvPolynomial (Fin d) B
  let : Algebra A R := f.toRingHom.toAlgebra
  let : IsScalarTower B A R := IsScalarTower.of_algebraMap_eq fun b ↦ (f.commutes b).symm
  let : Algebra.Etale A R := t.etale.toAlgebra
  let b := ((KaehlerDifferential.mvPolynomialBasis B (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B A R)
  have hb (i : Fin d) : b i = KaehlerDifferential.D B R (f (MvPolynomial.X i)) := by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  let forms := (b.exteriorPower k).reindex Set.powersetCard.ofFinEmbEquiv.symm
  let q := PowerSeries.constantCoeff (R := B)
  let E := (Fin k ↪o Fin d) → PowerSeries R
  let : Algebra (PowerSeries B) B := q.toAlgebra
  have hq : Function.Surjective (algebraMap (PowerSeries B) B) :=
    fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  have hmap (a : E) :
      framedDegreeReductionMap f k ((1 : B) ⊗ₜ[PowerSeries B] a) =
        forms.equivFun.symm (fun I ↦ PowerSeries.constantCoeff (a I)) := by
    rw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
    simp only [framedDegreeReductionMap, Equiv.apply_symm_apply, Module.Basis.equivFun_symm_apply]
    change (∑ I, PowerSeries.constantCoeff (a I) •
      exteriorPower.ιMulti R k (fun j ↦ KaehlerDifferential.D B R (f (MvPolynomial.X (I j))))) =
      ∑ I, PowerSeries.constantCoeff (a I) • forms I
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
    congr 1
    exact congrArg (exteriorPower.ιMulti R k) (funext fun j ↦ (hb (I j)).symm)
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (framedDegreeReductionMap f k).hom).2
    intro x hx
    obtain ⟨a, rfl⟩ := TensorProduct.mk_surjective (PowerSeries B) E B hq x
    have hcoeff : ∀ I, PowerSeries.constantCoeff (a I) = 0 := by
      have h := forms.equivFun.symm.injective ((hmap a).symm.trans (hx.trans (map_zero _).symm))
      exact fun I ↦ congrFun h I
    choose z hz using fun I ↦ PowerSeries.X_dvd_iff.mpr (hcoeff I)
    have hza : a = (PowerSeries.X : PowerSeries B) • z := by
      funext I
      change a I = PowerSeries.map (algebraMap B R) PowerSeries.X * z I
      rw [PowerSeries.map_X]
      exact hz I
    change (1 : B) ⊗ₜ[PowerSeries B] a = 0
    rw [hza, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change (q PowerSeries.X) ⊗ₜ[PowerSeries B] z = 0
    rw [PowerSeries.constantCoeff_X, TensorProduct.zero_tmul]
  · intro x
    refine ⟨(1 : B) ⊗ₜ[PowerSeries B] (fun I ↦ PowerSeries.C (forms.equivFun x I)), ?_⟩
    rw [hmap]
    simp only [PowerSeries.constantCoeff_C]
    exact forms.equivFun.symm_apply_apply x

end FramedDegreeBasis

/-- Paper: Complete III.4.1.2, p. 305. On any étale frame `f`, the ordinary reduction
`C_{G,g}(R) ⊗_S B ⟶ Ω•_{R/B}` is an isomorphism of cochain complexes of `B`-modules. -/
theorem IntegralModel.framedComplexReductionHom_isIso
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsIso (M.framedComplexReductionHom t) := by
  classical
  let (k : ℕ) : IsIso ((M.framedComplexReductionHom t).f k) := by
    change IsIso (framedDegreeReductionMap f k)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact framedDegreeReduction_bijective t k
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Paper: Complete III.4.1.2, p. 305. The canonical comparison morphism in `D(B)` from the
derived reduction modulo `h` of `C_{G,g}(R)` to the algebraic de Rham complex `Ω•_{R/B}`. -/
@[expose] def IntegralModel.framedDerivedReductionHom
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    (derivedModH (𝓞 H)).obj (M.framedDerivedComplex t) ⟶ deRhamDerivedComplex (𝓞 H) R :=
  let q := PowerSeries.constantCoeff (R := 𝓞 H)
  let F := ModuleCat.extendScalars.{u, u, u} q
  letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} q).isLeftAdjoint
  letI : F.PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_isLeftAdjoint F
  let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} q
  T.comparison.app ((M.framedComplex t).extend ComplexShape.embeddingUpNat) ≫
    DerivedCategory.Q.map
      (HomologicalComplex.mapHomologicalComplexExtendIso F (M.framedComplex t)
        ComplexShape.embeddingUpNat).inv ≫
    DerivedCategory.Q.map
      (HomologicalComplex.extendMap (M.framedComplexReductionHom t) ComplexShape.embeddingUpNat)

section ConstantTermComparison

open scoped Pointwise TensorProduct
open CochainComplex.DerivedExtensionScalars HomologicalComplex

variable {B : Type u} [CommRing B]
local notation "q₀" => PowerSeries.constantCoeff (R := B)
local notation "h₀" => PowerSeries.X (R := B)
local notation "ext₀" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q₀) (ComplexShape.up ℤ)
local notation "res₀" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars q₀) (ComplexShape.up ℤ)
local notation "η₀" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q₀)

-- Identify the adjunction unit with the quotient by h, including on nonfree modules.
private theorem constantTerm_unit_exact (N : ModuleCat.{u} (PowerSeries B)) :
    Function.Exact (fun x : N ↦ h₀ • x) ((η₀).app N) ∧ Function.Surjective ((η₀).app N) := by
  let : Algebra (PowerSeries B) B := (q₀).toAlgebra
  let a : PowerSeries B →ₐ[PowerSeries B] B := Algebra.ofId (PowerSeries B) B
  have ha : Function.Surjective a := fun x ↦ ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  have hker : RingHom.ker a = Ideal.span {h₀} := by
    ext x
    exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
  let e := Ideal.quotientKerAlgEquivOfSurjective ha
  let E := (e.toLinearEquiv.rTensor N).symm.trans
    (TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a))
  have hj (x : N) : E ((η₀).app N x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul N (RingHom.ker a)
      ((e.toLinearEquiv.symm.rTensor N) ((1 : B) ⊗ₜ[PowerSeries B] x)) = _
    rw [LinearEquiv.rTensor_tmul, show e.toLinearEquiv.symm (1 : B) = 1 from map_one e.symm,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hz : (η₀).app N x = 0 ↔ E ((η₀).app N x) = 0 :=
      ⟨fun h ↦ (congrArg E h).trans E.map_zero, fun h ↦ E.injective (h.trans E.map_zero.symm)⟩
    rw [hz, hj, Submodule.Quotient.mk_eq_zero, hker,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (E y)
    exact ⟨x, E.injective ((hj x).trans hx)⟩

private def constantTermUnit (K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ) :
    K ⟶ (res₀).obj ((ext₀).obj K) where
  f i := (η₀).app (K.X i)
  comm' i j _ := ((η₀).naturality (K.d i j)).symm

private theorem constantTerm_shortExact
    (K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    ∃ w : (h₀ • 𝟙 K) ≫ constantTermUnit K = 0,
      (ShortComplex.mk (h₀ • 𝟙 K) (constantTermUnit K) w).ShortExact := by
  have w : (h₀ • 𝟙 K) ≫ constantTermUnit K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((constantTerm_unit_exact (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hs⟩ := constantTerm_unit_exact (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs

-- Compare the multiplication triangles after restriction to the power series ring.
private theorem quasiIso_constantTerm
    {P K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ} (f : P ⟶ K) [QuasiIso f]
    (hP : ∀ i, IsSMulRegular (P.X i) h₀) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    QuasiIso ((ext₀).map f) := by
  obtain ⟨wP, sP⟩ := constantTerm_shortExact P hP
  obtain ⟨wK, sK⟩ := constantTerm_shortExact K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (res₀).map ((ext₀).map f)
      comm₁₂ := by
        change f ≫ (h₀ • 𝟙 K) = (h₀ • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η₀).naturality (f.f i)).symm }
  have hf : IsIso (DerivedCategory.Q.map f) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q₀)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hf hf)

-- Compare with a K-flat replacement with flat terms, as in the principal quotient case.
private theorem constantTerm_comparison_isIso
    (K : CochainComplex (ModuleCat.{u} (PowerSeries B)) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h₀) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q₀).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,0} q₀
  obtain ⟨P, f, hP, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) h₀ :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp PowerSeries.X_mul_injective)
  have hq := quasiIso_constantTerm f hreg hK
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral.{u,0,u} q₀).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) :=
    L.functor.map_isIso (DerivedCategory.Q.map f)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app K) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

private theorem framedComplex_X_regular
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (i : ℤ) :
    IsSMulRegular (((M.framedComplex t).extend ComplexShape.embeddingUpNat).X i)
      (PowerSeries.X (R := 𝓞 H)) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    apply (((M.framedComplex t).extendXIso ComplexShape.embeddingUpNat
      (i := n) rfl).toLinearEquiv.isSMulRegular_congr _).mpr
    change IsSMulRegular ((Fin n ↪o Fin d) → PowerSeries R) (PowerSeries.X (R := 𝓞 H))
    intro a b hab
    funext I
    have h : PowerSeries.map (algebraMap (𝓞 H) R) PowerSeries.X * a I =
        PowerSeries.map (algebraMap (𝓞 H) R) PowerSeries.X * b I := congrFun hab I
    rw [PowerSeries.map_X] at h
    exact PowerSeries.X_mul_cancel h
  · have := ModuleCat.isZero_iff_subsingleton.mp ((M.framedComplex t).isZero_extend_X
      ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
    exact Function.injective_of_subsingleton _

end ConstantTermComparison

/-- Paper: Complete III.4.1.2, p. 305. Because the terms of `C_{G,g}(R)` are `h`-torsion-free,
the canonical morphism `C_{G,g}(R) ⊗ᴸ_S B ⟶ Ω•_{R/B}` in `D(B)` is an isomorphism. -/
theorem IntegralModel.framedDerivedReductionHom_isIso
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsIso (M.framedDerivedReductionHom t) := by
  let e := ComplexShape.embeddingUpNat
  have h := constantTerm_comparison_isIso _ (framedComplex_X_regular M t)
  have hr := M.framedComplexReductionHom_isIso t
  let F := ModuleCat.extendScalars.{u,u,u} (PowerSeries.constantCoeff (R := 𝓞 H))
  let κ := HomologicalComplex.mapHomologicalComplexExtendIso F (M.framedComplex t) e
  exact IsIso.comp_isIso' h (IsIso.comp_isIso' (DerivedCategory.Q.map_isIso κ.inv)
    (DerivedCategory.Q.map_isIso ((e.extendFunctor _).map (M.framedComplexReductionHom t))))

end DerivedReduction

/-! ### Theorem III.4.1.2.1 (`3lt:ind`), Remark III.4.1.2.2, and §III.4.1.2.4 -/

section CoordinateIndependence

universe u

variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Theorem III.4.1.2.1 (`3lt:ind`), p. 305 (individual lifting clause).
Let `R, R'` be smooth finitely presented `B`-algebras admitting frames `f, f'`. Every `B`-linear
cochain map `α : Ω•_{R/B} → Ω•_{R'/B}` lifts to a morphism `C_{G,g}(R) ⟶ C_{G,g'}(R')` in `D(S)`
whose derived reduction modulo `h` agrees with `α` under the canonical identifications with
ordinary de Rham complexes. -/
theorem IntegralModel.formalGroupDerivative_lift_cochainMap
    {d d' : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra (𝓞 H) R] [Algebra (𝓞 H) R']
    [Algebra.Smooth (𝓞 H) R] [Algebra.Smooth (𝓞 H) R']
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {f' : MvPolynomial (Fin d') (𝓞 H) →ₐ[𝓞 H] R'} (t' : FrameTaylor f')
    (α : KaehlerDifferential.deRhamComplex (𝓞 H) R ⟶ KaehlerDifferential.deRhamComplex (𝓞 H) R') :
    ∃ φ : M.framedDerivedComplex t ⟶ M.framedDerivedComplex t',
      (derivedModH (𝓞 H)).map φ ≫ M.framedDerivedReductionHom t' =
        M.framedDerivedReductionHom t ≫
          DerivedCategory.Q.map (HomologicalComplex.extendMap α ComplexShape.embeddingUpNat) := by
  sorry

section FrameCompleteness

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {B : Type u} [CommRing B]

private theorem framedComplex_term_complete {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) (i : ℤ) :
    IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)})
      (((M.framedComplex t).extend ComplexShape.embeddingUpNat).X i) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have h : IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)}) (PowerSeries R) := by
      rw [← IsAdicComplete.map_algebraMap_iff (S := PowerSeries R), Ideal.map_span,
        Set.image_singleton]
      have hX : algebraMap (PowerSeries (𝓞 H)) (PowerSeries R) PowerSeries.X =
          PowerSeries.X := PowerSeries.map_X _
      rw [hX]
      infer_instance
    have : IsAdicComplete (Ideal.span {PowerSeries.X (R := 𝓞 H)}) ((M.framedComplex t).X n) := by
      classical
      exact @IsAdicComplete.pi (PowerSeries (𝓞 H)) _ (Ideal.span {PowerSeries.X})
        (Fin n ↪o Fin d) (fun _ ↦ PowerSeries R) _ _ (by infer_instance) (fun _ ↦ h)
    exact IsAdicComplete.of_linearEquiv ((M.framedComplex t).extendXIso
      ComplexShape.embeddingUpNat (i := n) rfl).toLinearEquiv.symm
  · have := ModuleCat.isZero_iff_subsingleton.mp ((M.framedComplex t).isZero_extend_X
      ComplexShape.embeddingUpNat i (fun n hn ↦ hi (hn ▸ Int.natCast_nonneg n)))
    infer_instance

private theorem framedComplex_derivedComplete {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsDerivedCompleteAt (M.framedDerivedComplex t) (PowerSeries.X (R := 𝓞 H)) := by
  let S := PowerSeries (𝓞 H)
  let I : Ideal S := Ideal.span {PowerSeries.X}
  let K := (M.framedComplex t).extend ComplexShape.embeddingUpNat
  let P : ObjectProperty (ModuleCat.{u} S) := fun N ↦ IsDerivedCompleteModule I N
  have hSerre := AdicWeakSerre.derivedCompleteModules_isWeakSerreClass_and_homology_iff.{u,u} S I
  let : P.IsWeakSerreClass := hSerre.1
  have hterms (i : ℤ) : P (K.X i) :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective S I (K.X i)).1
      (framedComplex_term_complete M t i)
  suffices h : IsDerivedComplete I (DerivedCategory.Q.obj K) from
    h _ (Ideal.subset_span (Set.mem_singleton _))
  apply (hSerre.2 _).mp
  intro i
  apply P.prop_of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).app K).symm
  exact P.prop_of_isColimit_cokernelCofork (K.homologyIsCokernel _ i rfl) (hterms _)
    (P.prop_of_isLimit_kernelFork (K.cyclesIsKernel i _ rfl) (hterms i) (hterms _))

-- A zero derived fibre makes multiplication by h invertible on a flat resolution.
private theorem param_isIso_of_zero_fibre (Z : DerivedCategory (ModuleCat.{u} (PowerSeries B)))
    (hz : IsZero ((derivedModH B).obj Z)) : IsIso (PowerSeries.X (R := B) • 𝟙 Z) := by
  let q := PowerSeries.constantCoeff (R := B)
  let h := PowerSeries.X (R := B)
  let D := totalDerivedExtensionScalars.{u,u,0} q
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage Z)
  let e : DerivedCategory.Q.obj P ≅ Z :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Z
  have hreg (i : ℤ) : IsSMulRegular (P.X i) h :=
    let := hf i
    Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp PowerSeries.X_mul_injective)
  obtain ⟨w, hs⟩ := constantTerm_shortExact P hreg
  have hi := D.comparison_isIso_of_kFlat P hP
  let E := (ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let U := ModuleCat.restrictScalars.{u} q
  have hEP : IsZero (DerivedCategory.Q.obj (E.obj P)) :=
    hz.of_iso (D.functor.mapIso e.symm ≪≫ asIso (D.comparison.app P)).symm
  have hC : IsZero (DerivedCategory.Q.obj ((U.mapHomologicalComplex _).obj (E.obj P))) :=
    (U.mapDerivedCategory.map_isZero hEP).of_iso (U.mapDerivedCategoryFactors.app _).symm
  have hmul : IsIso (DerivedCategory.Q.map (h • 𝟙 P)) :=
    ((DerivedCategory.triangleOfSES hs).isZero₃_iff_isIso₁
      (DerivedCategory.triangleOfSES_distinguished hs)).mp hC
  rw [Functor.map_smul, DerivedCategory.Q.map_id] at hmul
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp]
  exact IsIso.comp_isIso' hmul e.isIso_hom

private theorem isIso_of_complete_fibre
    {K L : DerivedCategory (ModuleCat.{u} (PowerSeries B))} (φ : K ⟶ L)
    (hk : IsDerivedCompleteAt K (PowerSeries.X (R := B)))
    (hl : IsDerivedCompleteAt L (PowerSeries.X (R := B)))
    (hφ : IsIso ((derivedModH B).map φ)) : IsIso φ := by
  obtain ⟨Z, a, b, ht⟩ := distinguished_cocone_triangle φ
  let T := Triangle.mk φ a b
  let D := totalDerivedExtensionScalars.{u,u,0} (PowerSeries.constantCoeff (R := B))
  let h := PowerSeries.X (R := B)
  have hz : IsZero (D.functor.obj Z) :=
    (D.functor.mapTriangle.obj T).isZero₃_of_isIso₁ (D.functor.map_distinguished T ht) hφ
  have hc : IsDerivedCompleteAt Z h :=
    isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang T ht))
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hk)
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hl)
  have : IsIso (h • 𝟙 Z) := param_isIso_of_zero_fibre Z hz
  have hbij : Function.Bijective (fun g : Z ⟶ Z ↦ (h • 𝟙 Z) ≫ g) :=
    ⟨fun _ _ e ↦ (cancel_epi _).mp e,
      fun g ↦ ⟨inv (h • 𝟙 Z) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  apply (T.isZero₃_iff_isIso₁ ht).mp
  exact (IsZero.iff_id_eq_zero Z).mpr
    (DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc hbij (𝟙 _))

end FrameCompleteness

/-- Paper: Complete Theorem III.4.1.2.1 (`3lt:ind`), p. 305 (independence-of-coordinates clause).
For two frames `f, f'` of the same smooth finitely presented `B`-algebra `R`, there exists an
isomorphism `C_{G,g}(R) ≅ C_{G,g'}(R)` in `D(S)` inducing the identity on `Ω•_{R/B}` modulo `h`. -/
theorem IntegralModel.formalGroupDerivative_frame_independence
    {d d' : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R] [Algebra.Smooth (𝓞 H) R]
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    {f' : MvPolynomial (Fin d') (𝓞 H) →ₐ[𝓞 H] R} (t' : FrameTaylor f') :
    ∃ φ : M.framedDerivedComplex t ≅ M.framedDerivedComplex t',
      (derivedModH (𝓞 H)).map φ.hom ≫ M.framedDerivedReductionHom t' =
        M.framedDerivedReductionHom t := by
  obtain ⟨φ, hφ⟩ := M.formalGroupDerivative_lift_cochainMap t t' (𝟙 _)
  erw [HomologicalComplex.extendMap_id, DerivedCategory.Q.map_id, Category.comp_id] at hφ
  have hr := M.framedDerivedReductionHom_isIso t'
  have hs := M.framedDerivedReductionHom_isIso t
  have hm : IsIso ((derivedModH (𝓞 H)).map φ) := IsIso.of_isIso_fac_right hφ
  have := isIso_of_complete_fibre φ (framedComplex_derivedComplete M t)
    (framedComplex_derivedComplete M t') hm
  exact ⟨asIso φ, hφ⟩

/-- Paper: Complete Remark III.4.1.2.2, p. 307. The `S`-linear endomorphism of `B[x]⟦h⟧`
multiplying the `x^n` coefficient by `1 + h` and fixing all other monomials `x^m` (`m ≠ n`). -/
@[expose] def monomialScaleEnd (B : Type u) [CommRing B] (n : ℕ) :
    PowerSeries (MvPolynomial (Fin 1) B) →ₗ[PowerSeries B]
      PowerSeries (MvPolynomial (Fin 1) B) :=
  let proj : MvPolynomial (Fin 1) B →ₗ[B] MvPolynomial (Fin 1) B :=
    { toFun := fun p ↦ MvPolynomial.monomial (Finsupp.single 0 n) (p.coeff (Finsupp.single 0 n))
      map_add' := fun p q ↦ by
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      map_smul' := fun b p ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul, MvPolynomial.C_mul_monomial] }
  let liftProj :
      PowerSeries (MvPolynomial (Fin 1) B) →ₗ[PowerSeries B]
        PowerSeries (MvPolynomial (Fin 1) B) :=
    { toFun := fun a ↦ PowerSeries.mk fun k ↦ proj (PowerSeries.coeff k a)
      map_add' := fun a b ↦ PowerSeries.ext fun k ↦ by
        simp only [PowerSeries.coeff_mk, map_add]
      map_smul' := fun s a ↦ PowerSeries.ext fun k ↦ by
        simp only [PowerSeries.coeff_mk, RingHom.id_apply]
        change proj (PowerSeries.coeff k
            (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s * a)) =
          PowerSeries.coeff k
            (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s *
              PowerSeries.mk fun m ↦ proj (PowerSeries.coeff m a))
        simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
          map_sum, ← Algebra.smul_def, map_smul] }
  LinearMap.id + (PowerSeries.X : PowerSeries B) • liftProj

/-- Paper: Complete Remark III.4.1.2.2, p. 307. Degree-`k` component of the block-scaling
endomorphism on `C_{G,g}(B[x])` multiplying `x^p` (in degree `0`) and `x^{p-1} dx` (in degree `1`)
by `1 + h` and fixing all other monomials. -/
@[expose] def lineBlockScaleDeg (B : Type u) [CommRing B] (p k : ℕ) :
    ((Fin k ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) B)) →ₗ[PowerSeries B]
      ((Fin k ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) B)) :=
  match k with
  | 0 => LinearMap.pi fun I ↦ (monomialScaleEnd B p).comp (LinearMap.proj I)
  | 1 => LinearMap.pi fun I ↦ (monomialScaleEnd B (p - 1)).comp (LinearMap.proj I)
  | _ + 2 => LinearMap.id

section LineProjection

private def lineCoeffProjection (B : Type u) [CommRing B] (n : ℕ) :
    MvPolynomial (Fin 1) B →ₗ[B] MvPolynomial (Fin 1) B where
  toFun a := MvPolynomial.monomial (Finsupp.single 0 n) (a.coeff (Finsupp.single 0 n))
  map_add' a b := by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  map_smul' b a := by
    simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul, MvPolynomial.C_mul_monomial]

private def lineSeriesProjection (B : Type u) [CommRing B] (n : ℕ) :
    PowerSeries (MvPolynomial (Fin 1) B) →ₗ[PowerSeries B] PowerSeries (MvPolynomial (Fin 1) B) where
  toFun a := PowerSeries.mk fun k ↦ lineCoeffProjection B n (PowerSeries.coeff k a)
  map_add' a b := PowerSeries.ext fun k ↦ by simp only [PowerSeries.coeff_mk, map_add]
  map_smul' s a := PowerSeries.ext fun k ↦ by
    simp only [PowerSeries.coeff_mk, RingHom.id_apply]
    change lineCoeffProjection B n (PowerSeries.coeff k
        (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s * a)) =
      PowerSeries.coeff k (PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) s *
        PowerSeries.mk fun m ↦ lineCoeffProjection B n (PowerSeries.coeff m a))
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      map_sum, ← Algebra.smul_def, map_smul]

private theorem lineSeriesProjection_coeff (B : Type u) [CommRing B] (n k : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    PowerSeries.coeff k (lineSeriesProjection B n a) =
      lineCoeffProjection B n (PowerSeries.coeff k a) := by
  simp only [lineSeriesProjection, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]

private theorem monomialScaleEnd_apply_eq (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    monomialScaleEnd B n a = a + (PowerSeries.X : PowerSeries B) • lineSeriesProjection B n a := rfl

private theorem lineCoeffProjection_X_pow (B : Type u) [CommRing B] (n m : ℕ) :
    lineCoeffProjection B n ((MvPolynomial.X 0 : MvPolynomial (Fin 1) B) ^ m) =
      if m = n then (MvPolynomial.X 0) ^ m else 0 := by
  simp only [lineCoeffProjection, LinearMap.coe_mk, AddHom.coe_mk,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, Finsupp.unique_single_eq_iff]
  split_ifs with h
  · subst m
    rfl
  · rw [map_zero]

private def lineTaylorWeight
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j : ℕ) :
    Module.End (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)) :=
  ∑ r ∈ Finset.Icc 1 (j + 1),
    (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)) (M.newtonCoeff j r) *
      MvPolynomial.X 0 ^ (r - 1)) •
      (((PowerSeries.coeff r).restrictScalars (𝓞 H)).comp (t.lift 0).toLinearMap)

private theorem line_direction_coeff
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (k : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) :
    PowerSeries.coeff k (M.framedDirection t 0 a) =
      ∑ j ∈ Finset.range (k + 1), lineTaylorWeight M t j (PowerSeries.coeff (k-j) a) := by
  simp only [IntegralModel.framedDirection, PowerSeries.coeff_mk, lineTaylorWeight,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, AlgHom.id_apply, smul_eq_mul]

private theorem lineTaylorWeight_X_pow
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j m : ℕ) :
    lineTaylorWeight M t j (MvPolynomial.X 0 ^ (m + 1)) =
      PowerSeries.coeff j (M.scalarQuotient (m + 1 : ℕ)) •
        (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) (𝓞 H)) := by
  have h := congrArg (PowerSeries.coeff j) ((M.framedDirection_spec t 0).2 m)
  simp only [AlgHom.id_apply] at h
  rw [line_direction_coeff, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, Finset.sum_eq_single j] at h
  · simpa only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      Algebra.smul_def] using h
  · intro l hl hlj
    have hs : j-l ≠ 0 := by rw [Finset.mem_range] at hl; omega
    simp only [PowerSeries.coeff_C, ite_eq_right hs, map_zero]
  · simp only [Finset.mem_range, Nat.lt_succ_self, not_true_eq_false, false_implies]

private theorem lineTaylorWeight_one
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j : ℕ) :
    lineTaylorWeight M t j 1 = 0 := by
  simp only [lineTaylorWeight, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_one]
  apply Finset.sum_eq_zero
  intro r hr
  have hr0 : r ≠ 0 := by
    have := (Finset.mem_Icc.mp hr).1
    omega
  simp only [PowerSeries.coeff_one, ite_eq_right hr0, smul_zero]

private theorem lineTaylorWeight_projection
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (j p : ℕ) (hp : 1 ≤ p)
    (a : MvPolynomial (Fin 1) (𝓞 H)) :
    lineCoeffProjection (𝓞 H) (p - 1) (lineTaylorWeight M t j a) =
      lineTaylorWeight M t j (lineCoeffProjection (𝓞 H) p a) := by
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial s b =>
    rw [Finsupp.unique_single s]
    have hmul : MvPolynomial.monomial (Finsupp.single (0 : Fin 1) (s 0)) b =
        b • (MvPolynomial.X 0 ^ s 0 : MvPolynomial (Fin 1) (𝓞 H)) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial]
    rw [show (default : Fin 1) = 0 from rfl, hmul]
    simp only [map_smul]
    congr 1
    cases hm : s 0 with
    | zero =>
      rw [lineCoeffProjection_X_pow, ite_eq_right (by omega : 0 ≠ p), pow_zero,
        lineTaylorWeight_one, map_zero, map_zero]
    | succ m =>
      simp only [lineTaylorWeight_X_pow, map_smul, lineCoeffProjection_X_pow]
      by_cases h : m + 1 = p
      · rw [ite_eq_left h, ite_eq_left (by omega : m = p - 1), lineTaylorWeight_X_pow]
      · simp only [h, ite_eq_right (by omega : m ≠ p - 1), ite_false, smul_zero, map_zero]

private theorem line_framedDirection_seriesProjection
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (p : ℕ) (hp : 1 ≤ p)
    (a : PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) :
    lineSeriesProjection (𝓞 H) (p - 1) (M.framedDirection t 0 a) =
      M.framedDirection t 0 (lineSeriesProjection (𝓞 H) p a) := by
  apply PowerSeries.ext
  intro k
  simp only [lineSeriesProjection_coeff, line_direction_coeff, map_sum,
    lineTaylorWeight_projection M t _ p hp]

private theorem line_d_zero_apply
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (y : (Fin 0 ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) (I : Fin 1 ↪o Fin 1) :
    ((M.framedComplex t).d 0 1 y) I =
      M.framedDirection t 0 (y ((0 : Fin 1).succAboveOrderEmb.trans I)) := by
  have hd : (M.framedComplex t).d 0 1 = ModuleCat.ofHom (M.framedDifferential t 0) := rfl
  let D := (M.exists_framedLinear t).choose
  have hI : I 0 = 0 := Subsingleton.elim _ _
  rw [hd]
  change (∑ j : Fin 1, ((-1 : ℤ) ^ j.val) •
      ((D (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))) y = _
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, LinearMap.comp_apply, LinearMap.proj_apply, one_zsmul, hI]
  exact (M.exists_framedLinear t).choose_spec 0 _

private theorem monomialScaleEnd_comm_direction
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (p : ℕ) (hp : 1 ≤ p)
    (a : PowerSeries (MvPolynomial (Fin 1) (𝓞 H))) :
    monomialScaleEnd (𝓞 H) (p - 1) (M.framedDirection t 0 a) =
      M.framedDirection t 0 (monomialScaleEnd (𝓞 H) p a) := by
  rw [monomialScaleEnd_apply_eq, monomialScaleEnd_apply_eq,
    line_framedDirection_seriesProjection M t p hp]
  simp only [← (M.exists_framedLinear t).choose_spec, map_add, map_smul]

end LineProjection

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For `p ≥ 1`, scaling `x^p` in degree `0` and
`x^{p-1} dx` in degree `1` by `1 + h` commutes with the formal-group derivative differential on
the polynomial line `B[x]`. -/
theorem IntegralModel.lineBlockScale_comm
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    (M.framedComplex t).d k (k + 1) ≫ ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p (k + 1)) =
      ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p k) ≫ (M.framedComplex t).d k (k + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext I
  cases k with
  | succ k =>
    have h := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at h
    omega
  | zero =>
    exact (congrArg (monomialScaleEnd (𝓞 H) (p - 1)) (line_d_zero_apply M t a I)).trans
      ((monomialScaleEnd_comm_direction M t p hp (a ((0 : Fin 1).succAboveOrderEmb.trans I))).trans
        (line_d_zero_apply M t (lineBlockScaleDeg (𝓞 H) p 0 a) I).symm)

/-- Paper: Complete Remark III.4.1.2.2, p. 307. The explicit self-comparison cochain map on the
polynomial line `C_{G,g}(B[x])` multiplying the block `x^p ↦ s_p x^{p-1} dx` by `1 + h` and
fixing all other blocks. -/
@[expose] def IntegralModel.lineBlockScale
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) :
    M.framedComplex t ⟶ M.framedComplex t :=
  CochainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p k))
    (fun k ↦ M.lineBlockScale_comm t p hp k)

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For `p ≥ 1`, the block-scaling map fixes every
constant power series `s ∈ S = B⟦h⟧` in degree `0`. -/
theorem IntegralModel.lineBlockScale_fixes_constants
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) (s : PowerSeries (𝓞 H)) (I : Fin 0 ↪o Fin 1) :
    ((M.lineBlockScale t p hp).f 0).hom
        (fun _ ↦ PowerSeries.map (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))) s) I =
      PowerSeries.map (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))) s := by
  let a := PowerSeries.map (algebraMap (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))) s
  change monomialScaleEnd (𝓞 H) p a = a
  have hp0 : Finsupp.single (0 : Fin 1) p ≠ 0 := by
    intro h
    have := Finsupp.single_eq_zero.mp h
    omega
  have hz : lineSeriesProjection (𝓞 H) p a = 0 := by
    apply PowerSeries.ext
    intro k
    rw [lineSeriesProjection_coeff, PowerSeries.coeff_map]
    simp only [lineCoeffProjection, LinearMap.coe_mk, AddHom.coe_mk,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hp0), map_zero]
  rw [monomialScaleEnd_apply_eq, hz, smul_zero, add_zero]

section LineScalingInverse

private theorem lineSeriesProjection_idempotent (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    lineSeriesProjection B n (lineSeriesProjection B n a) = lineSeriesProjection B n a := by
  apply PowerSeries.ext
  intro k
  simp only [lineSeriesProjection_coeff, lineCoeffProjection, LinearMap.coe_mk,
    AddHom.coe_mk, MvPolynomial.coeff_monomial, ite_true]

private theorem monomialScaleEnd_bijective (B : Type u) [CommRing B] (n : ℕ) :
    Function.Bijective (monomialScaleEnd B n) := by
  let X := PowerSeries.X (R := B)
  let P := lineSeriesProjection B n
  obtain ⟨u, hu⟩ : IsUnit (1 + X) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simpa only [X, map_add, map_one, PowerSeries.constantCoeff_X, add_zero] using
      (isUnit_one : IsUnit (1 : B))
  have huinv : (↑u : PowerSeries B) * ↑u⁻¹ = 1 := u.mul_inv
  have hinvu : (↑u⁻¹ : PowerSeries B) * ↑u = 1 := u.inv_mul
  have hPP (a) : P (P a) = P a := lineSeriesProjection_idempotent B n a
  have hproj (a) : P (monomialScaleEnd B n a) = (u : PowerSeries B) • P a := by
    rw [monomialScaleEnd_apply_eq, map_add]
    change P a + P (X • P a) = _
    rw [map_smul, hPP, hu, add_smul, one_smul]
  refine ⟨(injective_iff_map_eq_zero (monomialScaleEnd B n)).2 ?_, ?_⟩
  · intro a ha
    have hPa := hproj a
    rw [ha, map_zero] at hPa
    have hz := congrArg (fun b : PowerSeries (MvPolynomial (Fin 1) B) ↦
      (↑u⁻¹ : PowerSeries B) • b) hPa.symm
    rw [smul_smul, hinvu, one_smul, smul_zero] at hz
    rw [monomialScaleEnd_apply_eq] at ha
    change a + X • P a = 0 at ha
    simpa only [hz, smul_zero, add_zero] using ha
  · intro b
    let a := b - (X * ↑u⁻¹) • P b
    have hsc : 1 - X * ↑u⁻¹ = (↑u⁻¹ : PowerSeries B) := by
      rw [hu] at huinv
      linear_combination -huinv
    have ha : P a = (↑u⁻¹ : PowerSeries B) • P b := by
      dsimp only [a]
      rw [map_sub, map_smul, hPP]
      calc
        _ = (1 - X * ↑u⁻¹) • P b := by rw [sub_smul, one_smul]
        _ = _ := by rw [hsc]
    refine ⟨a, ?_⟩
    rw [monomialScaleEnd_apply_eq]
    change a + X • P a = b
    rw [ha, smul_smul]
    exact sub_add_cancel _ _

end LineScalingInverse

/-- Paper: Complete Remark III.4.1.2.2, p. 307. Because `1 + h ∈ Sˣ`, the block-scaling map
`M.lineBlockScale t p hp` is an automorphism of `C_{G,g}(B[x])`. -/
theorem IntegralModel.lineBlockScale_isIso
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) :
    IsIso (M.lineBlockScale t p hp) := by
  let (k : ℕ) : IsIso ((M.lineBlockScale t p hp).f k) := by
    change IsIso (ModuleCat.ofHom (lineBlockScaleDeg (𝓞 H) p k))
    rw [ConcreteCategory.isIso_iff_bijective]
    cases k with
    | zero => exact Function.Bijective.piMap (fun _ ↦ monomialScaleEnd_bijective (𝓞 H) p)
    | succ k =>
      cases k with
      | zero => exact Function.Bijective.piMap (fun _ ↦ monomialScaleEnd_bijective (𝓞 H) (p-1))
      | succ k => exact Function.bijective_id
  exact HomologicalComplex.Hom.isIso_of_components _

section MonomialScaleReduction

private theorem monomialScaleEnd_constantCoeff (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    PowerSeries.constantCoeff (monomialScaleEnd B n a) = PowerSeries.constantCoeff a := by
  rw [monomialScaleEnd_apply_eq]
  change PowerSeries.constantCoeff (a +
    PowerSeries.map (algebraMap B (MvPolynomial (Fin 1) B)) PowerSeries.X *
      lineSeriesProjection B n a) = _
  rw [PowerSeries.map_X, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]

private theorem lineBlockScale_reduction_degree (p k : ℕ) :
    let B := 𝓞 H
    let f := AlgHom.id B (MvPolynomial (Fin 1) B)
    let q := PowerSeries.constantCoeff (R := B)
    (ModuleCat.extendScalars q).map (ModuleCat.ofHom (lineBlockScaleDeg B p k)) ≫
      framedDegreeReductionMap f k = framedDegreeReductionMap f k := by
  let B := 𝓞 H
  let f := AlgHom.id B (MvPolynomial (Fin 1) B)
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (PowerSeries.constantCoeff (R := B))
  let a := ModuleCat.ofHom (lineBlockScaleDeg B p k)
  let e := framedDegreeToRestrictedDeRham f k
  have hcoef (z : (Fin k ↪o Fin 1) → PowerSeries (MvPolynomial (Fin 1) B)) (I : Fin k ↪o Fin 1) :
      PowerSeries.constantCoeff (lineBlockScaleDeg B p k z I) =
        PowerSeries.constantCoeff (z I) := by
    match k with
    | 0 => exact monomialScaleEnd_constantCoeff B p (z I)
    | 1 => exact monomialScaleEnd_constantCoeff B (p - 1) (z I)
    | _ + 2 => rfl
  have he : a ≫ e = e := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (∑ I, PowerSeries.constantCoeff (lineBlockScaleDeg B p k z I) •
        exteriorPower.ιMulti _ k (fun j ↦ KaehlerDifferential.D B _ (f (MvPolynomial.X (I j))))) =
      ∑ I, PowerSeries.constantCoeff (z I) •
        exteriorPower.ιMulti _ k (fun j ↦ KaehlerDifferential.D B _ (f (MvPolynomial.X (I j))))
    simp only [hcoef]
  exact (adj.homEquiv_naturality_left_symm a e).symm.trans (congrArg (adj.homEquiv _ _).symm he)

end MonomialScaleReduction

/-- Paper: Complete Remark III.4.1.2.2, p. 307. Modulo `h`, the block-scaling automorphism reduces
to the identity on `Ω•_{B[x]/B}`. -/
theorem IntegralModel.lineBlockScale_modH_eq_id
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : 1 ≤ p) :
    (derivedModH (𝓞 H)).map
        (DerivedCategory.Q.map
          (HomologicalComplex.extendMap (M.lineBlockScale t p hp) ComplexShape.embeddingUpNat)) ≫
      M.framedDerivedReductionHom t =
      M.framedDerivedReductionHom t := by
  let B := 𝓞 H
  let q := PowerSeries.constantCoeff (R := B)
  let F := ModuleCat.extendScalars.{u, u, u} q
  let a := M.lineBlockScale t p hp
  let K := M.framedComplex t
  let red := M.framedComplexReductionHom t
  have hext : (F.mapHomologicalComplex (ComplexShape.up ℕ)).map a ≫ red = red := by
    ext k : 1
    exact lineBlockScale_reduction_degree (H := H) p k
  let e := ComplexShape.embeddingUpNat
  let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} q
  have hnat := T.comparison.naturality (HomologicalComplex.extendMap a e)
  change T.functor.map (DerivedCategory.Q.map (HomologicalComplex.extendMap a e)) ≫
      T.comparison.app (K.extend e) =
    T.comparison.app (K.extend e) ≫ DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (HomologicalComplex.extendMap a e)) at hnat
  let κ := HomologicalComplex.mapHomologicalComplexExtendIso F K e
  let comparison := T.comparison.app (K.extend e)
  change T.functor.map (DerivedCategory.Q.map (HomologicalComplex.extendMap a e)) ≫
      (comparison ≫ DerivedCategory.Q.map κ.inv ≫
        DerivedCategory.Q.map (HomologicalComplex.extendMap red e)) =
    comparison ≫ DerivedCategory.Q.map κ.inv ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap red e)
  rw [← Category.assoc]
  change (_ ≫ T.comparison.app (K.extend e)) ≫ _ = _
  rw [hnat]
  erw [Category.assoc, ← Functor.map_comp_assoc]
  dsimp only [κ]
  erw [HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality,
    Functor.map_comp, Category.assoc, ← Functor.map_comp]
  change _ ≫ _ ≫ DerivedCategory.Q.map
    ((e.extendFunctor _).map ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a) ≫
      (e.extendFunctor _).map red) = _
  rw [← Functor.map_comp (e.extendFunctor _), hext]
  rfl

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For every rational prime `p`, `h ∉ (s_p)` in
`S = B⟦h⟧`, so multiplication by `1 + h` acts nontrivially on the direct summand
`S / (s_p) ⊂ H^1(C_{G,g}(B[x]))`. -/
theorem IntegralModel.X_not_mem_span_intQuotient_prime
    (p : ℕ) (hp : Nat.Prime p) :
    PowerSeries.X ∉ Ideal.span ({M.intQuotient (p : ℤ)} : Set (PowerSeries (𝓞 H))) := by
  intro h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
  have h0 := congrArg (PowerSeries.constantCoeff (R := 𝓞 H)) hb
  rw [PowerSeries.constantCoeff_X, map_mul, M.intQuotient_constantCoeff, Int.cast_natCast] at h0
  have hb0 : PowerSeries.constantCoeff b = 0 :=
    (mul_eq_zero.mp h0.symm).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  have h1 := congrArg (PowerSeries.coeff 1) hb
  rw [PowerSeries.coeff_one_X, PowerSeries.coeff_one_mul, hb0, mul_zero, zero_add,
    M.intQuotient_constantCoeff, Int.cast_natCast] at h1
  have hu : IsUnit (p : 𝓞 H) := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1.symm)
  have hn := hu.map (Algebra.norm ℤ)
  rw [Algebra.norm_natCast] at hn
  have hn0 : Module.finrank ℤ (𝓞 H) ≠ 0 := Module.finrank_pos.ne'
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((isUnit_pow_iff hn0).mp hn)

section LineHomology

private theorem lineSeriesProjection_exists_smul (B : Type u) [CommRing B] (n : ℕ)
    (a : PowerSeries (MvPolynomial (Fin 1) B)) :
    ∃ b : PowerSeries B, lineSeriesProjection B n a = b • PowerSeries.C (MvPolynomial.X 0 ^ n) := by
  refine ⟨PowerSeries.mk fun k ↦ (PowerSeries.coeff k a).coeff (Finsupp.single 0 n), ?_⟩
  apply PowerSeries.ext
  intro k
  change PowerSeries.coeff k (lineSeriesProjection B n a) =
    PowerSeries.coeff k (PowerSeries.map _ (PowerSeries.mk _) * PowerSeries.C _)
  rw [lineSeriesProjection_coeff, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
    PowerSeries.coeff_mk, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial]
  rfl

private theorem lineSeriesProjection_C_X_pow (B : Type u) [CommRing B] (n : ℕ) :
    lineSeriesProjection B n (PowerSeries.C ((MvPolynomial.X 0 : MvPolynomial (Fin 1) B) ^ n)) =
      PowerSeries.C (MvPolynomial.X 0 ^ n) := by
  apply PowerSeries.ext
  intro k
  rw [lineSeriesProjection_coeff, PowerSeries.coeff_C]
  split_ifs <;> simp only [lineCoeffProjection_X_pow, ite_true, map_zero]

private theorem homologyMap_eq_one_of_Q_extendMap {S : Type u} [CommRing S]
    {K : CochainComplex (ModuleCat.{u} S) ℕ} {a : K ⟶ K}
    (h : DerivedCategory.Q.map (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat) =
      𝟙 (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) :
    HomologicalComplex.homologyMap a 1 = 𝟙 _ := by
  let e := ComplexShape.embeddingUpNat
  let n : ℤ := 1
  let K' := K.extend e
  let F := DerivedCategory.homologyFunctor (ModuleCat.{u} S) n
  have hF := F.congr_map h
  rw [F.map_id] at hF
  have hZ : HomologicalComplex.homologyMap (HomologicalComplex.extendMap a e) n = 𝟙 _ := by
    apply (cancel_epi ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) n).hom.app K')).mp
    rw [← DerivedCategory.homologyFunctorFactors_hom_naturality, hF, Category.id_comp]
    exact (Category.comp_id ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) n).hom.app K')).symm
  apply (cancel_epi (K.extendHomologyIso e (j := 1) (j' := n) rfl).hom).mp
  rw [← HomologicalComplex.extendHomologyIso_hom_naturality, hZ, Category.id_comp, Category.comp_id]

private theorem lineBlockScale_difference_is_boundary
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) (p : ℕ) (hp : 1 ≤ p)
    (hh : HomologicalComplex.homologyMap (M.lineBlockScale t p hp) 1 = 𝟙 _)
    (z : (M.framedComplex t).X 1) :
    ∃ y : (M.framedComplex t).X 0,
      (M.framedComplex t).d 0 1 y = (M.lineBlockScale t p hp).f 1 z - z := by
  let K := M.framedComplex t
  let a := M.lineBlockScale t p hp
  have hzero : K.d 1 2 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    have h := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at h
    omega
  let : IsIso (K.homologyι 1) := K.isIso_homologyι 1 2 (by simp) hzero
  have ho : HomologicalComplex.opcyclesMap a 1 = 𝟙 _ := by
    apply (cancel_epi (K.homologyι 1)).mp
    rw [← HomologicalComplex.homologyι_naturality, hh, Category.id_comp, Category.comp_id]
  have hc : a.f 1 ≫ K.pOpcycles 1 = K.pOpcycles 1 := by
    rw [← HomologicalComplex.p_opcyclesMap, ho, Category.comp_id]
  let i := (K.opcyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
  have hi : K.pOpcycles 1 ≫ i = (K.sc' 0 1 2).pOpcycles :=
    K.pOpcycles_opcyclesIsoSc'_hom 0 1 2 (by simp) (by simp)
  have hc' : a.f 1 ≫ (K.sc' 0 1 2).pOpcycles = (K.sc' 0 1 2).pOpcycles := by
    rw [← hi, ← Category.assoc, hc]
  exact LinearMap.mem_range.mp (((K.sc' 0 1 2).moduleCat_pOpcycles_eq_iff (a.f 1 z) z).mp
    (congrArg (fun m : K.X 1 ⟶ (K.sc' 0 1 2).opcycles ↦ m z) hc'))

end LineHomology

/-- Paper: Complete Remark III.4.1.2.2, p. 307. For every rational prime `p`, the block-scaling
self-comparison on `C_{G,g}(B[x])` is not equal to the identity in `D(S)`, witnessing
nonuniqueness of individual self-comparisons fixing constants and reducing to the identity
modulo `h`. -/
theorem IntegralModel.lineBlockScale_derived_ne_id
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H))))
    (p : ℕ) (hp : Nat.Prime p) :
    DerivedCategory.Q.map
      (HomologicalComplex.extendMap (M.lineBlockScale t p hp.one_le) ComplexShape.embeddingUpNat) ≠
      𝟙 (M.framedDerivedComplex t) := by
  intro h
  let B := 𝓞 H
  let S := PowerSeries B
  let A := MvPolynomial (Fin 1) B
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let x : A := MvPolynomial.X 0
  let K := M.framedComplex t
  let a := M.lineBlockScale t (n + 1) hp.one_le
  let I : Fin 1 ↪o Fin 1 := (OrderIso.refl _).toOrderEmbedding
  let z : K.X 1 := fun _ ↦ PowerSeries.C (x ^ n)
  have hhom : HomologicalComplex.homologyMap a 1 = 𝟙 _ := homologyMap_eq_one_of_Q_extendMap h
  obtain ⟨y, hy⟩ := lineBlockScale_difference_is_boundary M t (n + 1) hp.one_le hhom z
  let y₀ : PowerSeries A := y ((0 : Fin 1).succAboveOrderEmb.trans I)
  have hy' := congrArg (fun b : K.X 1 ↦ lineSeriesProjection B n (b I)) hy
  have hd := line_d_zero_apply M t y I
  have hproj := line_framedDirection_seriesProjection M t (n + 1) hp.one_le y₀
  change lineSeriesProjection B n (M.framedDirection t 0 y₀) =
    M.framedDirection t 0 (lineSeriesProjection B (n + 1) y₀) at hproj
  change lineSeriesProjection B n ((K.d 0 1) y I) =
    lineSeriesProjection B n (monomialScaleEnd B n (z I) - z I) at hy'
  rw [hd] at hy'
  change lineSeriesProjection B n (M.framedDirection t 0 y₀) = _ at hy'
  rw [hproj, monomialScaleEnd_apply_eq, add_sub_cancel_left, map_smul,
    lineSeriesProjection_idempotent] at hy'
  change M.framedDirection t 0 (lineSeriesProjection B (n + 1) y₀) =
    (PowerSeries.X : S) • lineSeriesProjection B n (PowerSeries.C (x ^ n)) at hy'
  rcases lineSeriesProjection_exists_smul B (n + 1) y₀ with ⟨b, hb⟩
  rw [hb, lineSeriesProjection_C_X_pow] at hy'
  let D := (M.exists_framedLinear t).choose 0
  have hD (c : PowerSeries A) : D c = M.framedDirection t 0 c :=
    (M.exists_framedLinear t).choose_spec 0 c
  rw [← hD, map_smul, hD] at hy'
  have hmono := M.framedDirection_monomial_intQuotient t 0 n
  simp only [AlgHom.id_apply] at hmono
  change M.framedDirection t 0 (PowerSeries.C (MvPolynomial.X 0 ^ (n + 1))) =
    PowerSeries.map (algebraMap B A) (M.intQuotient (n + 1 : ℕ)) * PowerSeries.C (x ^ n) at hmono
  rw [hmono] at hy'
  change PowerSeries.map (algebraMap B A) b *
      (PowerSeries.map (algebraMap B A) (M.intQuotient (n + 1 : ℕ)) * PowerSeries.C (x ^ n)) =
    PowerSeries.map (algebraMap B A) PowerSeries.X * PowerSeries.C (x ^ n) at hy'
  rw [← mul_assoc, ← map_mul] at hy'
  have hX := (PowerSeries.map_injective _ (MvPolynomial.C_injective (σ := Fin 1) (R := B)))
    (mul_right_cancel₀ (fun hz ↦ pow_ne_zero n (MvPolynomial.X_ne_zero (R := B) 0)
      (PowerSeries.C_injective (hz.trans (map_zero PowerSeries.C).symm))) hy')
  exact M.X_not_mem_span_intQuotient_prime (n + 1) hp
    (Ideal.mem_span_singleton.mpr ⟨b, hX.symm.trans (mul_comm _ _)⟩)

end CoordinateIndependence

section DivisionPointReduction

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Vw" => w.adicCompletionIntegers H
local notation "Dw" => PowerSeries (w.adicCompletionIntegers H)

section LocalDivisionReduction

private theorem localDivisionFactor_constantCoeff_eq (j : ℕ) :
    (M.localDivisionFactor v w (j + 1)).constantCoeff =
      algebraMap (𝓞 H) Vw
        (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j) (c.pi v)) := by
  rw [IntegralModel.localDivisionFactor, localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, M.divisionFactor_constantCoeff]

private theorem localFrobenius_constantCoeff_eq (s : LocalGround g v w) (P : Dw) :
    (M.localFrobenius s P).constantCoeff = s.tauInt P.constantCoeff := by
  have h0 : (localDiscMap w (M.idealHom (primeIdeal v)).toPowerSeries).constantCoeff = 0 := by
    rw [localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (M.idealHom (primeIdeal v)).zero_constantCoeff,
      map_zero]
  rw [IntegralModel.localFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero' h0,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

end LocalDivisionReduction

/-- Paper: Complete III.4.1.2.4, p. 308. Modulo `t = d_{v,1}`, each higher division factor
`d_{v,j}` with `j ≥ 2` (written `j + 2`) reduces in `D_w = V_w⟦h⟧` to its constant term
`σ_v^{j+1}(π_v)`, because `Φ_v(h) = h · d_{v,1} ≡ 0 (mod d_{v,1})`. -/
theorem IntegralModel.localDivisionFactor_sub_constantCoeff_mem_span_first
    (s : LocalGround g v w) (j : ℕ) :
    M.localDivisionFactor v w (j + 2) -
        PowerSeries.C (algebraMap (𝓞 H) Vw
          (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ (j + 1)) (c.pi v))) ∈
      Ideal.span ({M.localDivisionFactor v w 1} : Set Dw) := by
  rw [← localDivisionFactor_constantCoeff_eq M (j + 1),
    ← M.localFrobenius_divisionFactor_succ s j, localFrobenius_constantCoeff_eq M s,
    ← M.localFrobenius_C, ← map_sub, Ideal.mem_span_singleton]
  have hd : (PowerSeries.X : Dw) ∣
      M.localDivisionFactor v w (j + 1) -
        PowerSeries.C (M.localDivisionFactor v w (j + 1)).constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hzero : M.localDivisionFactor v w 0 = (PowerSeries.X : Dw) :=
    PowerSeries.map_X (algebraMap (𝓞 H) Vw)
  have hf := map_dvd (M.localFrobenius s) hd
  rw [← hzero, M.localFrobenius_divisionFactor_zero s] at hf
  exact (dvd_mul_left _ _).trans hf

section CofactorValuation

private theorem localDivisionFactor_constantCoeff_irreducible
    (s : LocalGround g v w) (j : ℕ) :
    Irreducible (M.localDivisionFactor v w (j + 1)).constantCoeff := by
  induction j with
  | zero =>
    rw [localDivisionFactor_constantCoeff_eq M 0, pow_zero]
    exact primeGenerator_uniformizer c s.liesOver
  | succ j ih =>
    rw [← M.localFrobenius_divisionFactor_succ s j, localFrobenius_constantCoeff_eq M s]
    exact (MulEquiv.irreducible_iff s.tauInt.toMulEquiv).mpr ih

private theorem localDivisionFactors_cofactor_valuation (s : LocalGround g v w) :
    let e := v.asIdeal.ramificationIdx ℤ
    Valued.v (↑(∏ j ∈ Finset.Icc 2 e, (M.localDivisionFactor v w j).constantCoeff : Vw) :
      w.adicCompletion H) = WithZero.exp (-((e - 1 : ℕ) : ℤ)) := by
  dsimp only
  let e := v.asIdeal.ramificationIdx ℤ
  let val := Valued.v (R := w.adicCompletion H)
  change val ((w.adicCompletionIntegers H).subtype (∏ j ∈ Finset.Icc 2 e,
    (M.localDivisionFactor v w j).constantCoeff)) = _
  rw [map_prod, map_prod]
  calc
    _ = ∏ _j ∈ Finset.Icc 2 e, WithZero.exp (-1 : ℤ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
      exact w.valued_algebraMap_eq_exp_neg_one_of_irreducible
        (localDivisionFactor_constantCoeff_irreducible M s (n + 1))
    _ = _ := by
      rw [Finset.prod_const, Nat.card_Icc, show e + 1 - 2 = e - 1 by omega,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]

end CofactorValuation

/-- Paper: Complete III.4.1.2.4, p. 308. For `t = d_{v,1}`, writing
`s_p(h) = u · d_{v,1} · ∏_{j=2}^e d_{v,j}` in `D_w`, the cofactor `∏_{j=2}^e d_{v,j}` reduces
modulo `d_{v,1}` to an element of `V_w` of normalized `w`-valuation `e - 1` (written
`WithZero.exp (-(e - 1 : ℤ))` in the multiplicative convention), so the Bockstein scalar
`s_p / d_{v,1} mod d_{v,1}` is a unit in `D_w / (d_{v,1})` precisely when `e = 1`. -/
theorem IntegralModel.localBocksteinFactor_valuation_and_unit_iff
    (s : LocalGround g v w) :
    let e := v.asIdeal.ramificationIdx ℤ
    let cof : Dw := ∏ j ∈ Finset.Icc 2 e, M.localDivisionFactor v w j
    ∃ a : Vw,
      cof - PowerSeries.C a ∈ Ideal.span ({M.localDivisionFactor v w 1} : Set Dw) ∧
      Valued.v ((a : Vw) : w.adicCompletion H) = WithZero.exp (-((e - 1 : ℕ) : ℤ)) ∧
      (IsUnit (Ideal.Quotient.mk (Ideal.span ({M.localDivisionFactor v w 1} : Set Dw)) cof) ↔
        e = 1) := by
  dsimp only
  let e := v.asIdeal.ramificationIdx ℤ
  let I : Ideal Dw := Ideal.span {M.localDivisionFactor v w 1}
  let q := Ideal.Quotient.mk I
  let a : Vw := ∏ j ∈ Finset.Icc 2 e, (M.localDivisionFactor v w j).constantCoeff
  have hc : q (∏ j ∈ Finset.Icc 2 e, M.localDivisionFactor v w j) = q (PowerSeries.C a) := by
    dsimp only [a]
    rw [map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_Icc.mp hj).1
    have hh := M.localDivisionFactor_sub_constantCoeff_mem_span_first s (j - 2)
    rw [← localDivisionFactor_constantCoeff_eq M (j - 2 + 1)] at hh
    have heq : j - 2 + 2 = j := Nat.sub_add_cancel hj'
    rw [heq] at hh
    exact sub_eq_zero.mp ((map_sub q _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hh))
  refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp ?_, localDivisionFactors_cofactor_valuation M s, ?_⟩
  · rw [map_sub, hc, sub_self]
  · have he : 0 < e := v.asIdeal.ramificationIdx_pos ℤ
    constructor
    · intro h
      by_contra hne
      have htwo : 2 ∈ Finset.Icc 2 e := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      let r := (IsLocalRing.residue Vw).comp (PowerSeries.constantCoeff (R := Vw))
      have hr : I ≤ RingHom.ker r := by
        refine Ideal.span_le.mpr ?_
        rintro x (rfl : x = M.localDivisionFactor v w 1)
        exact (IsLocalRing.residue_eq_zero_iff _).mpr
          ((IsLocalRing.mem_maximalIdeal _).mpr (localDivisionFactor_constantCoeff_irreducible M s 0).not_isUnit)
      let qres := Ideal.Quotient.lift I r fun x hx ↦ hr hx
      have hu : IsUnit (IsLocalRing.residue Vw a) := by
        have h' : IsUnit (q (PowerSeries.C a)) := hc ▸ h
        have h'' := h'.map qres
        change IsUnit (r (PowerSeries.C a)) at h''
        simpa only [r, RingHom.comp_apply, PowerSeries.constantCoeff_C] using h''
      have hna : ¬ IsUnit a := fun ha ↦
        (localDivisionFactor_constantCoeff_irreducible M s 1).not_isUnit
          (isUnit_of_dvd_unit
            (Finset.dvd_prod_of_mem (fun j ↦ (M.localDivisionFactor v w j).constantCoeff) htwo) ha)
      rw [(IsLocalRing.residue_eq_zero_iff a).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hna)] at hu
      exact not_isUnit_zero hu
    · intro h
      rw [h, show Finset.Icc (2 : ℕ) 1 = ∅ from rfl, Finset.prod_empty, map_one]
      exact isUnit_one

-- TODO(later): needs §III.4.5 (Berthelot–Ogus / BMS décalage `Lη_t` and completed continuous
-- differentials on the formally étale Frobenius-twist lift `R_1`) for the full identification
-- (III.4.1.2.10)–(III.4.1.2.12) in §III.4.1.2.4.

end DivisionPointReduction

/-! ### Polynomial `B`-algebras, de Rham functor, and Theorem III.4.1.3.1 (`3lt:nofun`) -/

section ObstructionToFunctoriality

universe u

/-- Paper: Complete III.4.1.3, p. 308. The category of finitely generated polynomial `B`-algebras
`P_d = B[x_1, …, x_d]` (`d : ℕ`). -/
structure PolynomialAlg (B : Type u) [CommRing B] : Type where
  /-- The number of polynomial indeterminates `d` of `P_d = B[x_1, …, x_d]`. -/
  dim : ℕ

/-- Paper: Complete III.4.1.3, p. 308. Category structure on `PolynomialAlg B`: morphisms
`P_{d₁} ⟶ P_{d₂}` are `B`-algebra homomorphisms `B[x_1, …, x_{d₁}] →ₐ[B] B[x_1, …, x_{d₂}]`. -/
instance instCategoryPolynomialAlg (B : Type u) [CommRing B] :
    Category.{u} (PolynomialAlg B) where
  Hom X Y := MvPolynomial (Fin X.dim) B →ₐ[B] MvPolynomial (Fin Y.dim) B
  id X := AlgHom.id B (MvPolynomial (Fin X.dim) B)
  comp f g := g.comp f
  id_comp _ := AlgHom.comp_id _
  comp_id _ := AlgHom.id_comp _
  assoc _ _ _ := rfl

/-- Paper: Complete Example III.4.1.3.2, p. 309. The three-object full subcategory of
`PolynomialAlg B` spanned by the point (`d = 0`), affine line (`d = 1`), and affine plane
(`d = 2`). -/
structure SmallPolynomialAlg (B : Type u) [CommRing B] : Type where
  /-- Dimension `d ∈ {0, 1, 2}` (point, line, or plane). -/
  dim : Fin 3

/-- Paper: Complete Example III.4.1.3.2, p. 309. Category structure on `SmallPolynomialAlg B`,
with morphisms `B`-algebra homomorphisms between the polynomial rings in `≤ 2` variables. -/
instance instCategorySmallPolynomialAlg (B : Type u) [CommRing B] :
    Category.{u} (SmallPolynomialAlg B) where
  Hom X Y := MvPolynomial (Fin X.dim.val) B →ₐ[B] MvPolynomial (Fin Y.dim.val) B
  id X := AlgHom.id B (MvPolynomial (Fin X.dim.val) B)
  comp f g := g.comp f
  id_comp _ := AlgHom.comp_id _
  comp_id _ := AlgHom.id_comp _
  assoc _ _ _ := rfl

/-- Paper: Complete Example III.4.1.3.2, p. 309. The canonical fully faithful inclusion of the
point-line-plane subcategory into `PolynomialAlg B`. -/
@[expose] def SmallPolynomialAlg.incl (B : Type u) [CommRing B] :
    SmallPolynomialAlg B ⥤ PolynomialAlg B where
  obj X := ⟨X.dim.val⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete III.4.1.3, p. 308. The canonical Taylor lift on the standard polynomial frame
`id : B[x_1, …, x_d] →ₐ[B] B[x_1, …, x_d]`, translating `x_i ↦ x_i + z` and fixing `x_j`
(`j ≠ i`). -/
@[expose] def polyFrameTaylor (H : Type u) [Field H] [NumberField H] (d : ℕ) :
    FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin d) (𝓞 H))) where
  etale := RingHom.Etale.of_bijective Function.bijective_id
  lift i := MvPolynomial.aeval fun j ↦
    PowerSeries.C (MvPolynomial.X j) + if i = j then PowerSeries.X else 0
  origin i a := by
    have hcomp :
        (PowerSeries.constantCoeff (R := MvPolynomial (Fin d) (𝓞 H))).comp
          ((MvPolynomial.aeval (R := 𝓞 H) fun j ↦
            PowerSeries.C (MvPolynomial.X j) + if i = j then PowerSeries.X else 0).toRingHom) =
          RingHom.id (MvPolynomial (Fin d) (𝓞 H)) := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C,
          RingHom.id_apply, MvPolynomial.algebraMap_eq]
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, map_add, PowerSeries.constantCoeff_C, RingHom.id_apply]
        split_ifs <;> simp only [PowerSeries.constantCoeff_X, map_zero, add_zero]
    exact RingHom.congr_fun hcomp a
  shift i j := by
    simp only [AlgHom.id_apply, MvPolynomial.aeval_X]

/-- Paper: Complete III.4.1.3, p. 308. The pullback map on ordinary algebraic de Rham complexes
`Ω•_{A/B} ⟶ Ω•_{A'/B}` induced by a `B`-algebra homomorphism `φ : A →ₐ[B] A'`. -/
@[expose] def deRhamComplexAlgHom {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']
    [Algebra B A] [Algebra B A'] (φ : A →ₐ[B] A') :
    KaehlerDifferential.deRhamComplex B A ⟶ KaehlerDifferential.deRhamComplex B A' :=
  letI : Algebra A A' := φ.toRingHom.toAlgebra
  haveI : IsScalarTower B A A' :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (φ.commutes b).symm
  KaehlerDifferential.deRhamComplexMap B A A'

/-- Paper: Complete III.4.1.3, p. 308. The identity `B`-algebra homomorphism induces the identity
on `Ω•_{A/B}`. -/
theorem deRhamComplexAlgHom_id {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] :
    deRhamComplexAlgHom (AlgHom.id B A) = 𝟙 (KaehlerDifferential.deRhamComplex B A) := by
  have hD : (KaehlerDifferential.map B B A A).restrictScalars A = LinearMap.id := by
    refine LinearMap.ext_on (KaehlerDifferential.span_range_derivation B A) ?_
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.restrictScalars_apply, KaehlerDifferential.map_D, LinearMap.id_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hforms (k : ℕ) : KaehlerDifferential.mapExteriorPower B A A k = LinearMap.id := by
    refine LinearMap.ext_on (exteriorPower.ιMulti_span A k (Ω[A⁄B])) ?_
    rintro _ ⟨ω, rfl⟩
    rw [KaehlerDifferential.mapExteriorPower_ιMulti, LinearMap.id_apply]
    exact congrArg (exteriorPower.ιMulti A k)
      (funext fun i ↦ LinearMap.congr_fun hD (ω i))
  change KaehlerDifferential.deRhamComplexMap B A A = 𝟙 (KaehlerDifferential.deRhamComplex B A)
  ext k x
  exact LinearMap.congr_fun (hforms k) x

/-- Paper: Complete III.4.1.3, p. 308. Pullbacks of algebraic de Rham complexes compose
functorially along `B`-algebra homomorphisms. -/
theorem deRhamComplexAlgHom_comp {B A₁ A₂ A₃ : Type u} [CommRing B] [CommRing A₁] [CommRing A₂]
    [CommRing A₃] [Algebra B A₁] [Algebra B A₂] [Algebra B A₃]
    (φ : A₁ →ₐ[B] A₂) (ψ : A₂ →ₐ[B] A₃) :
    deRhamComplexAlgHom φ ≫ deRhamComplexAlgHom ψ = deRhamComplexAlgHom (ψ.comp φ) := by
  let : Algebra A₁ A₂ := φ.toRingHom.toAlgebra
  let : Algebra A₂ A₃ := ψ.toRingHom.toAlgebra
  let : Algebra A₁ A₃ := (ψ.comp φ).toRingHom.toAlgebra
  let : IsScalarTower B A₁ A₂ := IsScalarTower.of_algebraMap_eq fun b ↦ (φ.commutes b).symm
  let : IsScalarTower B A₂ A₃ := IsScalarTower.of_algebraMap_eq fun b ↦ (ψ.commutes b).symm
  let : IsScalarTower B A₁ A₃ :=
    IsScalarTower.of_algebraMap_eq fun b ↦ ((ψ.comp φ).commutes b).symm
  let : IsScalarTower A₁ A₂ A₃ := IsScalarTower.of_algebraMap_eq' rfl
  let m₁₂ := KaehlerDifferential.map B B A₁ A₂
  let m₂₃ := KaehlerDifferential.map B B A₂ A₃
  let m₁₃ := KaehlerDifferential.map B B A₁ A₃
  have hD : m₂₃.restrictScalars A₁ ∘ₗ m₁₂ = m₁₃ := by
    refine LinearMap.ext_on (KaehlerDifferential.span_range_derivation B A₁) ?_
    rintro _ ⟨x, rfl⟩
    simp only [m₁₂, m₂₃, m₁₃, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      KaehlerDifferential.map_D]
    rw [IsScalarTower.algebraMap_apply A₁ A₂ A₃]
  have hforms (k : ℕ) :
      (KaehlerDifferential.mapExteriorPower B A₂ A₃ k).restrictScalars A₁ ∘ₗ
        KaehlerDifferential.mapExteriorPower B A₁ A₂ k =
          KaehlerDifferential.mapExteriorPower B A₁ A₃ k := by
    refine LinearMap.ext_on (exteriorPower.ιMulti_span A₁ k (Ω[A₁⁄B])) ?_
    rintro _ ⟨ω, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      KaehlerDifferential.mapExteriorPower_ιMulti]
    exact congrArg (exteriorPower.ιMulti A₃ k)
      (funext fun i ↦ LinearMap.congr_fun hD (ω i))
  change KaehlerDifferential.deRhamComplexMap B A₁ A₂ ≫
      KaehlerDifferential.deRhamComplexMap B A₂ A₃ = KaehlerDifferential.deRhamComplexMap B A₁ A₃
  ext k x
  exact LinearMap.congr_fun (hforms k) x

/-- Paper: Complete III.4.1.3, p. 308. The ordinary algebraic de Rham complex as a functor
`PolynomialAlg B ⥤ CochainComplex (ModuleCat B) ℕ` with its usual pullbacks of differential
forms. -/
@[expose] def deRhamPolynomialFunctor (B : Type u) [CommRing B] :
    PolynomialAlg B ⥤ CochainComplex (ModuleCat.{u} B) ℕ where
  obj P := KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin P.dim) B)
  map φ := deRhamComplexAlgHom φ
  map_id P := deRhamComplexAlgHom_id (B := B) (A := MvPolynomial (Fin P.dim) B)
  map_comp φ ψ := (deRhamComplexAlgHom_comp φ ψ).symm

/-- Paper: Complete III.4.1.3, p. 308. The ordinary algebraic de Rham functor into the derived
category `D(B)`, sending `P_d = B[x_1, …, x_d]` to `Ω•_{P_d/B}` with its usual pullbacks. -/
@[expose] def deRhamDerivedPolynomialFunctor (B : Type u) [CommRing B] :
    PolynomialAlg B ⥤ DerivedCategory (ModuleCat.{u} B) :=
  deRhamPolynomialFunctor B ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} B) ⋙
    DerivedCategory.Q

variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.1.3, (III.4.1.3.2), pp. 308–309. Any functor
`C : SmallPolynomialAlg B ⥤ D(S)` (on the point, line, and plane) whose values are isomorphic to
`C_{G,g}(P_d)` and whose derived reduction modulo `h` is naturally isomorphic to ordinary de Rham
forces, at every finite place `w ∣ v` of `H`, a unital ring homomorphism
`λ : B → T = V_w⟦h⟧ / (s_p)` satisfying `λ(a) ≡ a^p (mod h)`. -/
theorem IntegralModel.exists_frobeniusLift_of_functorial_formalGroupDerivative
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))))
    (hval : ∀ P : SmallPolynomialAlg (𝓞 H),
      Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim.val)))
    (hred : Nonempty (C ⋙ derivedModH (𝓞 H) ≅
      SmallPolynomialAlg.incl (𝓞 H) ⋙ deRhamDerivedPolynomialFunctor (𝓞 H))) :
    let Vw := w.adicCompletionIntegers H
    let Dw := PowerSeries Vw
    let I : Ideal Dw := Ideal.span {localDiscMap w (M.intQuotient (residueChar v : ℤ))}
    let qT : Dw →+* Dw ⧸ I := Ideal.Quotient.mk I
    ∃ lam : 𝓞 H →+* Dw ⧸ I,
      ∀ a : 𝓞 H,
        lam a - qT (PowerSeries.C (algebraMap (𝓞 H) Vw a)) ^ residueChar v ∈
          Ideal.span ({qT PowerSeries.X} : Set (Dw ⧸ I)) := by
  sorry

section RamifiedLift

open scoped ENat

-- Work with the full division product in place of adjoining roots of its first two factors.
-- If A represents the image of π, the relation p = π^e b bounds the order of A modulo π
-- from below. The strict inequality below forces A ≡ C(π) Y modulo the first factor with
-- π dividing Y(0). Cancelling C(π)^e in the relation modulo that factor then forces π ∣ b.
private theorem divisionDegrees_sum_gt {Q e : ℕ} (hQ : 1 < Q) (he : 2 ≤ e) :
    e * (Q - 1) < ∑ j ∈ Finset.Icc 1 e, Q ^ (j - 1) * (Q - 1) := by
  have hcard : (Finset.Icc 1 e).card = e := by rw [Nat.card_Icc]; omega
  calc
    _ = ∑ _j ∈ Finset.Icc 1 e, (Q - 1) := by rw [Finset.sum_const, hcard, smul_eq_mul]
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro j _
        exact Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < Q) _)
      · refine ⟨2, Finset.mem_Icc.mpr ⟨by decide, he⟩, ?_⟩
        rw [show 2 - 1 = (1 : ℕ) from rfl, pow_one]
        exact lt_mul_of_one_lt_left (by omega) hQ

-- Reduction of all the factors forces the order strictly above the first degree.
private theorem residue_order_gt_first {k : Type*} [CommRing k] [IsDomain k] {e m N : ℕ}
    {A U : PowerSeries k} (hlt : e * m < N) (hu : IsUnit U)
    (hd : PowerSeries.X ^ N ∣ A ^ e * U) : (m : ℕ∞) < A.order := by
  obtain ⟨z, hz⟩ := hd
  have ho := congrArg PowerSeries.order hz
  rw [PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit hu, add_zero,
    PowerSeries.order_pow, PowerSeries.order_mul, PowerSeries.order_X_pow] at ho
  by_contra! h
  have hle : (N : ℕ∞) ≤ e • (m : ℕ∞) := calc
    _ ≤ (N : ℕ∞) + z.order := le_self_add
    _ = e • A.order := ho.symm
    _ ≤ _ := by rw [nsmul_eq_mul, nsmul_eq_mul]; exact mul_le_mul_right h _
  rw [nsmul_eq_mul, ← Nat.cast_mul] at hle
  exact hlt.not_ge (Nat.cast_le.mp hle)

variable {V : Type*} [CommRing V] [IsDomain V]

private theorem cancel_prime_pow_dvd {A : Type*} [CommRing A] [IsDomain A]
    {r d z : A} (hr : Prime r) (hd : ¬r ∣ d) {e : ℕ} (h : d ∣ r ^ e * z) : d ∣ z := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := hr.pow_dvd_of_dvd_mul_left e hd (show r ^ e ∣ d * b from ⟨z, hb.symm⟩)
  rw [hc, mul_left_comm d] at hb
  exact ⟨c, mul_left_cancel₀ (pow_ne_zero _ hr.ne_zero) hb⟩

-- Modulo the first factor, A is a multiple of C π by a series of nonunit constant term.
private theorem lift_multiple_on_first {π : V} (hπ : Prime π)
    {D A : PowerSeries V} {p m : ℕ} (hp : 2 ≤ p) (ha : A.constantCoeff = π ^ p)
    (hd : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) D = PowerSeries.X ^ m)
    (ho : (m : ℕ∞) < (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) A).order) :
    ∃ Y : PowerSeries V, π ∣ Y.constantCoeff ∧ D ∣ A - PowerSeries.C π * Y := by
  let q := Ideal.Quotient.mk (Ideal.span {π})
  have hdiv : PowerSeries.X ^ (m+1) ∣ PowerSeries.map q A := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    exact PowerSeries.coeff_of_lt_order j
      (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)) ho)
  obtain ⟨z, hz⟩ := hdiv
  obtain ⟨Z, rfl⟩ := PowerSeries.map_surjective q Ideal.Quotient.mk_surjective z
  have hm : PowerSeries.C π ∣ A - D * (PowerSeries.X * Z) := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub, map_mul, hd, map_mul,
      PowerSeries.map_X, hz, pow_succ, mul_assoc, sub_self]
  obtain ⟨Y, hY⟩ := hm
  refine ⟨Y, ?_, PowerSeries.X * Z, by rw [← hY, sub_sub_cancel]⟩
  have hc := congrArg PowerSeries.constantCoeff hY
  rw [map_sub, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, mul_zero, sub_zero,
    ha, map_mul, PowerSeries.constantCoeff_C] at hc
  obtain ⟨t, ht⟩ := pow_dvd_pow π hp
  rw [ht, pow_two, mul_assoc] at hc
  exact ⟨t, (mul_left_cancel₀ hπ.ne_zero hc).symm⟩

private theorem first_division_contradiction {π b : V} (hπ : Prime π) (hb : IsUnit b)
    {A U D : PowerSeries V} {e m p : ℕ} (he : 0 < e) (hp : 2 ≤ p)
    (ha : A.constantCoeff = π ^ p) (hd₀ : π ∣ D.constantCoeff)
    (hd : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) D = PowerSeries.X ^ m)
    (ho : (m : ℕ∞) < (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) A).order)
    (h : D ∣ A ^ e * U - PowerSeries.C (π ^ e * b)) : False := by
  have : (Ideal.span ({π} : Set V)).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  obtain ⟨Y, hy, hdY⟩ := lift_multiple_on_first hπ hp ha hd ho
  have hpow := (hdY.trans (sub_dvd_pow_sub_pow A (PowerSeries.C π * Y) e)).mul_right U
  have hD : D ∣ PowerSeries.C π ^ e * (Y ^ e * U - PowerSeries.C b) := by
    rw [map_mul, map_pow] at h
    rw [sub_mul, mul_pow] at hpow
    rw [mul_sub, ← mul_assoc]
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h hpow
  have hnd : ¬ PowerSeries.C π ∣ D := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, hd]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  have hz := map_dvd PowerSeries.constantCoeff
    (cancel_prime_pow_dvd (PowerSeries.prime_C_iff.mpr hπ) hnd hD)
  rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C] at hz
  have hdiv := (hy.pow he.ne').mul_right U.constantCoeff
  exact hπ.not_isUnit (isUnit_of_dvd_unit ((dvd_sub_right hdiv).mp (hd₀.trans hz)) hb)

private theorem division_product_contradiction {π b : V} (hπ : Prime π) (hb : IsUnit b)
    {A U : PowerSeries V} {e Q p : ℕ} (he : 2 ≤ e) (hQ : 1 < Q) (hp : 2 ≤ p)
    (ha : A.constantCoeff = π ^ p) (hu : IsUnit U) (D : ℕ → PowerSeries V)
    (hd₀ : π ∣ (D 1).constantCoeff)
    (hd : ∀ j : ℕ, PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) (D (j + 1)) =
      PowerSeries.X ^ (Q ^ j * (Q - 1)))
    (h : (∏ j ∈ Finset.Icc 1 e, D j) ∣ A ^ e * U - PowerSeries.C (π ^ e * b)) : False := by
  have : (Ideal.span ({π} : Set V)).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let ρ := PowerSeries.map q
  have hπ₀ : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hzero : ρ (PowerSeries.C (π ^ e * b)) = 0 := by
    dsimp only [ρ]
    rw [PowerSeries.map_C, map_mul, map_pow, hπ₀, zero_pow (by omega : e ≠ 0), zero_mul, map_zero]
  have hprod : ρ (∏ j ∈ Finset.Icc 1 e, D j) =
      PowerSeries.X ^ (∑ j ∈ Finset.Icc 1 e, Q ^ (j - 1) * (Q - 1)) := by
    rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    rw [Nat.add_sub_cancel]
    exact hd n
  have hr := map_dvd ρ h
  rw [hprod, map_sub, hzero, sub_zero, map_mul, map_pow] at hr
  have ho := residue_order_gt_first (divisionDegrees_sum_gt hQ he) (hu.map ρ) hr
  have hd₁ := hd 0
  rw [pow_zero, one_mul] at hd₁
  exact first_division_contradiction hπ hb (by omega : 0 < e) hp ha hd₀ hd₁ ho
    ((Finset.dvd_prod_of_mem D (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans h)

private theorem lift_series_representative {B : Type*} [CommRing B] (i : B →+* V)
    (I : Ideal (PowerSeries V)) (p : ℕ) (lam : B →+* PowerSeries V ⧸ I) (a : B)
    (ha : lam a - Ideal.Quotient.mk I (PowerSeries.C (i a)) ^ p ∈
      Ideal.span {Ideal.Quotient.mk I PowerSeries.X}) :
    ∃ A : PowerSeries V, Ideal.Quotient.mk I A = lam a ∧ A.constantCoeff = i a ^ p := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨Z, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨PowerSeries.X * Z + PowerSeries.C (i a) ^ p, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, ← hz, sub_add_cancel]
  · rw [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add, map_pow,
      PowerSeries.constantCoeff_C]

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "Vw" => w.adicCompletionIntegers H

-- The chosen global generator divides p to exactly the specified exponent at w.
private theorem residueChar_pi_factor (M : IntegralModel c) (s : LocalGround g v w) :
    ∃ b : 𝓞 H, (residueChar v : 𝓞 H) = c.pi v ^ v.asIdeal.ramificationIdx ℤ * b ∧
      IsUnit (algebraMap (𝓞 H) Vw b) := by
  let e := v.asIdeal.ramificationIdx ℤ
  let π := algebraMap (𝓞 H) Vw (c.pi v)
  have hπ : Irreducible π := primeGenerator_uniformizer c s.liesOver
  have hmem : (residueChar v : 𝓞 F) ∈ v.asIdeal ^ e := by
    dsimp only [e]
    rw [ramificationIdx_eq_multiplicity_residueChar]
    exact Ideal.le_of_dvd (pow_multiplicity_dvd _ _) (Ideal.mem_span_singleton_self _)
  have h := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 H)) hmem
  rw [map_natCast, Ideal.map_pow, ← c.generates, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨b, hb, ?_⟩
  obtain ⟨u, hu⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod s.liesOver
  have h₀ := congrArg PowerSeries.constantCoeff hu
  rw [localDiscMap, PowerSeries.constantCoeff_map, M.intQuotient_constantCoeff,
    Int.cast_natCast, hb, map_mul, map_pow, map_mul, map_prod] at h₀
  have ha := Associated.prod (Finset.Icc 1 e)
    (fun j ↦ (M.localDivisionFactor v w j).constantCoeff) (fun _ ↦ π) (by
      intro j hj
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
      exact IsDiscreteValuationRing.associated_of_irreducible _
        (localDivisionFactor_constantCoeff_irreducible M s n) hπ)
  rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at ha
  have hass : Associated (π ^ e * algebraMap (𝓞 H) Vw b) (π ^ e) := by
    rw [h₀]
    exact (associated_unit_mul_left _ _ (u.isUnit.map PowerSeries.constantCoeff)).trans ha
  obtain ⟨a, ha'⟩ := hass.symm
  exact ⟨a, mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) ha'⟩

private theorem localDivisionFactor_reduce_pi (s : LocalGround g v w) (j : ℕ) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {algebraMap (𝓞 H) Vw (c.pi v)}))
      (M.localDivisionFactor v w (j + 1)) =
        PowerSeries.X ^ (v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1)) := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  rw [← (primeGenerator_uniformizer c s.liesOver).maximalIdeal_eq,
    ← localUniformizer_span_eq_maximalIdeal s a ha]
  exact M.localDivisionFactor_mod_uniformizer s a ha j

end RamifiedLift

/-- Paper: Complete III.4.1.3, (III.4.1.3.2), p. 309. If `v` is ramified over `p` (`e_v ≥ 2`),
there is no unital ring homomorphism `λ : B → V_w⟦h⟧ / (s_p)` satisfying `λ(a) ≡ a^p (mod h)`,
because evaluating `λ(ϖ) = ϖ^p + h z(h)` at roots `t_1, t_2` of `d_{v,1}, d_{v,2}` forces the
first unit coefficient of `z` to lie simultaneously at the distinct indices `m_1 - 1` and
`m_2 - 1`. -/
theorem IntegralModel.no_frobeniusLift_of_ramified
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    (hv : 2 ≤ v.asIdeal.ramificationIdx ℤ) :
    let Vw := w.adicCompletionIntegers H
    let Dw := PowerSeries Vw
    let I : Ideal Dw := Ideal.span {localDiscMap w (M.intQuotient (residueChar v : ℤ))}
    let qT : Dw →+* Dw ⧸ I := Ideal.Quotient.mk I
    ¬ ∃ lam : 𝓞 H →+* Dw ⧸ I,
      ∀ a : 𝓞 H,
        lam a - qT (PowerSeries.C (algebraMap (𝓞 H) Vw a)) ^ residueChar v ∈
          Ideal.span ({qT PowerSeries.X} : Set (Dw ⧸ I)) := by
  let V := w.adicCompletionIntegers H
  let i := algebraMap (𝓞 H) V
  let p := residueChar v
  let e := v.asIdeal.ramificationIdx ℤ
  let S := localDiscMap w (M.intQuotient (p : ℤ))
  let I : Ideal (PowerSeries V) := Ideal.span {S}
  let q := Ideal.Quotient.mk I
  dsimp only
  rintro ⟨lam, hlam⟩
  obtain ⟨b, hb, hbu⟩ := residueChar_pi_factor M s
  obtain ⟨A, hA, ha⟩ := lift_series_representative i I p lam (c.pi v) (hlam _)
  obtain ⟨U, hU, hu⟩ := lift_series_representative i I p lam b (hlam _)
  have hrel : q (A ^ e * U) = q (PowerSeries.C (i (c.pi v) ^ e * i b)) := by
    have h₁ := congrArg lam hb
    have h₂ := congrArg i hb
    rw [map_natCast, map_mul, map_pow] at h₁ h₂
    rw [map_mul, map_pow, hA, hU, ← h₁, ← h₂, map_natCast, map_natCast]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hrel)
  obtain ⟨u, hS⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod s.liesOver
  have hπ : Irreducible (i (c.pi v)) := primeGenerator_uniformizer c s.liesOver
  have hQ : 1 < v.asIdeal.absNorm :=
    lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
      (fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  refine division_product_contradiction hπ.prime hbu hv hQ (residueChar_prime v).two_le ha
    (U := U) (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact hbu.pow p))
    (M.localDivisionFactor v w) ?_ (localDivisionFactor_reduce_pi M s) ?_
  · exact (IsDiscreteValuationRing.associated_of_irreducible _ hπ
      (localDivisionFactor_constantCoeff_irreducible M s 0)).dvd
  · exact (show (∏ j ∈ Finset.Icc 1 e, M.localDivisionFactor v w j) ∣ S from
      ⟨u, hS.trans (mul_comm _ _)⟩).trans hd

/-- Paper: Complete Theorem III.4.1.3.1 (`3lt:nofun`), p. 308; Example III.4.1.3.2, p. 309.
Sharpened obstruction already on the point, line, and plane (`SmallPolynomialAlg B`): if some
finite place `v` of `F` is ramified over `p`, there is no functor from `{B, B[x], B[x_1, x_2]}`
to `D(S)` whose values are isomorphic to `C_{G,g}(P_d)` and whose derived reduction modulo `h` is
naturally isomorphic to ordinary de Rham with its usual pullbacks. -/
theorem IntegralModel.no_functorial_formalGroupDerivative_small
    (v : HeightOneSpectrum (𝓞 F)) (hv : 2 ≤ v.asIdeal.ramificationIdx ℤ) :
    ¬ ∃ C : SmallPolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))),
      (∀ P : SmallPolynomialAlg (𝓞 H),
        Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim.val))) ∧
      Nonempty (C ⋙ derivedModH (𝓞 H) ≅
        SmallPolynomialAlg.incl (𝓞 H) ⋙ deRhamDerivedPolynomialFunctor (𝓞 H)) := by
  rintro ⟨C, hval, hred⟩
  let : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hPv⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) v.asIdeal
  let : P.IsMaximal := hP
  let w : HeightOneSpectrum (𝓞 H) := ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  let s := (localGround_nonempty g (w := w) hPv).some
  exact M.no_frobeniusLift_of_ramified s hv
    (M.exists_frobeniusLift_of_functorial_formalGroupDerivative s C hval hred)

/-- Paper: Complete Theorem III.4.1.3.1 (`3lt:nofun`), p. 308 (Ramification and pullbacks).
Suppose some finite place `v` of `F` is ramified over `p` (`e_v ≥ 2`). There is no functor from
polynomial `B`-algebras to `D(S)` whose values are isomorphic to `C_{G,g}(P_d)` in polynomial
coordinates and whose derived reduction modulo `h` is naturally isomorphic to ordinary de Rham
with its usual pullbacks. No multiplication on the complexes is required. -/
theorem IntegralModel.no_functorial_formalGroupDerivative
    (v : HeightOneSpectrum (𝓞 F)) (hv : 2 ≤ v.asIdeal.ramificationIdx ℤ) :
    ¬ ∃ C : PolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))),
      (∀ P : PolynomialAlg (𝓞 H),
        Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim))) ∧
      Nonempty (C ⋙ derivedModH (𝓞 H) ≅ deRhamDerivedPolynomialFunctor (𝓞 H)) := by
  rintro ⟨C, hval, ⟨hred⟩⟩
  let incl := SmallPolynomialAlg.incl (𝓞 H)
  refine M.no_functorial_formalGroupDerivative_small v hv
    ⟨incl ⋙ C, fun P ↦ hval (incl.obj P), ⟨?_⟩⟩
  exact Functor.associator incl C (derivedModH (𝓞 H)) ≪≫ Functor.isoWhiskerLeft incl hred

/-- Paper: Complete III.4.1.3, p. 309 (Minkowski discriminant bound, citing Neukirch Ch. III,
(2.17)–(2.18)). Every number field `F ≠ ℚ` (i.e. `[F : ℚ] > 1`) has at least one ramified finite
prime `v` (`e_v ≥ 2`). -/
theorem exists_ramified_place_of_one_lt_finrank
    (K : Type*) [Field K] [NumberField K] (hK : 1 < Module.finrank ℚ K) :
    ∃ v : HeightOneSpectrum (𝓞 K), 2 ≤ v.asIdeal.ramificationIdx ℤ := by
  obtain ⟨P, hP, hram⟩ :=
    NumberField.exists_not_isUnramifiedAt_int (K := K) (𝒪 := 𝓞 K) hK.ne'
  let : P.IsMaximal := hP
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hpos := P.ramificationIdx_pos ℤ
  have hne : P.ramificationIdx ℤ ≠ 1 :=
    fun he ↦ hram (Ideal.ramificationIdx_eq_one_iff.mp he)
  exact ⟨v, by change 2 ≤ P.ramificationIdx ℤ; omega⟩

/-- Paper: Complete III.4.1.3, p. 309 (corollary of Theorem III.4.1.3.1 via Minkowski's bound).
Over the full ring of integers of any number field `F ≠ ℚ` (`[F : ℚ] > 1`), there is no functor
from polynomial `B`-algebras to `D(S)` lifting the formal-group derivative complexes with natural
ordinary de Rham pullbacks modulo `h`. -/
theorem IntegralModel.no_functorial_formalGroupDerivative_of_ne_rat
    (hF : 1 < Module.finrank ℚ F) :
    ¬ ∃ C : PolynomialAlg (𝓞 H) ⥤ DerivedCategory (ModuleCat.{u} (PowerSeries (𝓞 H))),
      (∀ P : PolynomialAlg (𝓞 H),
        Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor H P.dim))) ∧
      Nonempty (C ⋙ derivedModH (𝓞 H) ≅ deRhamDerivedPolynomialFunctor (𝓞 H)) := by
  obtain ⟨v, hv⟩ := exists_ramified_place_of_one_lt_finrank F hF
  exact M.no_functorial_formalGroupDerivative v hv

end ObstructionToFunctoriality

/-! ### Example III.4.1.3.2 ("The smallest two levels") and non-vacuity witnesses -/

section Witnesses

/-- Paper: Complete III.4.1.2, Theorem III.4.1.2.1, and Remark III.4.1.2.2, pp. 305–307.
Joint-hypothesis non-vacuity witness on the rational affine line `R = 𝓞 ℚ[x]` (`F = H = ℚ`):
exhibits two distinct étale frames `f₁ = id` and `f₂ : x ↦ x + 1` of the smooth `𝓞 ℚ`-algebra `R`,
a nonzero non-constant formal-group derivative `D_0(h)(x^2) = (2 - h) x ≠ 0`, and the nontrivial
self-comparison automorphism `lineBlockScale t₁ 2` reducing to the identity modulo `h` yet
distinct from `𝟙` in `D(S)`. -/
theorem formalGroupDerivative_rationalLine_witness :
    let R := MvPolynomial (Fin 1) (𝓞 ℚ)
    let f₁ : R →ₐ[𝓞 ℚ] R := AlgHom.id (𝓞 ℚ) R
    let f₂ : R →ₐ[𝓞 ℚ] R := MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + 1
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (t₁ : FrameTaylor f₁) (t₂ : FrameTaylor f₂),
      Algebra.Smooth (𝓞 ℚ) R ∧
      f₁ ≠ f₂ ∧
      M.intQuotient 2 = 2 - PowerSeries.X ∧
      M.framedDirectionAt t₁ PowerSeries.X 0 (PowerSeries.C (MvPolynomial.X 0 ^ 2)) =
        (2 - PowerSeries.X : PowerSeries (𝓞 ℚ)) • PowerSeries.C (MvPolynomial.X 0) ∧
      M.framedDirectionAt t₁ PowerSeries.X 0 (PowerSeries.C (MvPolynomial.X 0 ^ 2)) ≠ 0 ∧
      DerivedCategory.Q.map
        (HomologicalComplex.extendMap (M.lineBlockScale t₁ 2 (by decide))
          ComplexShape.embeddingUpNat) ≠
        𝟙 (M.framedDerivedComplex t₁) := by
  obtain ⟨g, c, M, t₁, htwo, _, _, _⟩ := rationalFrameWitness
  let B := 𝓞 ℚ
  let R := MvPolynomial (Fin 1) B
  let x := MvPolynomial.X (R := B) (0 : Fin 1)
  let f₂ : R →ₐ[B] R := MvPolynomial.aeval fun _ ↦ x + 1
  let inv : R →ₐ[B] R := MvPolynomial.aeval fun _ ↦ x - 1
  have hplus : f₂ x = x + 1 := MvPolynomial.aeval_X _ _
  have hminus : inv x = x - 1 := MvPolynomial.aeval_X _ _
  have hleft : inv.comp f₂ = AlgHom.id B R := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change inv (f₂ x) = x
    rw [hplus, map_add, hminus, map_one, sub_add_cancel]
  have hright : f₂.comp inv = AlgHom.id B R := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change f₂ (inv x) = x
    rw [hminus, map_sub, hplus, map_one, add_sub_cancel_right]
  have hf₂ : f₂.toRingHom.Etale :=
    RingHom.Etale.of_bijective
      ⟨(show Function.LeftInverse inv.toRingHom f₂.toRingHom from
          fun y ↦ AlgHom.congr_fun hleft y).injective,
        (show Function.RightInverse inv.toRingHom f₂.toRingHom from
          fun y ↦ AlgHom.congr_fun hright y).surjective⟩
  obtain ⟨⟨t₂⟩, _⟩ := frameTaylor_existsUnique f₂ hf₂
  have hq : M.intQuotient (2 : ℕ) = 2 - PowerSeries.X :=
    (M.intQuotient_natCast_eq_scalarQuotient 2).trans htwo
  have hd : M.framedDirectionAt t₁ PowerSeries.X 0 (PowerSeries.C (x ^ 2)) =
      (2 - PowerSeries.X : PowerSeries B) • PowerSeries.C x := by
    rw [M.framedDirectionAt_X]
    change _ = PowerSeries.map (algebraMap B R) (2 - PowerSeries.X) * PowerSeries.C x
    simpa only [AlgHom.id_apply, Nat.reduceAdd, pow_one, hq] using
      M.framedDirection_monomial_intQuotient t₁ 0 1
  refine ⟨g, c, M, t₁, t₂, inferInstance, ?_, hq, hd, ?_, M.lineBlockScale_derived_ne_id t₁ 2
    Nat.prime_two⟩
  · intro he
    have hx := AlgHom.congr_fun he x
    change x = f₂ x at hx
    rw [hplus] at hx
    exact one_ne_zero (add_left_cancel (by simpa only [add_zero] using hx.symm : x + 1 = x + 0))
  · intro hz
    rw [hd] at hz
    change PowerSeries.map (algebraMap B R) (2 - PowerSeries.X) * PowerSeries.C x = 0 at hz
    have hc := congrArg (PowerSeries.constantCoeff (R := R)) hz
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C, map_sub,
      PowerSeries.constantCoeff_X, sub_zero, map_ofNat, map_ofNat, map_zero] at hc
    exact mul_ne_zero (by norm_num) (MvPolynomial.X_ne_zero _) hc

section DyadicExample

variable {K : Type} [Field K] [NumberField K]

-- Discriminant 8 is below the principal ideal bound 16 for a real quadratic field.
private theorem sqrtTwo_pid {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : IsPrincipalIdealRing (𝓞 K) := by
  have := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by decide)
  have hD := discr_eq_four_mul_of_mod_four_ne_one hmin hgen Int.prime_two.squarefree (by decide)
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, hD, finrank_rat_eq_two hmin hgen]
  norm_num [Nat.factorial]

private theorem sqrtTwo_field :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (x : 𝓞 L),
      Module.finrank ℚ L = 2 ∧ x ^ 2 = 2 ∧ IsPrincipalIdealRing (𝓞 L) := by
  have : Fact (¬ IsSquare (((2 : ℤ) : ℚ))) :=
    ⟨not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)⟩
  let L := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0
  have hL : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  have hz : (QuadraticAlgebra.omega : L) ^ 2 = ((2 : ℤ) : L) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero,
      map_intCast]
  have hirr : (QuadraticAlgebra.omega : L) ∉ Set.range (algebraMap ℚ L) := by
    rintro ⟨q, hq⟩
    exact zero_ne_one (congrArg QuadraticAlgebra.im hq : (0 : ℚ) = 1)
  obtain ⟨x, hmin, hgen⟩ := exists_gen_of_sq_eq_intCast hz hirr
  refine ⟨L, inferInstance, inferInstance, x, hL, ?_, sqrtTwo_pid hmin hgen⟩
  rw [gen_sq hmin, map_ofNat]

omit [NumberField K] in
private theorem self_gal_subsingleton : Subsingleton Gal(K/K) :=
  ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    have hσ := σ.commutes x
    have hτ := τ.commutes x
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hσ hτ
    rw [hσ, hτ]⟩

private theorem self_classGroup_subsingleton [IsPrincipalIdealRing (𝓞 K)] :
    Subsingleton (ClassGroup (𝓞 K)) := by
  refine ⟨fun x y ↦ ?_⟩
  have h1 : ∀ z : ClassGroup (𝓞 K), z = 1 := fun z ↦ by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective z
    exact (ClassGroup.mk0_eq_one_iff I.property).mpr (IsPrincipalIdealRing.principal I.val)
  rw [h1 x, h1 y]

private def selfGround [IsPrincipalIdealRing (𝓞 K)] : Ground K K where
  abelian :=
    have : Subsingleton Gal(K/K) := self_gal_subsingleton
    { is_comm.comm := fun _ _ ↦ Subsingleton.elim _ _ }
  unramified w := by
    refine Algebra.FormallyUnramified.iff_comp_injective.mpr fun Q _ _ I _ f₁ f₂ _ ↦ ?_
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext w.asIdeal.primeCompl ?_
    ext x
    have h1 := f₁.commutes x
    have h2 := f₂.commutes x
    exact h1.trans h2.symm
  infinitePlaces := IsUnramifiedAtInfinitePlaces.id K
  artin :=
    have : Subsingleton (ClassGroup (𝓞 K)) := self_classGroup_subsingleton
    have : Subsingleton Gal(K/K) := self_gal_subsingleton
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  arithmetic v w _ := by
    intro x
    have hphi : (RingOfIntegers.mapAlgEquiv (1 : Gal(K/K))).toAlgHom x = x := rfl
    change (RingOfIntegers.mapAlgEquiv (1 : Gal(K/K))).toAlgHom x -
      x ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) ∈ w.asIdeal
    rw [hphi]
    have hunder : w.asIdeal.under (𝓞 K) = w.asIdeal := Ideal.comap_id w.asIdeal
    rw [hunder]
    have : w.asIdeal.IsMaximal := w.isMaximal
    let : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let : Fintype (𝓞 K ⧸ w.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card,
      FiniteField.pow_card, sub_self]

private theorem generators_at_self_prime [IsPrincipalIdealRing (𝓞 K)] (g : Ground K K)
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx : Ideal.span {x} = v.asIdeal) :
    ∃ c : CoherentGenerators g, c.pi v = x := by
  classical
  have hgen (u : HeightOneSpectrum (𝓞 K)) :
      ∃ y : 𝓞 K, Ideal.span {y} = u.asIdeal ∧ (u = v → y = x) := by
    by_cases h : u = v
    · subst u
      exact ⟨x, hx, fun _ ↦ rfl⟩
    obtain ⟨y, hy⟩ := Submodule.IsPrincipal.principal u.asIdeal
    exact ⟨y, hy.symm, fun he ↦ (h he).elim⟩
  choose π hπ hfix using hgen
  refine ⟨{ pi := π, generates := ?_, commute := ?_ }, hfix v rfl⟩
  · intro u
    rw [hπ]
    exact (Ideal.map_id u.asIdeal).symm
  · intro u t
    have : Subsingleton Gal(K/K) := self_gal_subsingleton
    rw [show g.sigma (primeIdeal u) = 1 from Subsingleton.elim _ _,
      show g.sigma (primeIdeal t) = 1 from Subsingleton.elim _ _]
    exact mul_comm (π u) (π t)

private theorem sqrtTwo_prime {x : 𝓞 K} (hK : Module.finrank ℚ K = 2) (hx : x ^ 2 = 2) :
    ∃ v : HeightOneSpectrum (𝓞 K), Ideal.span {x} = v.asIdeal ∧ residueChar v = 2 ∧
      v.asIdeal.absNorm = 2 ∧ v.asIdeal.ramificationIdx ℤ = 2 := by
  let I := Ideal.span ({x} : Set (𝓞 K))
  have hI : I ^ 2 = Ideal.span {((2 : ℕ) : 𝓞 K)} := by
    rw [Ideal.span_singleton_pow, hx, Nat.cast_ofNat]
  have hnorm := congrArg Ideal.absNorm hI
  rw [map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK] at hnorm
  have hn : I.absNorm = 2 := by nlinarith
  have hI_prime : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hn ▸ Nat.prime_two)
  have hI_ne : I ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.absNorm_bot] at hn
    omega
  let v : HeightOneSpectrum (𝓞 K) := ⟨I, hI_prime, hI_ne⟩
  have hres : residueChar v = 2 := by
    have hp_zero : ((2 : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem,
        Nat.cast_ofNat, ← hx]
      exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self x) 2 (by decide)
    have hdvd := (CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) (residueChar v) 2).mp hp_zero
    exact (Nat.prime_dvd_prime_iff_eq (residueChar_prime v) Nat.prime_two).mp hdvd
  refine ⟨v, rfl, hres, hn, ?_⟩
  rw [ramificationIdx_eq_multiplicity_residueChar v, hres, ← hI]
  change multiplicity I (I ^ 2) = 2
  refine multiplicity_eq_of_dvd_of_not_dvd (dvd_refl _) ?_
  rintro ⟨J, hJ⟩
  have hnorm' := congrArg Ideal.absNorm hJ
  rw [map_mul, map_pow, map_pow, hn] at hnorm'
  norm_num at hnorm'
  omega

-- The product is nonzero modulo π, whereas its constant coefficient reduces to zero.
private theorem intQuotient_residueChar_ne_constant {g : Ground K K}
    {c : CoherentGenerators g} (M : IntegralModel c) {v : HeightOneSpectrum (𝓞 K)}
    (s : LocalGround g v v) :
    M.intQuotient (residueChar v : ℤ) ≠
      PowerSeries.C (M.intQuotient (residueChar v : ℤ)).constantCoeff := by
  let V := v.adicCompletionIntegers K
  let π := algebraMap (𝓞 K) V (c.pi v)
  let q := Ideal.Quotient.mk (Ideal.span {π})
  have hπ : Prime π := (primeGenerator_uniformizer c s.liesOver).prime
  have : (Ideal.span ({π} : Set V)).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  obtain ⟨u, hu⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod s.liesOver
  have hne : PowerSeries.map q (localDiscMap v (M.intQuotient (residueChar v : ℤ))) ≠ 0 := by
    rw [hu, map_mul, map_prod]
    refine mul_ne_zero (u.isUnit.map _).ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
    intro j hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    rw [localDivisionFactor_reduce_pi M s n]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  intro hh
  apply hne
  obtain ⟨b, hb, _⟩ := residueChar_pi_factor M s
  have hπ₀ : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [hh, M.intQuotient_constantCoeff, Int.cast_natCast, hb, localDiscMap, PowerSeries.map_C,
    PowerSeries.map_C, map_mul, map_pow, map_mul, map_pow, hπ₀,
    zero_pow (v.asIdeal.ramificationIdx_pos ℤ).ne', zero_mul, map_zero]

end DyadicExample

/-- Paper: Complete Example III.4.1.3.2 ("The smallest two levels"), p. 309.
Concrete witness over `F = H = ℚ(√2)` at the dyadic place `v ∣ 2` with `ϖ = π_v = √2`, serving
both as Example III.4.1.3.2 and as a joint-hypothesis non-vacuity witness for Theorem III.4.1.3.1:
* `[F : ℚ] = 2`, `ϖ^2 = 2`, `(ϖ) = 𝔭_v`, `c.pi v = ϖ`, `p = 2`, `Q = 2`, `e = 2`;
* the first two local division factors `d_{v,1}, d_{v,2}` are units times monic Eisenstein
  polynomials of degrees `m_1 = 1` and `m_2 = 2` (so their roots have `w`-valuations `1` and
  `1/2`, forcing `z` in `λ(ϖ) = ϖ^2 + h z(h)` to have unit constant term and first unit
  coefficient in degree `1`);
* `s_2(h)` is non-constant;
* no unital Frobenius lift `λ : 𝓞 F →+* V_v⟦h⟧ / (s_2)` exists, and no functor
  `C : SmallPolynomialAlg (𝓞 F) ⥤ D(S)` exists already on the point, line, and plane. -/
theorem smallestTwoLevels_example :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F)
      (g : Ground F F) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 F)) (s : LocalGround g v v) (ϖ : 𝓞 F),
      Module.finrank ℚ F = 2 ∧
      ϖ ^ 2 = 2 ∧
      Ideal.span ({ϖ} : Set (𝓞 F)) = v.asIdeal ∧
      c.pi v = ϖ ∧
      residueChar v = 2 ∧
      v.asIdeal.absNorm = 2 ∧
      v.asIdeal.ramificationIdx ℤ = 2 ∧
      M.intQuotient 2 ≠ PowerSeries.C (M.intQuotient 2).constantCoeff ∧
      (∃ (P₁ P₂ : Polynomial (v.adicCompletionIntegers F))
        (u₁ u₂ : (PowerSeries (v.adicCompletionIntegers F))ˣ),
        P₁.Monic ∧ P₁.IsEisensteinAt (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ∧
        P₁.natDegree = 1 ∧ M.localDivisionFactor v v 1 = (u₁ : _) * (P₁ : _) ∧
        P₂.Monic ∧ P₂.IsEisensteinAt (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ∧
        P₂.natDegree = 2 ∧ M.localDivisionFactor v v 2 = (u₂ : _) * (P₂ : _)) ∧
      (let Vv := v.adicCompletionIntegers F
       let Dv := PowerSeries Vv
       let I : Ideal Dv := Ideal.span {localDiscMap v (M.intQuotient 2)}
       let qT : Dv →+* Dv ⧸ I := Ideal.Quotient.mk I
       ¬ ∃ lam : 𝓞 F →+* Dv ⧸ I,
         ∀ a : 𝓞 F,
           lam a - qT (PowerSeries.C (algebraMap (𝓞 F) Vv a)) ^ 2 ∈
             Ideal.span ({qT PowerSeries.X} : Set (Dv ⧸ I))) ∧
      ¬ ∃ C : SmallPolynomialAlg (𝓞 F) ⥤ DerivedCategory (ModuleCat.{0} (PowerSeries (𝓞 F))),
        (∀ P : SmallPolynomialAlg (𝓞 F),
          Nonempty (C.obj P ≅ M.framedDerivedComplex (polyFrameTaylor F P.dim.val))) ∧
        Nonempty (C ⋙ derivedModH (𝓞 F) ≅
          SmallPolynomialAlg.incl (𝓞 F) ⋙ deRhamDerivedPolynomialFunctor (𝓞 F)) := by
  obtain ⟨K, _, _, x, hK, hx, _⟩ := sqrtTwo_field
  obtain ⟨v, hspan, hp, hn, he⟩ := sqrtTwo_prime hK hx
  let g : Ground K K := selfGround
  obtain ⟨c, hc⟩ := generators_at_self_prime g v x hspan
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  let s := (localGround_nonempty g hw).some
  let M := (globalRelativeFormalModule c).some
  refine ⟨K, inferInstance, inferInstance, g, c, M, v, s, x, hK, hx, hspan, hc, hp, hn, he,
    ?_, ?_, ?_, M.no_functorial_formalGroupDerivative_small v he.ge⟩
  · simpa only [hp, Nat.cast_ofNat] using intQuotient_residueChar_ne_constant M s
  · obtain ⟨P, u, hP, hE, hD, hF⟩ := M.localDivisionFactor_exists_eisenstein hw 0
    obtain ⟨P', u', hP', hE', hD', hF'⟩ := M.localDivisionFactor_exists_eisenstein hw 1
    rw [hn] at hD hD'
    exact ⟨P, P', u, u', hP, hE, hD, hF, hP', hE', hD', hF'⟩
  · have h := M.no_frobeniusLift_of_ramified s he.ge
    rw [hp] at h
    exact h

end Witnesses

end Masullo.ADIII
