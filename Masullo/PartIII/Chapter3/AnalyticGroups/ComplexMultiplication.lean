module

public import Masullo.PartIII.Chapter3.AnalyticGroups.ArchimedeanLogarithm
public import Masullo.PartIII.Chapter2.PointField.Stabilizers
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
import Masullo.PartIII.Chapter3.AnalyticGroups.ComplexMultiplication_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §11.1.3, pp. 39–40 (TeX lines 3755–3919). Comparison with elliptic curves with
complex multiplication: the CM period lattice (Definition 11.9), the analytic comparison
(Proposition 11.10), the Weber function on a chart (Definition 11.11, Lemma 11.12), the class
number one remark, Example 11.1.2 and the integral comparison (Lemma 11.13).

Interfaces. Mathlib has no theory of complex multiplication or of the analytic uniformization of
an elliptic curve. Definition 11.9 is therefore a structure `CMUniformization E τ` recording the
load-bearing data: the period lattice (a Mathlib `PeriodPair`), the uniformization
`exp_{E,τ} : ℂ → E_τ(ℂ)` as a surjective additive map with kernel `Λ_τ` given off `Λ_τ` by the
Weierstrass functions attached to the invariant differential `dx/(2y + a₁x + a₃)` of the model,
the action `[a]_{E_τ}` normalized by `exp(σ(a) z) = [a] exp(z)`, and the exact multiplier ring
`σ(A)` of `Λ_τ`. The `H`-rationality of the endomorphisms is not recorded; it enters only through
the cited reciprocity theorem in Lemma 11.12. The Weber function of Definition 11.11 is the
structure `CMWeber`, whose `H`-rationality is recorded (a polynomial in the coordinates, since its
only pole is at the origin).

Standing hypotheses: `F` imaginary quadratic (`[F : ℚ] = 2`, totally complex), `g : Ground F H`,
`c : CoherentGenerators g`, the archimedean bound (11.1.2) and a radius as in Lemma 11.5, passed
explicitly to each statement. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain Filter PeriodPair
open scoped Topology nonZeroDivisors

section Interface

variable (F : Type*) {H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Definition III.3.2.1.10, p. 290, (III.3.2.1.9). Interface for the chosen CM period lattice at an
embedding `τ : H → ℂ` (with `σ = τ|_F`) of an elliptic curve `E/H` with CM by `A = 𝓞 F`. The
uniformization `exp_{E,τ} : ℂ → E_τ(ℂ)` is surjective and additive with kernel `Λ_τ`
(so `ℂ/Λ_τ ≅ E_τ(ℂ)`); off `Λ_τ` it is `z ↦ (℘(z) - b₂/12, (℘'(z) - a₁x - a₃)/2)`, the
uniformization belonging to the invariant differential of the model. The endomorphism `[a]_E` acts
on the tangent line by `a`: `[a] exp(z) = exp(σ(a) z)`; and the multipliers of `Λ_τ` are exactly
`σ(A)` (CM by the full ring `A`). -/
structure CMUniformization (E : WeierstrassCurve H) (τ : H →+* ℂ) where
  /-- A basis of the period lattice `Λ_τ`. -/
  periods : PeriodPair
  /-- The uniformization `exp_{E,τ}`. -/
  exp : ℂ →+ (E.map τ).toAffine.Point
  exp_surjective : Function.Surjective exp
  exp_eq_zero_iff (z : ℂ) : exp z = 0 ↔ z ∈ periods.lattice
  exp_weierstrass (z : ℂ) (hz : z ∉ periods.lattice) :
    ∃ h : (E.map τ).toAffine.Nonsingular (℘[periods] z - (E.map τ).b₂ / 12)
        ((℘'[periods] z - (E.map τ).a₁ * (℘[periods] z - (E.map τ).b₂ / 12) - (E.map τ).a₃) / 2),
      exp z = .some _ _ h
  /-- The endomorphisms `[a]_{E_τ}` on the complex points. -/
  endo : 𝓞 F → AddMonoid.End (E.map τ).toAffine.Point
  endo_exp (a : 𝓞 F) (z : ℂ) : endo a (exp z) = exp (τ (algebraMap F H (a : F)) * z)
  multiplier_iff (α : ℂ) :
    (∀ l ∈ periods.lattice, α * l ∈ periods.lattice) ↔ ∃ a : 𝓞 F, α = τ (algebraMap F H (a : F))

/-- Paper: Complete Definition III.3.2.1.10, p. 290. Existence of the CM data: for `F` imaginary quadratic and its
ordinary Hilbert class field `H`, there is an elliptic curve `E/H` with CM by `A` together with
the uniformization data at every embedding.
Standard result: J. H. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, Ch. II,
§§4–5 (`j(A)` generates `H` over `F`), with the uniformization theorem (Silverman, The Arithmetic
of Elliptic Curves, Ch. VI, Thm. 5.1 and Prop. 3.6) for the period lattice. -/
theorem exists_cmUniformization (g : Ground F H) (hF : Module.finrank ℚ F = 2)
    [IsTotallyComplex F] :
    ∃ E : WeierstrassCurve H, E.IsElliptic ∧ ∀ τ : H →+* ℂ, Nonempty (CMUniformization F E τ) := by
  sorry

variable {F}

/-- Paper: Complete Proposition III.3.2.1.11, p. 290. The local parameter `t = -x/y` of `E_τ` at the origin,
with value `0` at the origin. -/
@[expose] def ellParam {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | .zero => 0
  | .some x y _ => -x / y

/-- Paper: Complete Definition III.3.2.1.12, p. 291. A Weber function `w_E : E → E/A^× ≅ ℙ¹` over `H` with its pole
at the origin, viewed through `τ`: its value is `none` exactly at the origin; on affine points
it is a polynomial over `H` in the coordinates (pushed through `τ`); its fibres are exactly the
orbits of the units acting through `[u]_E`. -/
structure CMWeber {E : WeierstrassCurve H} {τ : H →+* ℂ} (U : CMUniformization F E τ) where
  /-- The function `w_E^τ` on `E_τ(ℂ)`; `none` is the pole. -/
  weber : (E.map τ).toAffine.Point → Option ℂ
  weber_eq_none_iff (P : (E.map τ).toAffine.Point) : weber P = none ↔ P = 0
  rational : ∃ p : MvPolynomial (Fin 2) H, ∀ (x y : ℂ) (h : (E.map τ).toAffine.Nonsingular x y),
    weber (.some x y h) = some (MvPolynomial.eval₂ τ ![x, y] p)
  fibers (P Q : (E.map τ).toAffine.Point) :
    weber P = weber Q ↔ ∃ u : (𝓞 F)ˣ, Q = U.endo (u : 𝓞 F) P

/-- Paper: Complete Definition III.3.2.1.12, p. 291; non-vacuity of `CMWeber`. Every CM uniformization of an
elliptic curve over `H` admits an `H`-rational Weber function, e.g. `(x + b₂/12)^k = ℘^k` with
`k = |μ(F)| / 2 ∈ {1, 2, 3}` (since `℘(uz) = u⁻²℘(z)`). -/
theorem exists_cmWeber (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ) :
    Nonempty (CMWeber U) := by
  sorry

/-- Paper: Complete Definition III.3.2.1.12, p. 291. The scale `c`: a positive integer such that the fundamental
parallelogram `{sω₁ + tω₂ : 0 ≤ s, t < 1}` of `Λ_τ`, divided by `c`, lies in the open disk of
radius `r`. -/
def IsWeberScale (L : PeriodPair) (r : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 →
    ‖(s * L.ω₁ + t * L.ω₂) / k‖ < r

/-- Paper: Complete Definition III.3.2.1.12, p. 291. Characterizing lemma for `IsWeberScale`. -/
theorem isWeberScale_iff (L : PeriodPair) (r : ℝ) (k : ℕ) :
    IsWeberScale L r k ↔ 0 < k ∧ ∀ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 →
      ‖(s * L.ω₁ + t * L.ω₂) / k‖ < r :=
  Iff.rfl

/-- Paper: Complete Definition III.3.2.1.12, p. 291; non-vacuity. The parallelogram is bounded, so a scale exists
for every radius `r > 0`. -/
theorem exists_isWeberScale (L : PeriodPair) {r : ℝ} (hr : 0 < r) : ∃ k, IsWeberScale L r k := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((‖L.ω₁‖ + ‖L.ω₂‖) / r)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (by positivity) hr.le) hk
  refine ⟨k, Nat.cast_pos.1 hk0, fun s t hs ht ↦ ?_⟩
  have hle : ∀ (a : ℝ) (ω : ℂ), a ∈ Set.Ico (0 : ℝ) 1 → ‖(a : ℂ) * ω‖ ≤ ‖ω‖ := by
    intro a ω ha
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ha.2.le
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hk0]
  calc ‖(s : ℂ) * L.ω₁ + t * L.ω₂‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖ :=
        (norm_add_le _ _).trans (add_le_add (hle s _ hs) (hle t _ ht))
    _ < r * k := by rwa [div_lt_iff₀ hr, mul_comm] at hk

end Interface

section Sweep292Helpers
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

private theorem archLog_zero' (τ : H →+* ℂ) : archLog c τ 0 = 0 := by
  have h : ∀ 𝔞 : (Ideal (𝓞 F))⁰,
      (0 : ℂ) ^ Ideal.absNorm 𝔞.val / τ ((idealPrincipalizer c 𝔞 : 𝓞 H) : H) = 0 := by
    intro 𝔞
    have h0 : Ideal.absNorm 𝔞.val ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact nonZeroDivisors.coe_ne_zero 𝔞
    rw [zero_pow h0, zero_div]
  simp only [archLog, h, tsum_zero]

private theorem archLog_tendsto {C : ℝ} (hC : PrincipalizerBound c C) (τ : H →+* ℂ) :
    Tendsto (archLog c τ) (𝓝 0) (𝓝 0) := by
  have h := ((archLog_differentiableOn c hC τ).continuousOn.continuousAt
    (Metric.ball_mem_nhds 0 one_pos)).tendsto
  rwa [archLog_zero'] at h

private theorem archExp_spec' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {w : ℂ}
    (hw : ‖w‖ < ρ / 2) : ‖archExp c ρ τ w‖ ≤ ρ ∧ archLog c τ (archExp c ρ τ w) = w := by
  obtain ⟨T, ⟨hT, hTL⟩, -⟩ := ((isInverseRadius_iff c).1 hρ).2.2.1 (fun _ ↦ w) (lt_of_le_of_lt (pi_norm_const_le w) hw)
  have h : ‖T τ‖ ≤ ρ ∧ archLog c τ (T τ) = w := ⟨(norm_le_pi_norm T τ).trans hT, congrFun hTL τ⟩
  exact Classical.epsilon_spec (p := fun t ↦ ‖t‖ ≤ ρ ∧ archLog c τ t = w) ⟨T τ, h⟩

private theorem archLog_injective' {ρ : ℝ} (hρ : IsInverseRadius c ρ) (τ : H →+* ℂ) {t t' : ℂ}
    (ht : ‖t‖ ≤ ρ) (ht' : ‖t'‖ ≤ ρ) (h : archLog c τ t = archLog c τ t')
    (hs : ‖archLog c τ t‖ < ρ / 2) : t = t' := by
  classical
  obtain ⟨T, ⟨hT, hTL⟩, huniq⟩ :=
    ((isInverseRadius_iff c).1 hρ).2.2.1 (fun _ ↦ archLog c τ t) (lt_of_le_of_lt (pi_norm_const_le _) hs)
  have key : ∀ s : ℂ, ‖s‖ ≤ ρ → archLog c τ s = archLog c τ t →
      Function.update T τ s = T := by
    intro s hs1 hsw
    refine huniq _ ⟨?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg ((isInverseRadius_iff c).1 hρ).1.le).2 fun i ↦ ?_
      by_cases hi : i = τ
      · rw [hi, Function.update_self]; exact hs1
      · rw [Function.update_of_ne hi]; exact (norm_le_pi_norm T i).trans hT
    · funext i
      by_cases hi : i = τ
      · rw [hi]; simp only [archLogVec, Function.update_self, hsw]
      · simp only [archLogVec, Function.update_of_ne hi]
        exact congrFun hTL i
  have := congrFun ((key t ht rfl).trans (key t' ht' h.symm).symm) τ
  rwa [Function.update_self, Function.update_self] at this
private theorem lattice_eq_zero_of_small (L : PeriodPair) :
    ∃ δ > 0, ∀ z ∈ L.lattice, ‖z‖ < δ → z = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  refine ⟨δ, hδ, fun z hz hzδ ↦ ?_⟩
  by_contra hne
  exact hball (mem_ball_zero_iff.2 hzδ) ⟨hz, hne⟩

private theorem norm_sq_eq_abs_norm {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ^ 2 = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    have h := IsTotallyComplex.finrank (K := K)
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
    omega
  have : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  have h := InfinitePlace.prod_eq_abs_norm x
  rw [Fintype.prod_subsingleton _ (InfinitePlace.mk σ), IsTotallyComplex.mult_eq,
    InfinitePlace.apply] at h
  rw [h, Rat.cast_abs]

private theorem norm_unit_eq_one {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (u : (𝓞 K)ˣ) :
    ‖σ ((u : 𝓞 K) : K)‖ = 1 := by
  have h := norm_sq_eq_abs_norm hK σ ((u : 𝓞 K) : K)
  rw [← Rat.cast_abs, NumberField.Units.norm, Rat.cast_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

end Sweep292Helpers

section Comparison

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, (III.3.2.1.10), group law. Near the origin, `T ↦ exp_{E,τ}(ℓ_τ(T))`
carries the transported law `e_τ(ℓ_τ(X) + ℓ_τ(Y))` to the group law of `E_τ(ℂ)`. -/
theorem cm_germ_add (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) {E : WeierstrassCurve H}
    [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ) :
    ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      U.exp (archLog c τ (archExp c ρ τ (archLog c τ p.1 + archLog c τ p.2))) =
        U.exp (archLog c τ p.1) + U.exp (archLog c τ p.2) := by
  have ht : Tendsto (fun p : ℂ × ℂ ↦ archLog c τ p.1 + archLog c τ p.2) (𝓝 ((0 : ℂ), (0 : ℂ)))
      (𝓝 0) := by
    have h1 := (archLog_tendsto c hC τ).comp (continuous_fst.tendsto ((0 : ℂ), (0 : ℂ)))
    have h2 := (archLog_tendsto c hC τ).comp (continuous_snd.tendsto ((0 : ℂ), (0 : ℂ)))
    simpa only [add_zero, Function.comp_def] using h1.add h2
  filter_upwards [ht (Metric.ball_mem_nhds 0 (half_pos ((isInverseRadius_iff c).1 hρ).1))] with p hp
  rw [(archExp_spec' c hρ τ (mem_ball_zero_iff.1 hp)).2, map_add]

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, module structure. Near the origin, `T ↦ exp_{E,τ}(ℓ_τ(T))`
carries `[a]_G = e_τ(σ(a) ℓ_τ(·))` to `[a]_{E_τ}`. -/
theorem cm_germ_smul (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) {E : WeierstrassCurve H}
    [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ) (a : 𝓞 F) :
    ∀ᶠ T in 𝓝 (0 : ℂ),
      U.exp (archLog c τ (archExp c ρ τ (τ (algebraMap F H (a : F)) * archLog c τ T))) =
        U.endo a (U.exp (archLog c τ T)) := by
  have ht : Tendsto (fun T ↦ τ (algebraMap F H (a : F)) * archLog c τ T) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (archLog_tendsto c hC τ).const_mul (τ (algebraMap F H (a : F)))
  filter_upwards [ht (Metric.ball_mem_nhds 0 (half_pos ((isInverseRadius_iff c).1 hρ).1))] with T hT
  rw [(archExp_spec' c hρ τ (mem_ball_zero_iff.1 hT)).2, U.endo_exp]

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, isomorphism of germs. In the local parameter `t = -x/y` of
`E_τ` at the origin, `T ↦ t(exp_{E,τ}(ℓ_τ(T)))` is analytic at `0` with derivative `1` there, so
by the holomorphic inverse function theorem the map is a local analytic isomorphism onto the germ
of `E_τ(ℂ)` at the origin. -/
theorem cm_germ_hasDerivAt (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C : ℝ}
    (hC : PrincipalizerBound c C) {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ}
    (U : CMUniformization F E τ) :
    AnalyticAt ℂ (fun T ↦ ellParam (U.exp (archLog c τ T))) 0 ∧
      HasDerivAt (fun T ↦ ellParam (U.exp (archLog c τ T))) 1 0 := by
  sorry

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, isomorphism of germs. `T ↦ exp_{E,τ}(ℓ_τ(T))` is injective
near the origin. -/
theorem cm_germ_injOn (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C : ℝ}
    (hC : PrincipalizerBound c C) {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ}
    (U : CMUniformization F E τ) :
    ∃ N ∈ 𝓝 (0 : ℂ), Set.InjOn (fun T ↦ U.exp (archLog c τ T)) N := by
  obtain ⟨ρ, hρ⟩ := exists_isInverseRadius c hC
  obtain ⟨δ, hδ, hL⟩ := lattice_eq_zero_of_small U.periods
  set ε := min (ρ / 2) (δ / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos ((isInverseRadius_iff c).1 hρ).1) (half_pos hδ)
  refine ⟨Metric.ball 0 ρ ∩ archLog c τ ⁻¹' Metric.ball 0 ε,
    Filter.inter_mem (Metric.ball_mem_nhds 0 ((isInverseRadius_iff c).1 hρ).1) (archLog_tendsto c hC τ
      (Metric.ball_mem_nhds 0 hε0)), ?_⟩
  rintro T ⟨hT, hTL⟩ T' ⟨hT', hTL'⟩ heq
  rw [Set.mem_preimage, mem_ball_zero_iff] at hTL hTL'
  rw [mem_ball_zero_iff] at hT hT'
  have hsub : archLog c τ T - archLog c τ T' ∈ U.periods.lattice := by
    rw [← U.exp_eq_zero_iff, map_sub, sub_eq_zero]
    exact heq
  have hsmall : ‖archLog c τ T - archLog c τ T'‖ < δ := by
    calc ‖archLog c τ T - archLog c τ T'‖ ≤ ‖archLog c τ T‖ + ‖archLog c τ T'‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hTL.trans_le (min_le_right _ _))
          (hTL'.trans_le (min_le_right _ _))
      _ = δ := add_halves δ
  have hLeq : archLog c τ T = archLog c τ T' := sub_eq_zero.1 (hL _ hsub hsmall)
  exact archLog_injective' c hρ τ hT.le hT'.le hLeq (hTL.trans_le (min_le_left _ _))

/-- Paper: Complete Proposition III.3.2.1.11, p. 290, last assertion. For fixed `σ`, the product over `τ|_F = σ`
identifies the germ of dimension `[H : F]` with the germ of `∏_{τ|_F = σ} E_τ(ℂ)` at the origin:
in the local parameters the product map is analytic at `0` with derivative the identity there. -/
theorem cm_block_hasFDerivAt (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C : ℝ}
    (hC : PrincipalizerBound c C) {E : WeierstrassCurve H} [E.IsElliptic] (σ : F →+* ℂ)
    (U : ∀ τ : ComplexEmbedding.Extension H σ, CMUniformization F E τ.1) :
    AnalyticAt ℂ (fun (T : ComplexEmbedding.Extension H σ → ℂ) τ ↦
        ellParam ((U τ).exp (archLog c τ.1 (T τ)))) 0 ∧
      HasFDerivAt (fun (T : ComplexEmbedding.Extension H σ → ℂ) τ ↦
          ellParam ((U τ).exp (archLog c τ.1 (T τ))))
        (ContinuousLinearMap.id ℂ (ComplexEmbedding.Extension H σ → ℂ)) 0 := by
  sorry

/-- Paper: Complete Definition III.3.2.1.12, p. 291, (III.3.2.1.11). The Weber function on the chart,
`𝒲_{τ,c}(T) = w_E^τ(exp_{E,τ}(c ℓ_τ(T)))` (the scale is written `k`). -/
@[expose] def cmWeberChart {E : WeierstrassCurve H} {τ : H →+* ℂ}
    {U : CMUniformization F E τ} (w : CMWeber U) (k : ℕ) (T : ℂ) : Option ℂ :=
  w.weber (U.exp (k * archLog c τ T))

/-- Paper: Complete Lemma III.3.2.1.13, p. 291, first assertion. The meromorphic germ `𝒲_{τ,c}` separates the unit
orbits sufficiently near zero, the unit `u` acting on the germ by `[u]_G = e_τ(σ(u) ℓ_τ(·))`. -/
theorem cmWeberChart_separates (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ r : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) (hr : 0 < r) (hrρ : r ≤ ρ / 2)
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} {U : CMUniformization F E τ}
    (w : CMWeber U) {k : ℕ} (hk : IsWeberScale U.periods r k) :
    ∃ N ∈ 𝓝 (0 : ℂ), ∀ T ∈ N, ∀ T' ∈ N,
      (cmWeberChart c w k T = cmWeberChart c w k T' ↔
        ∃ u : (𝓞 F)ˣ, T' = archExp c ρ τ (τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T)) := by
  have hρ' := (isInverseRadius_iff c).1 hρ
  obtain ⟨δ, hδ, hL⟩ := lattice_eq_zero_of_small U.periods
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk.1
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.1.ne'
  have hunit : ∀ u : (𝓞 F)ˣ, ‖τ (algebraMap F H ((u : 𝓞 F) : F))‖ = 1 := fun u ↦
    norm_unit_eq_one hF (τ.comp (algebraMap F H)) u
  set ε := min (ρ / 2) (δ / (2 * k)) with hε
  have hε0 : 0 < ε := lt_min (half_pos hρ'.1) (div_pos hδ (by positivity))
  refine ⟨Metric.ball 0 ρ ∩ archLog c τ ⁻¹' Metric.ball 0 ε,
    Filter.inter_mem (Metric.ball_mem_nhds 0 hρ'.1) (archLog_tendsto c hC τ
      (Metric.ball_mem_nhds 0 hε0)), ?_⟩
  rintro T ⟨hT, hTL⟩ T' ⟨hT', hTL'⟩
  rw [Set.mem_preimage, mem_ball_zero_iff] at hTL hTL'
  rw [mem_ball_zero_iff] at hT hT'
  have hTLρ : ‖archLog c τ T‖ < ρ / 2 := hTL.trans_le (min_le_left _ _)
  have hTLρ' : ‖archLog c τ T'‖ < ρ / 2 := hTL'.trans_le (min_le_left _ _)
  simp only [cmWeberChart]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (w.fibers _ _).1 h
    rw [U.endo_exp] at hu
    have hsub : (k : ℂ) * archLog c τ T' -
        τ (algebraMap F H ((u : 𝓞 F) : F)) * (k * archLog c τ T) ∈ U.periods.lattice := by
      rw [← U.exp_eq_zero_iff, map_sub, sub_eq_zero]
      exact hu
    have hsmall : ‖(k : ℂ) * archLog c τ T' -
        τ (algebraMap F H ((u : 𝓞 F) : F)) * (k * archLog c τ T)‖ < δ := by
      have hb : ∀ x : ℂ, ‖x‖ < ε → k * ‖x‖ < δ / 2 := by
        intro x hx
        have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * k)).1 (hx.trans_le (min_le_right _ _))
        linarith
      calc _ ≤ ‖(k : ℂ) * archLog c τ T'‖ +
              ‖τ (algebraMap F H ((u : 𝓞 F) : F)) * (k * archLog c τ T)‖ := norm_sub_le _ _
        _ = k * ‖archLog c τ T'‖ + k * ‖archLog c τ T‖ := by
            rw [norm_mul, norm_mul, norm_mul, hunit, one_mul, Complex.norm_natCast]
        _ < δ / 2 + δ / 2 := add_lt_add (hb _ hTL') (hb _ hTL)
        _ = δ := add_halves δ
    have heq : archLog c τ T' = τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T := by
      have h0 := sub_eq_zero.1 (hL _ hsub hsmall)
      apply mul_left_cancel₀ hkC
      rw [h0]; ring
    have hsm : ‖τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T‖ < ρ / 2 := by
      rwa [norm_mul, hunit, one_mul]
    obtain ⟨hsp1, hsp2⟩ := archExp_spec' c hρ τ hsm
    exact ⟨u, archLog_injective' c hρ τ hT'.le hsp1 (heq.trans hsp2.symm) hTLρ'⟩
  · rintro ⟨u, hu⟩
    have hsm : ‖τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T‖ < ρ / 2 := by
      rwa [norm_mul, hunit, one_mul]
    have heq : archLog c τ T' = τ (algebraMap F H ((u : 𝓞 F) : F)) * archLog c τ T := by
      rw [hu]; exact (archExp_spec' c hρ τ hsm).2
    refine (w.fibers _ _).2 ⟨u, ?_⟩
    rw [U.endo_exp, heq]
    ring_nf

/-- Paper: Complete Lemma III.3.2.1.13, p. 291. `z` represents a generator of the `A`-module
`σ(I)⁻¹Λ_τ / Λ_τ` of `I`-division classes: `σ(a) z ∈ Λ_τ` for all `a ∈ I`, and every such class
is an `A`-multiple of `z` modulo `Λ_τ`. -/
def IsDivisionGenerator (τ : H →+* ℂ) (L : PeriodPair) (I : (Ideal (𝓞 F))⁰) (z : ℂ) : Prop :=
  (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z ∈ L.lattice) ∧
    ∀ z' : ℂ, (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z' ∈ L.lattice) →
      ∃ a : 𝓞 F, z' - τ (algebraMap F H (a : F)) * z ∈ L.lattice

/-- Paper: Complete Lemma III.3.2.1.13, p. 291. Characterizing lemma for `IsDivisionGenerator`. -/
theorem isDivisionGenerator_iff (τ : H →+* ℂ) (L : PeriodPair) (I : (Ideal (𝓞 F))⁰) (z : ℂ) :
    IsDivisionGenerator τ L I z ↔
      (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z ∈ L.lattice) ∧
        ∀ z' : ℂ, (∀ a ∈ I.val, τ (algebraMap F H (a : F)) * z' ∈ L.lattice) →
          ∃ a : 𝓞 F, z' - τ (algebraMap F H (a : F)) * z ∈ L.lattice :=
  Iff.rfl

/-- Paper: Complete Proof of Lemma III.3.2.1.13, p. 291; existence and joint non-vacuity of `IsDivisionGenerator`
with the parallelogram condition. Since `Λ_τ` has multiplier ring `σ(A)`, `σ(I)⁻¹Λ_τ / Λ_τ` is
a free rank-one `A/I`-module, so a generator exists in `{sω₁ + tω₂ : 0 ≤ s, t < 1}`. -/
theorem exists_isDivisionGenerator (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} (U : CMUniformization F E τ)
    (I : (Ideal (𝓞 F))⁰) :
    ∃ z : ℂ, IsDivisionGenerator τ U.periods I z ∧
      ∃ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 ∧ t ∈ Set.Ico (0 : ℝ) 1 ∧
        z = s * U.periods.ω₁ + t * U.periods.ω₂ := by
  sorry

/-- Paper: Complete Lemma III.3.2.1.13, p. 291, (III.3.2.1.12). For a nonzero proper ideal `I` and a generator `z_I` of
`σ(I)⁻¹Λ_τ/Λ_τ` in the chosen parallelogram, the inverse logarithm is defined at `z_I/c` and
`𝒲_{τ,c}(e_τ(z_I/c)) = w_E^τ(exp_{E,τ}(z_I))`. -/
theorem cmWeberChart_value (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F] {C ρ r : ℝ}
    (hC : PrincipalizerBound c C) (hρ : IsInverseRadius c ρ) (hr : 0 < r) (hrρ : r ≤ ρ / 2)
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} {U : CMUniformization F E τ}
    (w : CMWeber U) {k : ℕ} (hk : IsWeberScale U.periods r k) {I : (Ideal (𝓞 F))⁰}
    (hI : I.val ≠ ⊤) {z : ℂ} (hz : IsDivisionGenerator τ U.periods I z)
    (hpar : ∃ s t : ℝ, s ∈ Set.Ico (0 : ℝ) 1 ∧ t ∈ Set.Ico (0 : ℝ) 1 ∧
      z = s * U.periods.ω₁ + t * U.periods.ω₂) :
    cmWeberChart c w k (archExp c ρ τ (z / k)) = w.weber (U.exp z) := by
  obtain ⟨s, t, hs, ht, hzst⟩ := hpar
  have hsmall : ‖z / k‖ < ρ / 2 := by
    rw [hzst]; exact (hk.2 s t hs ht).trans_le hrρ
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.1.ne'
  simp only [cmWeberChart]
  rw [(archExp_spec' c hρ τ hsmall).2, mul_div_cancel₀ _ hk0]

/-- Paper: Complete Lemma III.3.2.1.13, p. 291, last assertion. The Weber value `w_E^τ(exp_{E,τ}(z_I))` is finite
and generates `F_{I,∅}` over `H`, viewed in `ℂ` through an extension of `τ`: with `ℂ` an
`F`-algebra through `σ = τ|_F`, the field generated over `F` by `τ(H)` and the value is the image
in `ℂ` of a ray class field of modulus `(I, ∅)` in the algebraic closure of `F` in `ℂ`.
Standard result: J. H. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, Ch. II,
Thm. 5.6 (main theorem of complex multiplication for ray class fields). -/
theorem cmWeberValue_generates (g : Ground F H) (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    {E : WeierstrassCurve H} [E.IsElliptic] {τ : H →+* ℂ} {U : CMUniformization F E τ}
    (w : CMWeber U) {I : (Ideal (𝓞 F))⁰} (hI : I.val ≠ ⊤) {z : ℂ}
    (hz : IsDivisionGenerator τ U.periods I z) :
    letI : Algebra F ℂ := (τ.comp (algebraMap F H)).toAlgebra
    ∃ v : ℂ, w.weber (U.exp z) = some v ∧
      ∃ K : IntermediateField F (algebraicClosure F ℂ), IsSignedRayField I ∅ K ∧
        IntermediateField.adjoin F (Set.range τ ∪ {v}) =
          K.map (algebraicClosure F ℂ).val := by
  sorry

/-- Paper: Complete Remark after Lemma III.3.2.1.13, p. 291. If `F` is imaginary quadratic of class number one,
then `|σ(π_𝔞)|² = N𝔞`, so every choice of principalizers satisfies the archimedean bound
(11.1.2) with `C = 1`. -/
theorem classNumberOne_principalizerBound (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    (hh : NumberField.classNumber F = 1) : PrincipalizerBound c 1 := by
  have hgal : IsGalois F H := g.abelian.toIsGalois
  have hFH : Module.finrank F H = 1 := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr g.artin.toEquiv, Nat.card_eq_fintype_card]
    exact hh
  have hH2 : Module.finrank ℚ H = 2 := by rw [← Module.finrank_mul_finrank ℚ F H, hF, hFH]
  have : IsTotallyComplex H := isTotallyComplex_of_algebra F H
  have hO : Module.finrank (𝓞 F) (𝓞 H) = 1 :=
    (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 H) H).symm.trans hFH
  have key : ∀ (v : HeightOneSpectrum (𝓞 F)) (τ : H →+* ℂ),
      ‖τ ((c.pi v : 𝓞 H) : H)‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v τ
    have hN := Ideal.absNorm_span_singleton (c.pi v)
    rw [c.generates v, Ideal.absNorm_algebraMap, hO, pow_one] at hN
    rw [norm_sq_eq_abs_norm hH2 τ, ← Algebra.coe_norm_int, hN, Nat.cast_natAbs, Int.cast_abs,
      Rat.cast_intCast]
  refine (principalizerBound_iff c).2 ⟨le_rfl, fun v τ ↦ ?_⟩
  have hv : ‖τ ((c.pi v : 𝓞 H) : H)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ F) := by
    rw [hF, ← key v τ, Nat.cast_ofNat, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [inv_one, one_mul, ← hv]
  exact ⟨le_rfl, le_rfl⟩

end Comparison

section Gaussian

open Complex

/-- Paper: Complete Example III.3.2.1.14, p. 291. The curve `E : y² = x³ - x` over `ℂ`. -/
@[expose] def gaussianCurve : WeierstrassCurve ℂ := ⟨0, 0, 0, -1, 0⟩

/-- Paper: Complete Example III.3.2.1.14, p. 291. `w_E = x²` separates the orbits of `μ₄ = {±1, ±i}` acting by
`[-1](x, y) = (x, -y)` and `[i](x, y) = (-x, iy)`: two affine points have the same `x²` exactly
when they lie in one orbit. -/
theorem gaussian_weber_fibers {x y x' y' : ℂ} (h : gaussianCurve.toAffine.Equation x y)
    (h' : gaussianCurve.toAffine.Equation x' y') :
    x ^ 2 = x' ^ 2 ↔ (x' = x ∧ (y' = y ∨ y' = -y)) ∨ (x' = -x ∧ (y' = I * y ∨ y' = -(I * y))) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h h'
  simp only [gaussianCurve] at h h'
  constructor
  · intro hx
    have hx' : (x' - x) * (x' + x) = 0 := by linear_combination -hx
    rcases mul_eq_zero.1 hx' with h1 | h1
    · have hxe : x' = x := sub_eq_zero.1 h1
      subst hxe
      have hy : (y' - y) * (y' + y) = 0 := by linear_combination h' - h
      refine Or.inl ⟨rfl, ?_⟩
      rcases mul_eq_zero.1 hy with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · have hxe : x' = -x := eq_neg_of_add_eq_zero_left h1
      subst hxe
      have hy : (y' - I * y) * (y' + I * y) = 0 := by
        linear_combination h' + h - y ^ 2 * I_sq
      refine Or.inr ⟨rfl, ?_⟩
      rcases mul_eq_zero.1 hy with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · rfl
    · ring

section Sweep292Gaussian

open WeierstrassCurve.Affine

private theorem gaussian_negY (x y : ℂ) : gaussianCurve.toAffine.negY x y = -y := by
  simp only [negY, gaussianCurve]
  ring

/-- `3 P = 0` for an affine point `P = (x, y)` of `y² = x³ - x` iff `y ≠ 0` and `x` is a root of
the `3`-division polynomial `3x⁴ - 6x² - 1`. -/
private theorem gaussian_three_nsmul_iff {x y : ℂ} (h : gaussianCurve.toAffine.Nonsingular x y) :
    3 • (Point.some x y h) = 0 ↔ y ≠ 0 ∧ 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 := by
  have heq := (equation_iff _ _).1 h.1
  simp only [gaussianCurve] at heq
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, add_eq_zero_iff_eq_neg,
    Point.neg_some]
  by_cases hy : y = gaussianCurve.toAffine.negY x y
  · rw [Point.add_self_of_Y_eq hy]
    have hy0 : y = 0 := by
      rw [gaussian_negY] at hy
      linear_combination hy / 2
    refine iff_of_false (fun h' ↦ Point.some_ne_zero _ h'.symm) fun h' ↦ h'.1 hy0
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact hy (by rw [gaussian_negY, neg_zero])
    have hℓ : gaussianCurve.toAffine.slope x x y y * (2 * y) = 3 * x ^ 2 - 1 := by
      rw [slope_of_Y_ne rfl hy, gaussian_negY]
      simp only [gaussianCurve]
      field_simp
      ring
    have haddX : gaussianCurve.toAffine.addX x x (gaussianCurve.toAffine.slope x x y y) =
        gaussianCurve.toAffine.slope x x y y ^ 2 - 2 * x := by
      simp only [addX, gaussianCurve]
      ring
    set ℓ := gaussianCurve.toAffine.slope x x y y with hℓdef
    rw [Point.add_self_of_Y_ne hy, Point.some.injEq]
    constructor
    · rintro ⟨hx, -⟩
      rw [haddX] at hx
      refine ⟨hy0, ?_⟩
      linear_combination (-4 * y ^ 2) * hx + (2 * ℓ * y + 3 * x ^ 2 - 1) * hℓ - 12 * x * heq
    · rintro ⟨-, hq⟩
      have h4 : 4 * y ^ 2 * (ℓ ^ 2 - 3 * x) = 0 := by
        linear_combination (2 * y * ℓ + 3 * x ^ 2 - 1) * hℓ - hq - 12 * x * heq
      have hl : ℓ ^ 2 - 3 * x = 0 :=
        (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
      have hx : gaussianCurve.toAffine.addX x x ℓ = x := by
        rw [haddX]
        linear_combination hl
      refine ⟨hx, ?_⟩
      rcases Y_eq_of_X_eq (nonsingular_add h h fun hxy ↦ hy hxy.2).1 h.1 hx with h1 | h1
      · exfalso
        have hPP : Point.some x y h + Point.some x y h = Point.some x y h := by
          rw [Point.add_self_of_Y_ne hy, Point.some.injEq]
          exact ⟨hx, h1⟩
        exact Point.some_ne_zero _ (add_left_cancel (hPP.trans (add_zero _).symm))
      · exact h1

/-- The roots of `3x⁴ - 6x² - 1` are exactly the `x` with `x² = 1 ± 2/√3`. -/
private theorem gaussian_quartic_iff (x : ℂ) :
    3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 ↔
      x ^ 2 = 1 + 2 / (Real.sqrt 3 : ℂ) ∨ x ^ 2 = 1 - 2 / (Real.sqrt 3 : ℂ) := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    rintro h0
    rw [h0] at hs
    norm_num at hs
  have hfac : 3 * x ^ 4 - 6 * x ^ 2 - 1 =
      3 * ((x ^ 2 - (1 + 2 / (Real.sqrt 3 : ℂ))) * (x ^ 2 - (1 - 2 / (Real.sqrt 3 : ℂ)))) := by
    field_simp
    linear_combination (-(4 : ℂ)) * hs
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left three_ne_zero, Or.inr⟩

end Sweep292Gaussian

/-- Paper: Complete Example III.3.2.1.14, p. 291 (computation of §A.9). The Weber values `x²` of the primitive
`3`-division points of `y² = x³ - x` are `1 ± 2/√3`, and both occur. -/
theorem gaussian_level_three_values :
    (∀ (x y : ℂ) (h : gaussianCurve.toAffine.Nonsingular x y),
        3 • (WeierstrassCurve.Affine.Point.some x y h) = 0 →
          x ^ 2 = 1 + 2 / Real.sqrt 3 ∨ x ^ 2 = 1 - 2 / Real.sqrt 3) ∧
      (∀ v ∈ ({1 + 2 / (Real.sqrt 3 : ℂ), 1 - 2 / (Real.sqrt 3 : ℂ)} : Set ℂ),
        ∃ (x y : ℂ) (h : gaussianCurve.toAffine.Nonsingular x y),
          3 • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ x ^ 2 = v) := by
  refine ⟨fun x y h h3 ↦ (gaussian_quartic_iff x).1 ((gaussian_three_nsmul_iff h).1 h3).2,
    fun v hv ↦ ?_⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq v two_pos
  have hq : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 := (gaussian_quartic_iff x).2 (by rw [hx]; exact hv)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) two_pos
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h0 : x * (x ^ 2 - 1) = 0 := by linear_combination -hy
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rw [h1] at hq; norm_num at hq
    · have h1' : x ^ 2 = 1 := sub_eq_zero.1 h1
      have : 3 * x ^ 4 - 6 * x ^ 2 - 1 = -4 := by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h1']; norm_num
      rw [this] at hq; norm_num at hq
  have hns : gaussianCurve.toAffine.Nonsingular x y := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    simp only [gaussianCurve]
    refine ⟨by linear_combination hy, Or.inr ?_⟩
    simp [hy0]
  exact ⟨x, y, hns, (gaussian_three_nsmul_iff hns).2 ⟨hy0, hq⟩, hx⟩

/-- Paper: Complete Example III.3.2.1.14, p. 291. The two primitive Weber values at level `(3)` generate
`ℚ(i, √3)`. -/
theorem gaussian_level_three_field :
    IntermediateField.adjoin ℚ {I, 1 + 2 / (Real.sqrt 3 : ℂ), 1 - 2 / (Real.sqrt 3 : ℂ)} =
      IntermediateField.adjoin ℚ {I, (Real.sqrt 3 : ℂ)} := by
  have h2 : ∀ K : IntermediateField ℚ ℂ, (2 : ℂ) ∈ K := fun K ↦ by
    simp only [ofNat_mem]
  apply le_antisymm
  · set K := IntermediateField.adjoin ℚ {I, (Real.sqrt 3 : ℂ)}
    have hI : I ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have hs : (Real.sqrt 3 : ℂ) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have hq : 2 / (Real.sqrt 3 : ℂ) ∈ K := K.div_mem (h2 K) hs
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl | rfl)
    · exact hI
    · exact K.add_mem K.one_mem hq
    · exact K.sub_mem K.one_mem hq
  · set K := IntermediateField.adjoin ℚ {I, 1 + 2 / (Real.sqrt 3 : ℂ), 1 - 2 / (Real.sqrt 3 : ℂ)}
    have hI : I ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have ha : 1 + 2 / (Real.sqrt 3 : ℂ) ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
    have hs : (Real.sqrt 3 : ℂ) ∈ K := by
      have h := K.div_mem (h2 K) (K.sub_mem ha K.one_mem)
      rwa [add_sub_cancel_left, div_div_cancel₀ two_ne_zero] at h
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact hI
    · exact hs

end Gaussian

section Integral

variable {F : Type*} [Field F] [NumberField F]

/-- Paper: Complete Proof of Lemma III.3.2.1.15, p. 291; joint non-vacuity witness for the hypotheses of
`cm_integral_comparison`.
Standard result: J. H. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, Ch. II,
§§9–10 (a CM elliptic curve over an imaginary quadratic field of class number one admits a
Weierstrass equation smooth outside a finite set `Σ` whose formal `A`-module has
Frobenius-lifting endomorphisms at every `𝔭 ∉ Σ`). -/
theorem exists_cm_integral_data (hF : Module.finrank ℚ F = 2) [IsTotallyComplex F]
    (hh : NumberField.classNumber F = 1) :
    ∃ (Sig : Set (HeightOneSpectrum (𝓞 F))), Sig.Finite ∧
      ∃ (W : WeierstrassCurve (Sig.integer F)), IsUnit W.Δ ∧
        ∃ (ρE : TauCeti.FormalModule (𝓞 F) W.formalGroup),
          ∀ v ∉ Sig, ∃ π : 𝓞 F, Ideal.span {π} = v.asIdeal ∧ ∀ n : ℕ,
            PowerSeries.coeff n ((ρE.act π).toPowerSeries -
                PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈
              v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F)) := by
  sorry

/-- Paper: Complete Lemma III.3.2.1.15, p. 291. Let `F` be imaginary quadratic of class number one (so `H = F`),
`Σ` a finite set of primes, `W` a Weierstrass equation over `𝒪_{F,Σ}` smooth away from `Σ`
(`Δ` a unit) with its normalized differential, and `ρ_E` the formal `A`-module structure on `Ê`
given by complex multiplication. Assume, as supplied by complex multiplication
(Silverman, Advanced Topics, Ch. II, §§9–10), that each `𝔭 ∉ Σ` has a generator `π` whose
series `[π]_{Ê}` reduces to `T^{N𝔭}` modulo `𝔭`. Then the principalizers can be chosen to be
such Frobenius lifts at every `𝔭 ∉ Σ`, and for them `G ≅ Ê` as formal `A`-modules over `𝒪_{F,Σ}`.
The Frobenius-lift hypothesis is the cited input of the printed proof, made explicit. -/
theorem cm_integral_comparison (g : Ground F F) (hF : Module.finrank ℚ F = 2)
    [IsTotallyComplex F] (hh : NumberField.classNumber F = 1)
    (Sig : Set (HeightOneSpectrum (𝓞 F))) (hSig : Sig.Finite)
    (W : WeierstrassCurve (Sig.integer F)) (hW : IsUnit W.Δ)
    (ρE : TauCeti.FormalModule (𝓞 F) W.formalGroup)
    (hfrob : ∀ v ∉ Sig, ∃ π : 𝓞 F, Ideal.span {π} = v.asIdeal ∧ ∀ n : ℕ,
      PowerSeries.coeff n ((ρE.act π).toPowerSeries -
          PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈
        v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))) :
    ∃ (c : CoherentGenerators g) (M : IntegralModel c),
      (∀ v ∉ Sig, ∀ n : ℕ,
        PowerSeries.coeff n ((ρE.act (c.pi v)).toPowerSeries -
            PowerSeries.X ^ Ideal.absNorm v.asIdeal) ∈
          v.asIdeal.map (algebraMap (𝓞 F) (Sig.integer F))) ∧
      ∃ (f : TauCeti.FormalModule.Hom (M.action.map (Algebra.ofId (𝓞 F) (Sig.integer F))) ρE)
        (f' : TauCeti.FormalModule.Hom ρE (M.action.map (Algebra.ofId (𝓞 F) (Sig.integer F)))),
        f'.comp f = TauCeti.FormalModule.Hom.id _ ∧ f.comp f' = TauCeti.FormalModule.Hom.id _ := by
  sorry

end Integral

end Masullo.ADIII
