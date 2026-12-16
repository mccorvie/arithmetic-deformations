module

public import Masullo.PartIII.Chapter4.DivisionSeries
public import Masullo.PartIII.Chapter1.FormalModules.RelativeFrobenius
public import Masullo.Foundations.Completion.Tower
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartIII.Chapter4.AdamsEnvelopes_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.1 (PDF pp. 309–312; TeX lines 28042–28275).

The Lubin–Tate Adams envelopes and the `h`-factorial filtration:
* §III.4.2.1 (p. 309): Frobenius lifts `ψ_v` (`3lt:psi`), polynomial presentations `P = S[X_i] → R`.
* §III.4.2.1.1 (pp. 309–310): prime Adams envelopes `E_v`, global Adams envelope `E`, and tensor
  product decomposition `⨂_{P,v} E_v ≃ E` (`3lt:tensor`).
* §III.4.2.1.2 (p. 310): formal group factorials `n!_G`, division-factor factorials `b_n`, scalar
  factorials `c_n = b_n(0)` (`3lt:factorials`–`3lt:valuations`), and the free `S`-basis `T^n / b_n`
  for `P = S[T]`, `K = (h, T)`.
* §III.4.2.1.3 (pp. 310–312): the `h`-factorial filtration `G_r = b_r M_r` and completion `Ê`
  (`3lt:fil`), Lemma III.4.2.1.1 (`3lt:fibre`, `3lt:qpd`), and Lemma III.4.2.1.2
  (`3lt:completion`, `3lt:cofinal`).

Standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
`Algebra.Smooth (𝓞 H) R`, `w.asIdeal.LiesOver v.asIdeal`, etc.) are passed explicitly rather than
via proposition-typed `variable` binders. Continued in `Masullo.PartIII.Chapter4.LubinTateSite`
(§III.4.2.2). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits
open scoped nonZeroDivisors TensorProduct

/-! ### §III.4.2.1: Frobenius lifts, polynomial presentations, and Adams envelopes -/

section AdamsEnvelopes

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The Frobenius lift `ψ_v` on the polynomial
ring `P = S[X_i : i ∈ ι]` over `S = B⟦h⟧`, acting on `S` by `M.globalFrobenius v`
(`f(h) ↦ f^{σ_v}(Φ_v(h))`) and sending each variable `X_i` to `X_i^{Q_v}`. -/
@[expose] def polyFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type) : P[ι] →+* P[ι] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (M.globalFrobenius v))
    (fun i ↦ MvPolynomial.X i ^ v.asIdeal.absNorm)

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The polynomial presentation map
`P = S[X_i : i ∈ ι] → R` sending `h` to `0`, `b ∈ B` to `algebraMap B R b`, and `X_i` to `u i`. -/
@[expose] def presentationMap (H : Type) [Field H] [NumberField H] {R ι : Type} [CommRing R]
    [Algebra (𝓞 H) R] (u : ι → R) : MvPolynomial ι (PowerSeries (𝓞 H)) →+* R :=
  MvPolynomial.eval₂Hom ((algebraMap (𝓞 H) R).comp PowerSeries.constantCoeff) u

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The parameter `h` lies in the kernel of
every polynomial presentation `P = S[X_i] → R`. -/
theorem presentationMap_ker_mem_h {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    (u : ι → R) : MvPolynomial.C PowerSeries.X ∈ RingHom.ker (presentationMap H u) := by
  simp only [RingHom.mem_ker, presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    PowerSeries.constantCoeff_X, map_zero]

section PolynomialFrobeniusHelpers

private theorem polyFrobenius_C (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (a : S) :
    polyFrobenius M v ι (MvPolynomial.C a) = MvPolynomial.C (M.globalFrobenius v a) := by
  simp only [polyFrobenius, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

private theorem polyFrobenius_X (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (i : ι) :
    polyFrobenius M v ι (MvPolynomial.X i) = MvPolynomial.X i ^ v.asIdeal.absNorm := by
  simp only [polyFrobenius, MvPolynomial.eval₂Hom_X']

private theorem globalFrobenius_comp_apply (u v : HeightOneSpectrum (𝓞 F)) (a : S) :
    M.globalFrobenius u (M.globalFrobenius v a) =
      (a.map (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u * primeIdeal v))).toRingHom).subst
        (M.idealHom (primeIdeal u * primeIdeal v)).toPowerSeries := by
  have hu := PowerSeries.HasSubst.of_constantCoeff_zero'
    (M.idealHom (primeIdeal u)).zero_constantCoeff
  have hv := PowerSeries.HasSubst.of_constantCoeff_zero'
    (M.idealHom (primeIdeal v)).zero_constantCoeff
  let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u))).toRingHom
  have hv' : PowerSeries.HasSubst ((M.idealHom (primeIdeal v)).toPowerSeries.map σ) :=
    .of_constantCoeff_zero' (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (M.idealHom (primeIdeal v)).zero_constantCoeff, map_zero])
  simp only [IntegralModel.globalFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  have hm (b : S) : PowerSeries.map σ (b.subst (M.idealHom (primeIdeal v)).toPowerSeries) =
      (PowerSeries.map σ b).subst (PowerSeries.map σ (M.idealHom (primeIdeal v)).toPowerSeries) :=
    PowerSeries.map_subst hv b
  rw [hm, PowerSeries.subst_comp_subst_apply hv' hu, ← M.idealHom_mul]
  congr 1
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, Ground.sigma, map_mul]
  rfl

end PolynomialFrobeniusHelpers

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. The Frobenius lifts `ψ_u` and `ψ_v` on
`P = S[X_i]` commute for all finite places `u, v` of `F`. -/
theorem polyFrobenius_comm (u v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    (polyFrobenius M u ι).comp (polyFrobenius M v ι) =
      (polyFrobenius M v ι).comp (polyFrobenius M u ι) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, polyFrobenius_C, globalFrobenius_comp_apply]
    rw [mul_comm (primeIdeal u) (primeIdeal v)]
  · intro i
    simp only [RingHom.comp_apply, polyFrobenius_X, map_pow, ← pow_mul]
    rw [Nat.mul_comm]

/-- Paper: Complete III.4.2.1, (III.4.2.1.1), p. 309. At every finite place `v`, `ψ_v` lifts the
`Q_v`-power Frobenius on `P` modulo `𝔭_v P`. -/
theorem polyFrobenius_frobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type) (f : P[ι]) :
    polyFrobenius M v ι f - f ^ v.asIdeal.absNorm ∈
      v.asIdeal.map (algebraMap (𝓞 F) P[ι]) := by sorry

/-- Paper: Complete III.4.2.1.1, p. 309. Multiplicative submonoid of `P` generated by `d_{v,j}`
(`j ≥ 1`) at a finite place `v`. -/
@[expose] def primeDenoms (v : HeightOneSpectrum (𝓞 F)) (ι : Type) : Submonoid P[ι] :=
  Submonoid.closure (Set.range fun j : ℕ ↦ MvPolynomial.C (M.divisionFactor v (j + 1)))

/-- Paper: Complete III.4.2.1.1, p. 309. `ψ_v` maps `primeDenoms` into itself (`ψ_v(d_{v,j}) = d_{v,j+1}`). -/
theorem primeDenoms_stable (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    primeDenoms M v ι ≤ (primeDenoms M v ι).comap (polyFrobenius M v ι) := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change polyFrobenius M v ι (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈ primeDenoms M v ι
  rw [polyFrobenius_C]
  apply Submonoid.subset_closure
  refine ⟨j + 1, congrArg MvPolynomial.C ?_⟩
  change (M.globalFrobenius v ^ (j + 1)) (M.firstDivisionFactor v) =
    M.globalFrobenius v ((M.globalFrobenius v ^ j) (M.firstDivisionFactor v))
  rw [pow_succ']
  rfl

/-- Paper: Complete III.4.2.1.1, p. 309. Extension of `ψ_v` to `P[1/d_{v,j} : j ≥ 1]`. -/
@[expose] def locFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    Localization (primeDenoms M v ι) →+* Localization (primeDenoms M v ι) :=
  IsLocalization.map (Localization (primeDenoms M v ι)) (polyFrobenius M v ι)
    (primeDenoms_stable M v ι)

/-- Paper: Complete III.4.2.1.1, p. 309. On `P[1/d_{v,j} : j ≥ 1]`, `ψ_v(z) - z^{Q_v}` is uniquely
divisible by `π_v = c.pi v` inside the localization. -/
theorem existsUnique_dividedFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type)
    (z : Localization (primeDenoms M v ι)) :
    ∃! w : Localization (primeDenoms M v ι),
      algebraMap (𝓞 H) (Localization (primeDenoms M v ι)) (c.pi v) * w =
        locFrobenius M v ι z - z ^ v.asIdeal.absNorm := by sorry

/-- Paper: Complete III.4.2.1.1, p. 309. Divided Frobenius `z ↦ (ψ_v(z) - z^{Q_v}) / π_v`. -/
@[expose] def dividedFrobenius (v : HeightOneSpectrum (𝓞 F)) (ι : Type)
    (z : Localization (primeDenoms M v ι)) : Localization (primeDenoms M v ι) :=
  (existsUnique_dividedFrobenius M v ι z).exists.choose

/-- Paper: Complete III.4.2.1.1, p. 309. Basic fraction `ψ_v(f) / d_{v,1}` in `P[1/d_{v,j}]`. -/
@[expose] def primeFraction (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (f : P[ι]) :
    Localization (primeDenoms M v ι) :=
  Localization.mk (polyFrobenius M v ι f)
    ⟨MvPolynomial.C (M.divisionFactor v 1), Submonoid.subset_closure ⟨0, rfl⟩⟩

/-- Paper: Complete III.4.2.1.1, p. 309. Prime Adams envelope `E_v`: smallest `P`-subalgebra of
`P[1/d_{v,j} : j ≥ 1]` containing `ψ_v(f)/d_{v,1}` (`f ∈ K`) and stable under `dividedFrobenius`. -/
@[expose] def primeEnvelope (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (K : Ideal P[ι]) :
    Subalgebra P[ι] (Localization (primeDenoms M v ι)) :=
  sInf {E | (∀ f ∈ K, primeFraction M v f ∈ E) ∧ ∀ z ∈ E, dividedFrobenius M v ι z ∈ E}

/-- Paper: Complete III.4.2.1.1, p. 309. Common submonoid generated by all `d_{v,j}` (`j ≥ 1`). -/
@[expose] def allDenoms (ι : Type) : Submonoid P[ι] :=
  ⨆ v : HeightOneSpectrum (𝓞 F), primeDenoms M v ι

/-- Paper: Complete III.4.2.1.1, p. 309. Inclusion `P[1/d_{v,j}] → P[1/d_{u,j} : u, j ≥ 1]`. -/
@[expose] def includePrimeLoc (v : HeightOneSpectrum (𝓞 F)) (ι : Type) :
    Localization (primeDenoms M v ι) →ₐ[P[ι]] Localization (allDenoms M ι) where
  __ := IsLocalization.map (M := primeDenoms M v ι) (T := allDenoms M ι)
    (Localization (allDenoms M ι)) (RingHom.id P[ι])
    (fun _ hx ↦ le_iSup (fun u ↦ primeDenoms M u ι) v hx)
  commutes' p :=
    IsLocalization.map_eq (M := primeDenoms M v ι) (T := allDenoms M ι)
      (Q := Localization (allDenoms M ι)) (g := RingHom.id P[ι])
      (hy := fun _ hx ↦ le_iSup (fun u ↦ primeDenoms M u ι) v hx) p

/-- Paper: Complete III.4.2.1.1, p. 309. Global Adams envelope `E` generated by all `E_v`. -/
@[expose] def adamsEnvelope {ι : Type} (K : Ideal P[ι]) :
    Subalgebra P[ι] (Localization (allDenoms M ι)) :=
  Algebra.adjoin P[ι]
    (⋃ v : HeightOneSpectrum (𝓞 F), includePrimeLoc M v ι '' (primeEnvelope M v K : Set _))

/-- Paper: Complete III.4.2.1.1, (III.4.2.1.2), p. 309. Comparison map `⨂_{P,v} E_v → E`. -/
@[expose] def adamsEnvelopeTensorComparison {ι : Type} (K : Ideal P[ι]) :
    (∐ fun v : HeightOneSpectrum (𝓞 F) ↦ CommAlgCat.of P[ι] (primeEnvelope M v K)) ⟶
      CommAlgCat.of P[ι] (adamsEnvelope M K) :=
  Sigma.desc fun v ↦
    CommAlgCat.ofHom
      (((includePrimeLoc M v ι).comp (primeEnvelope M v K).val).codRestrict
        (adamsEnvelope M K) fun x ↦
          Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, x.val, x.property, rfl⟩))

/-- Paper: Complete III.4.2.1.1, (III.4.2.1.2), p. 309. `⨂_{P,v} E_v → E` is an isomorphism.
The comaximal-divisor argument applies to arbitrary ideals `K` and arbitrary variable sets. -/
theorem adamsEnvelope_tensor_iso {ι : Type} (K : Ideal P[ι]) :
    IsIso (adamsEnvelopeTensorComparison M K) := by sorry

end AdamsEnvelopes

/-! ### §III.4.2.1.2: The scalar factorials and their valuations -/

section ScalarFactorials

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.4), p. 310. The `Q`-adic factorial valuation
`w_Q(n) = ∑_{j ≥ 1} ⌊n / Q^j⌋` (for `Q ≥ 2`, every term with `j > n` vanishes). -/
@[expose] def qFactorialVal (Q n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, n / Q ^ j

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3), p. 310. Formal group factorial `n!_G = ∏_{i=1}^n s_i(h)`. -/
@[expose] def formalFactorial (n : ℕ) : PowerSeries (𝓞 H) :=
  ∏ i ∈ Finset.Icc 1 n, M.intQuotient (i : ℤ)

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3), p. 310. Division-factor factorial
`b_n = ∏_v ∏_{j ≥ 1} d_{v,j}^{⌊n / Q_v^j⌋}` in `S = B⟦h⟧` (finite support in `v`). -/
@[expose] def factorialSeries (n : ℕ) : PowerSeries (𝓞 H) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3), p. 310. Scalar factorial `c_n = b_n(0)` in `B`. -/
@[expose] def scalarFactorial (n : ℕ) : 𝓞 H := (factorialSeries M n).constantCoeff

section ScalarFactorialHelpers

private theorem factorialPrime_support_le (n : ℕ) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 n, M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j)) ⊆
      {v | v.asIdeal.absNorm ≤ n} := by
  intro v hv
  change v.asIdeal.absNorm ≤ n
  by_contra! hn
  apply hv
  apply Finset.prod_eq_one
  intro j hj
  rw [Nat.div_eq_of_lt (hn.trans_le (le_self_pow₀ (by omega)
    (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1))), pow_zero]

private theorem divisionFactor_constantCoeff_span (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    Ideal.span {(M.divisionFactor v (j + 1)).constantCoeff} =
      v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  rw [M.divisionFactor_constantCoeff]
  let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (c.pi v)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (c.generates v)

private theorem divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  intro h
  have hspan := divisionFactor_constantCoeff_span M v j
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

open scoped Classical in
private theorem divisionFactor_constantCoeff_intValuation {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (u : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    w.intValuation (M.divisionFactor u (j + 1)).constantCoeff =
      if u = v then WithZero.exp (-1 : ℤ) else 1 := by
  classical
  let := hw
  by_cases huv : u = v
  · subst u
    let := g.unramified w
    rw [ite_eq_left rfl, w.intValuation_eq_exp_neg_multiplicity
      (divisionFactor_constantCoeff_ne_zero M v j), divisionFactor_constantCoeff_span,
      ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal
        (Ideal.map_ne_bot_of_ne_bot v.ne_bot), Ideal.ramificationIdx_eq_one, Nat.cast_one]
  · rw [ite_eq_right huv, w.intValuation_eq_one_iff]
    intro hm
    apply huv
    apply HeightOneSpectrum.ext
    apply u.isMaximal.eq_of_le v.isPrime.ne_top
    rw [Ideal.over_def w.asIdeal v.asIdeal, Ideal.under, ← Ideal.map_le_iff_le_comap,
      ← divisionFactor_constantCoeff_span M u j, Ideal.span_singleton_le_iff_mem]
    exact hm

end ScalarFactorialHelpers

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.3)–(III.4.2.1.4), p. 310. Finiteness of the product
defining `b_n`, and `v_w(c_n) = w_{Q_v}(n)` at `w ∣ v` (multiplicative convention). -/
theorem scalarFactorial_valuation {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    (Function.mulSupport fun u : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 n, M.divisionFactor u j ^ (n / u.asIdeal.absNorm ^ j)).Finite ∧
    w.valuation H (algebraMap (𝓞 H) H (scalarFactorial M n)) =
      WithZero.exp (-(qFactorialVal v.asIdeal.absNorm n : ℤ)) := by
  classical
  have hs := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
    (S := 𝓞 F) n).subset (factorialPrime_support_le M n)
  refine ⟨hs, ?_⟩
  rw [w.valuation_of_algebraMap, scalarFactorial, factorialSeries]
  let val := w.intValuation.toMonoidHom.comp PowerSeries.constantCoeff.toMonoidHom
  change val (∏ᶠ u, ∏ j ∈ Finset.Icc 1 n,
    M.divisionFactor u j ^ (n / u.asIdeal.absNorm ^ j)) = _
  rw [map_finprod val hs, finprod_eq_single _ v]
  · change w.intValuation (PowerSeries.constantCoeff (∏ j ∈ Finset.Icc 1 n,
      M.divisionFactor v j ^ (n / v.asIdeal.absNorm ^ j))) = _
    simp only [map_prod, map_pow]
    rw [qFactorialVal, Nat.cast_sum, ← Finset.sum_neg_distrib]
    have hex (s : Finset ℕ) :
        WithZero.exp (∑ j ∈ s, -(↑(n / v.asIdeal.absNorm ^ j) : ℤ)) =
          ∏ j ∈ s, WithZero.exp (-(↑(n / v.asIdeal.absNorm ^ j) : ℤ)) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.prod_empty, WithZero.exp_zero]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj, WithZero.exp_add, ih]
    rw [hex]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    simp only [divisionFactor_constantCoeff_intValuation M hw, eq_self, ite_true,
      ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  · intro u huv
    change w.intValuation (PowerSeries.constantCoeff (∏ j ∈ Finset.Icc 1 n,
      M.divisionFactor u j ^ (n / u.asIdeal.absNorm ^ j))) = 1
    simp only [map_prod, map_pow]
    apply Finset.prod_eq_one
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    simp only [divisionFactor_constantCoeff_intValuation M hw, ite_eq_right huv,
      one_pow]

/-- Paper: Complete III.4.2.1.2, (III.4.2.1.4), p. 310. Valuation of `n!` at `w ∣ v` in the
unramified Hilbert class field `g`: `v_w(n!) = e_v ∑_{j ≥ 1} ⌊n / p^j⌋`. -/
theorem natFactorial_valuation (g : Ground F H) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    w.valuation H (algebraMap (𝓞 H) H (n.factorial : 𝓞 H)) =
      WithZero.exp
        (-((v.asIdeal.ramificationIdx ℤ * qFactorialVal (residueChar v) n : ℕ) : ℤ)) := by
  let p := residueChar v
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let J : Ideal ℤ := Ideal.span {(n.factorial : ℤ)}
  have : v.asIdeal.LiesOver I := by
    constructor
    ext a
    rw [Ideal.mem_span_singleton, Ideal.under, Ideal.mem_comap, eq_intCast,
      ← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff]
    rfl
  let := hw
  let := g.unramified w
  let : Fact p.Prime := ⟨residueChar_prime v⟩
  have hm : multiplicity p n.factorial = qFactorialVal p n := by
    rw [qFactorialVal, ← Finset.Ico_succ_right_eq_Icc, multiplicity_factorial
      (Nat.lt_succ_of_le (Nat.log_le_self p n))]
    rfl
  have hJ : J.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(n.factorial : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hJ' : (J.map (algebraMap ℤ (𝓞 F))).map (algebraMap (𝓞 F) (𝓞 H)) =
      Ideal.span {(n.factorial : 𝓞 H)} := by
    rw [hJ, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ← hJ',
    Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul v.asIdeal w.asIdeal w.ne_bot,
    Ideal.ramificationIdx_eq_one, one_mul,
    Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul I v.asIdeal v.ne_bot]
  dsimp only [I, J]
  rw [Ideal.multiplicity_span_eq_multiplicity, Int.natCast_multiplicity, hm]

/-- Paper: Complete III.4.2.1.2, p. 310. For `P = S[T]`, `K = (h, T)`, `E` is free over `S` on
the basis `T^n / b_n` (`n ≥ 0`). -/
theorem line_adamsEnvelope_free_basis :
    let P := MvPolynomial Unit (PowerSeries (𝓞 H))
    let K : Ideal P := Ideal.span {MvPolynomial.C PowerSeries.X, MvPolynomial.X ()}
    ∃ b : Module.Basis ℕ (PowerSeries (𝓞 H)) (adamsEnvelope M K), ∀ n : ℕ,
      algebraMap (PowerSeries (𝓞 H)) (Localization (allDenoms M Unit)) (factorialSeries M n) *
        (b n).val = algebraMap P (Localization (allDenoms M Unit)) (MvPolynomial.X () ^ n) := by
  sorry

end ScalarFactorials

/-! ### §III.4.2.1.3: The `h`-factorial filtration, Lemma III.4.2.1.1, and Lemma III.4.2.1.2 -/

section FactorialFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

section DenominatorUnitHelpers

private theorem allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
    (f : P[ι] →+* A) (hh : IsNilpotent (f (MvPolynomial.C PowerSeries.X)))
    (hc : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (f (MvPolynomial.C (PowerSeries.C b))))
    (s : allDenoms M ι) : IsUnit (f s.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤ (IsUnit.submonoid A).comap f) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  change IsUnit (f (MvPolynomial.C d))
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hu
  rw [hu, map_add, map_mul, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute _ (hc _ (divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

end DenominatorUnitHelpers

private theorem allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨r, ?_⟩
    rw [← map_pow]
    change l (Ideal.Quotient.mk (K ^ r) (MvPolynomial.C PowerSeries.X ^ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun h ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Evaluation map `E → (P / K^r) ⊗_B H`. -/
def evalOrderMap {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) :
    adamsEnvelope M K →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H :=
  (IsLocalization.lift (allDenoms_units_mod_pow M K hh r)).comp (adamsEnvelope M K).val.toRingHom

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. On elements of `P`, `evalOrderMap` agrees
with the canonical map `P → P / K^r → (P / K^r) ⊗_B H`. -/
theorem evalOrderMap_algebraMap {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (p : P[ι]) :
    evalOrderMap M K hh r (algebraMap P[ι] (adamsEnvelope M K) p) =
      (Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H)
        (Ideal.Quotient.mk (K ^ r) p) := by
  change IsLocalization.lift (allDenoms_units_mod_pow M K hh r)
      (algebraMap P[ι] (Localization (allDenoms M ι)) p) = _
  exact IsLocalization.lift_eq (allDenoms_units_mod_pow M K hh r) p

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Rational order ideal
`M_r = ker(E → (P / K^r) ⊗_B H)`. -/
@[expose] def orderIdeal {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (r : ℕ) : Ideal (adamsEnvelope M K) :=
  RingHom.ker (evalOrderMap M K hh r)

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `h`-factorial filtration `G_r = b_r M_r`. -/
@[expose] def hFactorialFiltration {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) : Ideal (adamsEnvelope M K) :=
  Ideal.span {algebraMap S (adamsEnvelope M K) (factorialSeries M r)} * orderIdeal M K hh r

section FactorialFiltrationHelpers

private theorem factorialSeries_dvd {i j : ℕ} (hij : i ≤ j) :
    factorialSeries M i ∣ factorialSeries M j := by
  classical
  let hs : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ j}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le j
  rw [factorialSeries, factorialSeries,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := hs.toFinset)
      (fun v hv ↦ hs.mem_toFinset.mpr (Nat.le_trans (factorialPrime_support_le M i hv) hij)),
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := hs.toFinset)
      (fun v hv ↦ hs.mem_toFinset.mpr (factorialPrime_support_le M j hv))]
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  refine (Finset.prod_dvd_prod_of_dvd _ _ (fun k _ ↦
    pow_dvd_pow _ (Nat.div_le_div_right hij))).trans ?_
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hij)

private theorem orderIdeal_antitone {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Antitone (orderIdeal M K hh) := by
  intro i j hij x hx
  let q := Ideal.Quotient.factorₐ (𝓞 H) (Ideal.pow_le_pow_right (I := K) hij)
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  let fi : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ i) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M K hh i)
  let fj : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ j) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M K hh j)
  have he : fi = f.toRingHom.comp fj := by
    apply IsLocalization.ringHom_ext (allDenoms M ι)
    apply RingHom.ext
    intro p
    dsimp only [fi, fj]
    simp only [RingHom.comp_apply, IsLocalization.lift_eq]
    rfl
  change fi x.val = 0
  change fj x.val = 0 at hx
  rw [he, RingHom.comp_apply, hx, map_zero]

end FactorialFiltrationHelpers

private theorem hFactorialFiltration_antitone {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Antitone (hFactorialFiltration M K hh) := by
  intro i j hij
  apply Ideal.mul_mono
  · rw [Ideal.span_singleton_le_span_singleton]
    exact map_dvd _ (factorialSeries_dvd M hij)
  · exact orderIdeal_antitone M K hh hij

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `h`-factorial filtration as a
`Masullo.System` on `E`. -/
def hFactorialSystem {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    Masullo.System (adamsEnvelope M K) where
  level := hFactorialFiltration M K hh
  anti := hFactorialFiltration_antitone M K hh

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Level `r` of `hFactorialSystem` is
`hFactorialFiltration M K hh r = b_r M_r`. -/
theorem hFactorialSystem_level {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) :
    (hFactorialSystem M K hh).level r = hFactorialFiltration M K hh r := by rfl

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `h`-factorial completion
`Ê = lim_r E / G_r` as a structured type (`CommRing` and `S`-algebra via `inferInstanceAs`). -/
@[expose] def factorialCompletion {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Type := (hFactorialSystem M K hh).limit
instance instCommRingFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : CommRing (factorialCompletion M K hh) :=
  inferInstanceAs (CommRing (hFactorialSystem M K hh).limit)
instance instAlgebraSFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) : Algebra S (factorialCompletion M K hh) :=
  ((hFactorialSystem M K hh).of.comp (algebraMap S (adamsEnvelope M K))).toAlgebra

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Canonical `S`-algebra map `E → Ê`. -/
def toFactorialCompletion {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    adamsEnvelope M K →ₐ[S] factorialCompletion M K hh where
  __ := (hFactorialSystem M K hh).of
  commutes' _ := rfl

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. Underlying map of
`toFactorialCompletion` is `(hFactorialSystem M K hh).of`. -/
theorem toFactorialCompletion_apply {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (x : adamsEnvelope M K) :
    toFactorialCompletion M K hh x = (hFactorialSystem M K hh).of x := by rfl

/-- Paper: Complete III.4.2.1.3, (III.4.2.1.5), p. 310. The `S`-algebra map on `Ê` factors
through `E → Ê`. -/
theorem factorialCompletion_algebraMap {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (s : S) :
    algebraMap S (factorialCompletion M K hh) s =
      (hFactorialSystem M K hh).of (algebraMap S (adamsEnvelope M K) s) := rfl

private theorem baseFactorialSystem_anti :
    Antitone (fun r : ℕ ↦ Ideal.span {PowerSeries.X ^ r * factorialSeries M r}) := by
  intro i j hij
  rw [Ideal.span_singleton_le_span_singleton]
  exact mul_dvd_mul (pow_dvd_pow _ hij) (factorialSeries_dvd M hij)
/-- Paper: Complete III.4.2.1.3, p. 310. The system of ideals `(h^r b_r)` on `S = B⟦h⟧`. -/
def baseFactorialSystem : Masullo.System S where
  level r := Ideal.span {PowerSeries.X ^ r * factorialSeries M r}
  anti := baseFactorialSystem_anti M

/-- Paper: Complete III.4.2.1.3, p. 310. Level `r` of `baseFactorialSystem` is `(h^r b_r)`. -/
theorem baseFactorialSystem_level (r : ℕ) :
    (baseFactorialSystem M).level r = Ideal.span {PowerSeries.X ^ r * factorialSeries M r} := by rfl

section BaseFactorialCompletionHelpers

private theorem system_of_bijective_of_le_pow {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] (hI : I ≤ Ring.jacobson A) (D : Masullo.System A)
    (hD : ∀ n, D.level n ≤ I ^ n) : Function.Bijective D.of := by
  constructor
  · intro a b hab
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hD n (Ideal.Quotient.eq.mp (congrArg (fun x : D.limit ↦ x.val n) hab))
  · intro x
    choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (x.val n)
    have ha' {m n : ℕ} (hmn : m ≤ n) : a n ≡ a m [SMOD D.level m] := by
      apply SModEq.sub_mem.mpr
      apply Ideal.Quotient.eq.mp
      rw [← Ideal.Quotient.factor_mk (D.anti hmn), ha, D.compat x hmn, ha]
    have hc {m n : ℕ} (hmn : m ≤ n) : a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact (ha' hmn).symm.mono (hD m)
    obtain ⟨b, hb⟩ := IsPrecomplete.prec (I := I) (M := A) inferInstance @hc
    refine ⟨b, Subtype.ext (funext fun r ↦ ?_)⟩
    let q := Ideal.Quotient.mk (D.level r)
    change q b = x.val r
    rw [← ha r]
    let : IsHausdorff I (A ⧸ D.level r) := IsHausdorff.of_le_jacobson _ _ hI
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    have hbr : a (max r n) ≡ b [SMOD (I ^ n • ⊤ : Submodule A A)] :=
      (hb _).mono (by
        rw [Ideal.smul_eq_mul, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mul_top]
        exact Ideal.pow_le_pow_right (le_max_right _ _))
    have hq : q (a (max r n)) = q (a r) :=
      Ideal.Quotient.eq.mpr (SModEq.sub_mem.mp (ha' (le_max_left _ _)))
    rw [← hq]
    apply SModEq.sub_mem.mpr
    rw [← map_sub]
    have hm : b - a (max r n) ∈ (I ^ n : Ideal A) := by
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using SModEq.sub_mem.mp hbr.symm
    exact Submodule.map_le_smul_top (I ^ n) (Ideal.Quotient.mkₐ A (D.level r)).toLinearMap
      ⟨b - a (max r n), hm, rfl⟩

end BaseFactorialCompletionHelpers

/-- Paper: Complete III.4.2.1.3, p. 310. For `h ∈ K`, `h^r b_r E ⊆ G_r`, and the completion of
`S` for `(h^r b_r)` is already `S`. -/
theorem baseFactorialSystem_limit_equiv {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) :
    (∀ r : ℕ, Ideal.span
        {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ r * factorialSeries M r)} ≤
        hFactorialFiltration M K hh r) ∧
      Function.Bijective (baseFactorialSystem M).of := by
  constructor
  · intro r
    have hpow : algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ r) ∈ orderIdeal M K hh r := by
      have h : algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ r) =
          algebraMap P[ι] (adamsEnvelope M K) (MvPolynomial.C PowerSeries.X ^ r) := by
        rw [map_pow, map_pow]
        rfl
      rw [orderIdeal, RingHom.mem_ker, h, evalOrderMap_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
    rw [Ideal.span_singleton_le_iff_mem, hFactorialFiltration, map_mul]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpow, mul_comm _ _⟩
  · let I : Ideal S := Ideal.span {PowerSeries.X}
    apply system_of_bijective_of_le_pow I
    · rw [Ideal.span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
      intro y
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, map_one, zero_add]
      exact isUnit_one
    · intro r
      dsimp only [I]
      rw [baseFactorialSystem_level, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
      exact dvd_mul_right _ _

/-! #### The special fibre `E_0 = E / h` and Lemma III.4.2.1.1 -/

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The special-fibre polynomial ring `P_0 = P / h`. -/
@[expose] def specialFibrePoly (H : Type) [Field H] [NumberField H] (ι : Type) : Type :=
  MvPolynomial ι (PowerSeries (𝓞 H)) ⧸
    Ideal.span {(MvPolynomial.C PowerSeries.X : MvPolynomial ι (PowerSeries (𝓞 H)))}
instance instCommRingSpecialFibrePolyLubinTate (ι : Type) : CommRing (specialFibrePoly H ι) :=
  inferInstanceAs (CommRing (P[ι] ⧸ Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}))
instance instAlgebraBSpecialFibrePolyLubinTate (ι : Type) :
    Algebra (𝓞 H) (specialFibrePoly H ι) :=
  inferInstanceAs (Algebra (𝓞 H) (P[ι] ⧸ Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}))

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The quotient projection `P → P_0 = P / h`. -/
@[expose] def toSpecialFibrePoly (H : Type) [Field H] [NumberField H] (ι : Type) :
    MvPolynomial ι (PowerSeries (𝓞 H)) →+* specialFibrePoly H ι :=
  Ideal.Quotient.mk (Ideal.span {(MvPolynomial.C PowerSeries.X : MvPolynomial ι (PowerSeries (𝓞 H)))})

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The special-fibre ideal `K_0 = K / hP` in `P_0`. -/
@[expose] def specialFibreIdeal {ι : Type} (K : Ideal P[ι]) : Ideal (specialFibrePoly H ι) :=
  K.map (toSpecialFibrePoly H ι)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The special-fibre algebra `E_0 = E / h`. -/
@[expose] def specialFibreEnvelope {ι : Type} (K : Ideal P[ι]) : Type :=
  adamsEnvelope M K ⧸ Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}
instance instCommRingSpecialFibreEnvelopeLubinTate {ι : Type} (K : Ideal P[ι]) :
    CommRing (specialFibreEnvelope M K) :=
  inferInstanceAs (CommRing (adamsEnvelope M K ⧸
    Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}))
instance instAlgebraBSpecialFibreEnvelopeLubinTate {ι : Type} (K : Ideal P[ι]) :
    Algebra (𝓞 H) (specialFibreEnvelope M K) :=
  inferInstanceAs (Algebra (𝓞 H) (adamsEnvelope M K ⧸
    Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}))

/-- Paper: Complete Lemma III.4.2.1.1 and (III.4.2.1.8), pp. 310–311. Reduction `ρ : E → E_0`. -/
@[expose] def toSpecialFibreEnvelope {ι : Type} (K : Ideal P[ι]) :
    adamsEnvelope M K →+* specialFibreEnvelope M K :=
  Ideal.Quotient.mk (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})

private theorem polyToSpecialFibreEnvelope_kills_h {ι : Type} (K : Ideal P[ι]) (x : P[ι])
    (hx : x ∈ Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}) :
    ((toSpecialFibreEnvelope M K).comp (algebraMap P[ι] (adamsEnvelope M K))) x = 0 := by
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  have hz : toSpecialFibreEnvelope M K
      (algebraMap P[ι] (adamsEnvelope M K) (MvPolynomial.C PowerSeries.X)) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
      (algebraMap S (adamsEnvelope M K) PowerSeries.X) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_mul, RingHom.comp_apply, hz, zero_mul]
/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The canonical map `P_0 → E_0`. -/
def polyToSpecialFibreEnvelope {ι : Type} (K : Ideal P[ι]) :
    specialFibrePoly H ι →+* specialFibreEnvelope M K :=
  Ideal.Quotient.lift (Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])})
    ((toSpecialFibreEnvelope M K).comp (algebraMap P[ι] (adamsEnvelope M K)))
    (polyToSpecialFibreEnvelope_kills_h M K)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. Compatibility of `P_0 → E_0` with `P → E → E_0`. -/
theorem polyToSpecialFibreEnvelope_comp {ι : Type} (K : Ideal P[ι]) :
    (polyToSpecialFibreEnvelope M K).comp (toSpecialFibrePoly H ι) =
      (toSpecialFibreEnvelope M K).comp (algebraMap P[ι] (adamsEnvelope M K)) := by
  exact RingHom.ext fun _ ↦ rfl

private theorem allDenoms_units_specialRat (ι : Type) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H).toRingHom.comp
      (toSpecialFibrePoly H ι) s.val) := by
  let A := TensorProduct (𝓞 H) (specialFibrePoly H ι) H
  let l : specialFibrePoly H ι →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (toSpecialFibrePoly H ι)
  apply allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨1, ?_⟩
    rw [pow_one]
    have hz : toSpecialFibrePoly H ι (MvPolynomial.C PowerSeries.X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change l (toSpecialFibrePoly H ι (MvPolynomial.C PowerSeries.X)) = 0
    rw [hz, map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun h ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t
private theorem specialFibreToRat_kills_h {ι : Type} (K : Ideal P[ι]) (x : adamsEnvelope M K)
    (hx : x ∈ Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) :
    ((IsLocalization.lift (allDenoms_units_specialRat M ι)).comp
      (adamsEnvelope M K).val.toRingHom) x = 0 := by
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [map_mul, RingHom.comp_apply]
  change IsLocalization.lift (allDenoms_units_specialRat M ι)
    (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C PowerSeries.X)) * _ = 0
  have hz : toSpecialFibrePoly H ι (MvPolynomial.C PowerSeries.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [IsLocalization.lift_eq, RingHom.comp_apply, hz, map_zero, zero_mul]
/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The canonical homomorphism `E_0 → P_0 ⊗_B H`. -/
def specialFibreToRat {ι : Type} (K : Ideal P[ι]) :
    specialFibreEnvelope M K →+* TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
  Ideal.Quotient.lift (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
    ((IsLocalization.lift (allDenoms_units_specialRat M ι)).comp (adamsEnvelope M K).val.toRingHom)
    (specialFibreToRat_kills_h M K)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The homomorphism `E_0 → P_0 ⊗_B H` restricts along
`P_0 → E_0` to `includeLeft : P_0 → P_0 ⊗_B H`. -/
theorem specialFibreToRat_comp {ι : Type} (K : Ideal P[ι]) :
    (specialFibreToRat M K).comp (polyToSpecialFibreEnvelope M K) =
      (Algebra.TensorProduct.includeLeft :
        specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H).toRingHom := by
  ext q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact IsLocalization.lift_eq (allDenoms_units_specialRat M ι) p

private theorem primeCompl_units_H (v : HeightOneSpectrum (𝓞 F))
    (s : v.asIdeal.primeCompl) : IsUnit (algebraMap (𝓞 F) H s.val) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hs : (s : 𝓞 F) = 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 F) H) (hz.trans (map_zero _).symm)
  exact s.property (hs.symm ▸ v.asIdeal.zero_mem)
/-- Paper: Complete Lemma III.4.2.1.1, p. 310. The canonical embedding `A_{(𝔭_v)} → H`. -/
def localRingToH (v : HeightOneSpectrum (𝓞 F)) : Localization.AtPrime v.asIdeal →+* H :=
  IsLocalization.lift (primeCompl_units_H (F := F) (H := H) v)

/-- Paper: Complete Lemma III.4.2.1.1, p. 310. On `A = 𝓞 F`, `localRingToH` agrees with
`algebraMap (𝓞 F) H`. -/
theorem localRingToH_algebraMap (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    localRingToH (F := F) (H := H) v (algebraMap (𝓞 F) (Localization.AtPrime v.asIdeal) a) =
      algebraMap (𝓞 F) H a := by
  exact IsLocalization.lift_eq (primeCompl_units_H (F := F) (H := H) v) a

/-- Paper: Complete Lemma III.4.2.1.1 (flatness), p. 310. For smooth `R` with finite presentation
`P = S[X_1,…,X_l] ↠ R` and kernel `K`, `E_0 = E / h` is `B`-flat. -/
theorem specialFibreEnvelope_flat {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    Module.Flat (𝓞 H) (specialFibreEnvelope M (RingHom.ker (presentationMap H u))) := by sorry

/-- Paper: Complete Lemma III.4.2.1.1 (embedding), p. 310. `E_0 = E / h` embeds into `P_0 ⊗_B H`. -/
theorem specialFibreToRat_injective {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    Function.Injective (specialFibreToRat M (RingHom.ker (presentationMap H u))) := by sorry

/-- Paper: Complete Lemma III.4.2.1.1 (local generators), (III.4.2.1.6), p. 310. Locally at `v`
with uniformizer `ϖ ∈ A_{(𝔭_v)}`, `E_0` is generated over `P_0` by `f^n / ϖ^{w_Q(n)}` (`f ∈ K_0`,
`n ≥ 1`). -/
theorem specialFibreEnvelope_local_generators {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : Localization.AtPrime v.asIdeal) (hϖ : Irreducible ϖ) :
    let K := RingHom.ker (presentationMap H u)
    let K₀ := specialFibreIdeal K
    letI : Algebra (Localization.AtPrime v.asIdeal)
        (TensorProduct (𝓞 H) (specialFibrePoly H ι) H) :=
      (Algebra.TensorProduct.includeRight.toRingHom.comp (localRingToH (F := F) (H := H) v)).toAlgebra
    Algebra.adjoin (Localization.AtPrime v.asIdeal) (Set.range (specialFibreToRat M K)) =
      Algebra.adjoin (Localization.AtPrime v.asIdeal)
        (Set.range (Algebra.TensorProduct.includeLeft :
            specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H) ∪
          {z | ∃ f ∈ K₀, ∃ n : ℕ, 1 ≤ n ∧
            z = (f ^ n : specialFibrePoly H ι) ⊗ₜ[𝓞 H]
              ((localRingToH (F := F) (H := H) v ϖ) ^ qFactorialVal v.asIdeal.absNorm n)⁻¹}) := by
  sorry

/-- Paper: Complete Lemma III.4.2.1.1 (functoriality), p. 310. Every ordinary `B`-algebra
substitution `φ_0 : P_0 → P'_0` sending `K_0` into `K'_0` induces a unique map `E_0 → E'_0`. -/
theorem specialFibreEnvelope_functorial {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] [Finite ι] [Finite κ]
    (hR : Algebra.Smooth (𝓞 H) R) (hR' : Algebra.Smooth (𝓞 H) R')
    (u : ι → R) (hu : Function.Surjective (presentationMap H u))
    (u' : κ → R') (hu' : Function.Surjective (presentationMap H u'))
    (φ₀ : specialFibrePoly H ι →ₐ[𝓞 H] specialFibrePoly H κ)
    (hφ : (specialFibreIdeal (RingHom.ker (presentationMap H u))).map φ₀.toRingHom ≤
      specialFibreIdeal (RingHom.ker (presentationMap H u'))) :
    ∃! ψ : specialFibreEnvelope M (RingHom.ker (presentationMap H u)) →ₐ[𝓞 H]
        specialFibreEnvelope M (RingHom.ker (presentationMap H u')),
      ψ.toRingHom.comp (polyToSpecialFibreEnvelope M _) =
        (polyToSpecialFibreEnvelope M _).comp φ₀.toRingHom := by sorry

/-! #### Lemma III.4.2.1.2: Reduction of the factorial completion -/

/-- Paper: Complete (III.4.2.1.8), p. 311. Special-fibre order ideal `N_r = E_0 ∩ K_0^r (P_0 ⊗_B H)`. -/
@[expose] def specialOrderIdeal {ι : Type} (K : Ideal P[ι]) (r : ℕ) :
    Ideal (specialFibreEnvelope M K) :=
  ((specialFibreIdeal K ^ r).map
    (Algebra.TensorProduct.includeLeft :
      specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H).toRingHom).comap
    (specialFibreToRat M K)

private theorem specialFactorialSystem_anti {ι : Type} (K : Ideal P[ι]) :
    Antitone (fun r : ℕ ↦
      Ideal.span {algebraMap (𝓞 H) (specialFibreEnvelope M K) (scalarFactorial M r)} *
        specialOrderIdeal M K r) := by
  intro i j hij
  apply Ideal.mul_mono
  · rw [Ideal.span_singleton_le_span_singleton]
    exact map_dvd (algebraMap (𝓞 H) (specialFibreEnvelope M K))
      (map_dvd PowerSeries.constantCoeff (factorialSeries_dvd M hij))
  · exact Ideal.comap_mono (Ideal.map_mono (Ideal.pow_le_pow_right hij))

/-- Paper: Complete (III.4.2.1.8)–(III.4.2.1.9), p. 311. System `(c_r N_r)` on `E_0`. -/
def specialFactorialSystem {ι : Type} (K : Ideal P[ι]) :
    Masullo.System (specialFibreEnvelope M K) where
  level r := Ideal.span {algebraMap (𝓞 H) (specialFibreEnvelope M K) (scalarFactorial M r)} *
    specialOrderIdeal M K r
  anti := specialFactorialSystem_anti M K

/-- Paper: Complete (III.4.2.1.8)–(III.4.2.1.9), p. 311. Level `r` of `specialFactorialSystem`
is `c_r N_r`. -/
theorem specialFactorialSystem_level {ι : Type} (K : Ideal P[ι]) (r : ℕ) :
    (specialFactorialSystem M K).level r =
      Ideal.span {algebraMap (𝓞 H) (specialFibreEnvelope M K) (scalarFactorial M r)} *
        specialOrderIdeal M K r := by rfl

/-- Paper: Complete (III.4.2.1.9), p. 311. Special-fibre completion `lim_r E_0 / (c_r N_r)`. -/
@[expose] def specialFactorialCompletion {ι : Type} (K : Ideal P[ι]) : Type :=
  (specialFactorialSystem M K).limit
instance instCommRingSpecialFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι]) :
    CommRing (specialFactorialCompletion M K) :=
  inferInstanceAs (CommRing (specialFactorialSystem M K).limit)
instance instAlgebraBSpecialFactorialCompletionLubinTate {ι : Type} (K : Ideal P[ι]) :
    Algebra (𝓞 H) (specialFactorialCompletion M K) :=
  ((specialFactorialSystem M K).of.comp (algebraMap (𝓞 H) (specialFibreEnvelope M K))).toAlgebra

/-- Paper: Complete (III.4.2.1.9), p. 311. Canonical `B`-algebra map `E_0 → lim_r E_0 / (c_r N_r)`. -/
def toSpecialFactorialCompletion {ι : Type} (K : Ideal P[ι]) :
    specialFibreEnvelope M K →ₐ[𝓞 H] specialFactorialCompletion M K where
  __ := (specialFactorialSystem M K).of
  commutes' _ := rfl

/-- Paper: Complete (III.4.2.1.9), p. 311. Underlying map of `toSpecialFactorialCompletion` is
`(specialFactorialSystem M K).of`. -/
theorem toSpecialFactorialCompletion_apply {ι : Type} (K : Ideal P[ι])
    (x : specialFibreEnvelope M K) :
    toSpecialFactorialCompletion M K x = (specialFactorialSystem M K).of x := by rfl

/-- Paper: Complete (III.4.2.1.9), p. 311. The `B`-algebra map on `specialFactorialCompletion`
factors through `E_0 → lim_r E_0 / (c_r N_r)`. -/
theorem specialFactorialCompletion_algebraMap {ι : Type} (K : Ideal P[ι]) (b : 𝓞 H) :
    algebraMap (𝓞 H) (specialFactorialCompletion M K) b =
      (specialFactorialSystem M K).of (algebraMap (𝓞 H) (specialFibreEnvelope M K) b) := rfl

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. The ideal `(w, h)` of `S = B⟦h⟧`. -/
@[expose] def idealWH (w : HeightOneSpectrum (𝓞 H)) : Ideal S :=
  w.asIdeal.map PowerSeries.C ⊔ Ideal.span {PowerSeries.X}

/-- Paper: Complete Lemma III.4.2.1.2, (III.4.2.1.9), p. 311. Cofinality for `r ≥ 1`:
`c_{3r-2} N_{3r-2} ⊆ ρ(G_r) ⊆ c_r N_r`. -/
theorem hFactorialFiltration_cofinal {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (r : ℕ) (hr : 1 ≤ r) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    (specialFactorialSystem M K).level (3 * r - 2) ≤
        (hFactorialFiltration M K hh r).map (toSpecialFibreEnvelope M K) ∧
      (hFactorialFiltration M K hh r).map (toSpecialFibreEnvelope M K) ≤
        (specialFactorialSystem M K).level r := by sorry

section DerivedReductionStatements

attribute [local instance] HasDerivedCategory.standard

/-- Derived base change `K ↦ K ⊗ᴸ_R T` along a ring homomorphism `f : R →+* T`. -/
@[expose] def derivedBaseChangeFunctor {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂]
    (f : A₁ →+* A₂) : DerivedCategory (ModuleCat.{0} A₁) ⥤ DerivedCategory (ModuleCat.{0} A₂) :=
  (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0, 0, 0} f).functor

local notation "single₀[" A "]" => DerivedCategory.singleFunctor (ModuleCat A) 0

/-- Paper: Complete Lemma III.4.2.1.2, (III.4.2.1.9), p. 311. Derived special fibre:
`Ê /ᴸ h ≃ lim_r E_0 / (c_r N_r)` in `D(B)`. -/
theorem factorialCompletion_derivedMod_h {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    Nonempty ((derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H))).obj
        (single₀[S].obj (ModuleCat.of S (factorialCompletion M K hh))) ≅
      single₀[𝓞 H].obj (ModuleCat.of (𝓞 H) (specialFactorialCompletion M K))) := by sorry

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. Quotient `E / t^m` (`t = d_{v,j}`, `j ≥ 1`). -/
@[expose] def adamsEnvelopeModPow {ι : Type} (K : Ideal P[ι]) (v : HeightOneSpectrum (𝓞 F))
    (j : ℕ+) (m : ℕ) : Type :=
  adamsEnvelope M K ⧸ Ideal.span {algebraMap S (adamsEnvelope M K) (M.divisionFactor v j.val ^ m)}
instance instCommRingAdamsEnvelopeModPowLubinTate {ι : Type} (K : Ideal P[ι])
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (m : ℕ) : CommRing (adamsEnvelopeModPow M K v j m) :=
  inferInstanceAs (CommRing (adamsEnvelope M K ⧸
    Ideal.span {algebraMap S (adamsEnvelope M K) (M.divisionFactor v j.val ^ m)}))
instance instAlgebraModPowAdamsEnvelopeLubinTate {ι : Type} (K : Ideal P[ι])
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (m : ℕ) :
    Algebra (S ⧸ Ideal.span {M.divisionFactor v j.val ^ m}) (adamsEnvelopeModPow M K v j m) :=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_comap.mpr (Ideal.subset_span (Set.mem_singleton _)))))

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. For `t = d_{v,j}` (`j : ℕ+`) and `m ≥ 1`,
`Ê /ᴸ t^m ≃ E / t^m` via `E → Ê`. -/
theorem factorialCompletion_derivedMod_divisionFactor_pow {R ι : Type} [CommRing R]
    [Algebra (𝓞 H) R] [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u))
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (m : ℕ) (hm : 1 ≤ m) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let t := M.divisionFactor v j.val
    let q := Ideal.Quotient.mk (Ideal.span {t ^ m})
    IsIso ((derivedBaseChangeFunctor q).map
        (single₀[S].map (ModuleCat.ofHom (toFactorialCompletion M K hh).toLinearMap))) ∧
      Nonempty ((derivedBaseChangeFunctor q).obj
          (single₀[S].obj (ModuleCat.of S (factorialCompletion M K hh))) ≅
        single₀[S ⧸ Ideal.span {t ^ m}].obj
          (ModuleCat.of (S ⧸ Ideal.span {t ^ m}) (adamsEnvelopeModPow M K v j m))) := by sorry

/-- Paper: Complete Lemma III.4.2.1.2, p. 311. `(w, h)`-adic completion agrees on `E` and `Ê`,
and `E → Ê` induces an isomorphism on derived reductions modulo `(w, h)^m` (`m ≥ 1`).
The proof on p. 312 uses the ideals `(w^m, h^m)`. The derived comparison at `(w,h)^m` uses
further derived base change along the quotient map, since `(w^m,h^m) ⊆ (w,h)^m`. -/
theorem factorialCompletion_adicCompletion_wh {R ι : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Finite ι] (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (w : HeightOneSpectrum (𝓞 H)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let f : adamsEnvelope M K →ₗ[S] factorialCompletion M K hh :=
      (toFactorialCompletion M K hh).toLinearMap
    Function.Bijective (AdicCompletion.map (idealWH w) f) ∧
      ∀ m : ℕ, 1 ≤ m → IsIso
        ((derivedBaseChangeFunctor (Ideal.Quotient.mk (idealWH w ^ m))).map
          (single₀[S].map (ModuleCat.ofHom f))) := by sorry

end DerivedReductionStatements

/-! #### Functoriality of Adams envelopes and completions under variable reindexing -/

section RenameFunctoriality

section RenameDenominatorHelpers

private theorem rename_primeDenoms_le {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) :
    primeDenoms M v ι ≤ (primeDenoms M v κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.rename φ (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈
    primeDenoms M v κ
  rw [MvPolynomial.rename_C]
  exact Submonoid.subset_closure ⟨j, rfl⟩

end RenameDenominatorHelpers

private theorem rename_allDenoms_le {ι κ : Type} (φ : ι → κ) :
    allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply iSup_le
  intro v p hp
  exact le_iSup (fun u ↦ primeDenoms M u κ) v (rename_primeDenoms_le M φ v hp)
private theorem rename_adamsEnvelope_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) x.val ∈ adamsEnvelope M L := by sorry
private theorem adamsEnvelopeMap_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (s : S) :
    (⟨IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) (algebraMap S (adamsEnvelope M K) s).val,
      rename_adamsEnvelope_mem M φ hKL _⟩ : adamsEnvelope M L) =
      algebraMap S (adamsEnvelope M L) s := by
  apply Subtype.ext
  change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
      (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C s)) =
    algebraMap P[κ] (Localization (allDenoms M κ)) (MvPolynomial.C s)
  rw [IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C]
private def adamsEnvelopeMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    adamsEnvelope M K →ₐ[S] adamsEnvelope M L where
  toFun x := ⟨_, rename_adamsEnvelope_mem M φ hKL x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' s := adamsEnvelopeMap_commutes M φ hKL s
section RenameOrderHelpers

private theorem adamsEnvelopeMap_algebraMap {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (p : P[ι]) :
    adamsEnvelopeMap M φ hKL (algebraMap P[ι] (adamsEnvelope M K) p) =
      algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p) := by
  apply Subtype.ext
  exact IsLocalization.map_eq _ p

private theorem adamsEnvelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  let li : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M K hh r)
  let lk : Localization (allDenoms M κ) →+* TensorProduct (𝓞 H) (P[κ] ⧸ L ^ r) H :=
    IsLocalization.lift (allDenoms_units_mod_pow M L hh' r)
  let ren : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
  have he : lk.comp ren = f.toRingHom.comp li := by
    apply IsLocalization.ringHom_ext (allDenoms M ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, li, lk, ren, IsLocalization.map_eq, IsLocalization.lift_eq]
    rfl
  intro x hx
  change li x.val = 0 at hx
  change (lk.comp ren) x.val = 0
  rw [he, RingHom.comp_apply, hx, map_zero]

end RenameOrderHelpers

private theorem adamsEnvelopeMap_hFactorial_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    (hFactorialSystem M K hh).level r ≤
      ((hFactorialSystem M L hh').level r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  rw [hFactorialSystem_level, hFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    hFactorialFiltration, hFactorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (adamsEnvelopeMap_order_le M φ hh hh' hKL r))
private theorem factorialCompletionRename_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (s : S) :
    (hFactorialSystem M K hh).map (hFactorialSystem M L hh')
        (adamsEnvelopeMap M φ hKL).toRingHom id monotone_id
        (adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL)
        (algebraMap S (factorialCompletion M K hh) s) =
      algebraMap S (factorialCompletion M L hh') s := by
  rw [factorialCompletion_algebraMap, factorialCompletion_algebraMap, Masullo.System.map_of,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 310–312. Induced `S`-algebra map `Ê(P, K) → Ê(P', L)`
from a variable reindexing `φ : ι → κ` carrying `K` into `L`. -/
def factorialCompletionRename {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    factorialCompletion M K hh →ₐ[S] factorialCompletion M L hh' where
  __ := (hFactorialSystem M K hh).map (hFactorialSystem M L hh')
    (adamsEnvelopeMap M φ hKL).toRingHom id monotone_id
    (adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL)
  commutes' s := factorialCompletionRename_commutes M φ hh hh' hKL s

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 310–312. On polynomials,
`factorialCompletionRename` acts by `MvPolynomial.rename φ`. -/
theorem factorialCompletionRename_toFactorialCompletion {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (p : P[ι]) :
    factorialCompletionRename M φ hh hh' hKL
        (toFactorialCompletion M K hh (algebraMap P[ι] (adamsEnvelope M K) p)) =
      toFactorialCompletion M L hh'
        (algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p)) := by
  rw [toFactorialCompletion_apply, toFactorialCompletion_apply]
  change (hFactorialSystem M K hh).map (hFactorialSystem M L hh')
      (adamsEnvelopeMap M φ hKL).toRingHom id monotone_id
      (adamsEnvelopeMap_hFactorial_le M φ hh hh' hKL) ((hFactorialSystem M K hh).of _) = _
  rw [Masullo.System.map_of, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, adamsEnvelopeMap_algebraMap]

section RenameFunctorHelpers

private theorem system_map_id_apply {A : Type*} [CommRing A] (D : Masullo.System A)
    (f : A →+* A) (hf : ∀ a, f a = a) (h : ∀ n, D.level n ≤ (D.level n).comap f)
    (x : D.limit) : D.map D f id monotone_id h x = x := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (D.level n) f (h n) (x.val n) = x.val n
  rw [← ha, Ideal.quotientMap_mk, hf]

private theorem system_map_comp_apply {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (D : Masullo.System A) (E : Masullo.System B) (G : Masullo.System C)
    (f : A →+* B) (g : B →+* C) (f' : A →+* C) (hf : ∀ a, f' a = g (f a))
    (hDE : ∀ n, D.level n ≤ (E.level n).comap f)
    (hEG : ∀ n, E.level n ≤ (G.level n).comap g)
    (hDG : ∀ n, D.level n ≤ (G.level n).comap f') (x : D.limit) :
    D.map G f' id monotone_id hDG x =
      E.map G g id monotone_id hEG (D.map E f id monotone_id hDE x) := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (G.level n) f' (hDG n) (x.val n) =
    Ideal.quotientMap (G.level n) g (hEG n) (Ideal.quotientMap (E.level n) f (hDE n) (x.val n))
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, hf]

private theorem adamsEnvelopeMap_id_apply {ι : Type} {K : Ideal P[ι]}
    (hKL : K.map (MvPolynomial.rename id).toRingHom ≤ K) (x : adamsEnvelope M K) :
    adamsEnvelopeMap M id hKL x = x := by
  apply Subtype.ext
  change IsLocalization.map (Localization (allDenoms M ι)) (MvPolynomial.rename (id : ι → ι)).toRingHom
    (rename_allDenoms_le M (id : ι → ι)) x.val = _
  have he : IsLocalization.map (Localization (allDenoms M ι)) (MvPolynomial.rename (id : ι → ι)).toRingHom
      (rename_allDenoms_le M (id : ι → ι)) = RingHom.id (Localization (allDenoms M ι)) := by
    apply IsLocalization.map_unique
    intro p
    simp only [RingHom.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_id_apply]
  rw [he, RingHom.id_apply]

private theorem adamsEnvelopeMap_comp_apply {ι κ μ : Type} {K : Ideal P[ι]} {L : Ideal P[κ]}
    {N : Ideal P[μ]} (φ : ι → κ) (ψ : κ → μ)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLN : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (hKN : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) (x : adamsEnvelope M K) :
    adamsEnvelopeMap M (ψ ∘ φ) hKN x = adamsEnvelopeMap M ψ hLN (adamsEnvelopeMap M φ hKL x) := by
  apply Subtype.ext
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
  let q : Localization (allDenoms M κ) →+* Localization (allDenoms M μ) :=
    IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename ψ).toRingHom
      (rename_allDenoms_le M ψ)
  change IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename (ψ ∘ φ)).toRingHom
    (rename_allDenoms_le M (ψ ∘ φ)) x.val = (q.comp f) x.val
  apply RingHom.congr_fun
  apply IsLocalization.map_unique
  intro p
  simp only [RingHom.comp_apply, f, q, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.rename_rename]

end RenameFunctorHelpers

/-- Functoriality of `factorialCompletionRename` on the identity reindexing. -/
theorem factorialCompletionRename_id {ι : Type} {K : Ideal P[ι]}
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hKL : K.map (MvPolynomial.rename id).toRingHom ≤ K) :
    factorialCompletionRename M id hh hh hKL = AlgHom.id S (factorialCompletion M K hh) := by
  apply AlgHom.ext
  intro x
  exact system_map_id_apply (hFactorialSystem M K hh) _
    (adamsEnvelopeMap_id_apply M hKL) _ x

/-- Functoriality of `factorialCompletionRename` on composite reindexings. -/
theorem factorialCompletionRename_comp {ι κ μ : Type} {K : Ideal P[ι]} {L : Ideal P[κ]}
    {N : Ideal P[μ]} (φ : ι → κ) (ψ : κ → μ) (hhK : MvPolynomial.C PowerSeries.X ∈ K)
    (hhL : MvPolynomial.C PowerSeries.X ∈ L) (hhN : MvPolynomial.C PowerSeries.X ∈ N)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLN : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (hKN : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) :
    factorialCompletionRename M (ψ ∘ φ) hhK hhN hKN =
      (factorialCompletionRename M ψ hhL hhN hLN).comp
        (factorialCompletionRename M φ hhK hhL hKL) := by
  apply AlgHom.ext
  intro x
  exact system_map_comp_apply (hFactorialSystem M K hhK) (hFactorialSystem M L hhL)
    (hFactorialSystem M N hhN) _ _ _ (adamsEnvelopeMap_comp_apply M φ ψ hKL hLN hKN) _ _ _ x

private theorem specialFibreEnvelopeMap_kills_h {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K)
    (hx : x ∈ Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) :
    ((toSpecialFibreEnvelope M L).comp (adamsEnvelopeMap M φ hKL).toRingHom) x = 0 := by
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  have hz : toSpecialFibreEnvelope M L (algebraMap S (adamsEnvelope M L) PowerSeries.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_mul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, hz, zero_mul]
private theorem specialFibreEnvelopeMap_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (b : 𝓞 H) :
    Ideal.Quotient.lift (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
        ((toSpecialFibreEnvelope M L).comp (adamsEnvelopeMap M φ hKL).toRingHom)
        (specialFibreEnvelopeMap_kills_h M φ hKL) (algebraMap (𝓞 H) (specialFibreEnvelope M K) b) =
      algebraMap (𝓞 H) (specialFibreEnvelope M L) b := by
  let B := 𝓞 H
  let f := adamsEnvelopeMap M φ hKL
  change toSpecialFibreEnvelope M L (f (algebraMap B (adamsEnvelope M K) b)) =
    toSpecialFibreEnvelope M L (algebraMap B (adamsEnvelope M L) b)
  rw [IsScalarTower.algebraMap_apply B S (adamsEnvelope M K),
    IsScalarTower.algebraMap_apply B S (adamsEnvelope M L), AlgHom.commutes]
private def specialFibreEnvelopeMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    specialFibreEnvelope M K →ₐ[𝓞 H] specialFibreEnvelope M L where
  __ := Ideal.Quotient.lift (Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X})
    ((toSpecialFibreEnvelope M L).comp (adamsEnvelopeMap M φ hKL).toRingHom)
    (specialFibreEnvelopeMap_kills_h M φ hKL)
  commutes' b := specialFibreEnvelopeMap_commutes M φ hKL b
section RenameSpecialOrderHelpers

private theorem specialFibreEnvelopeMap_toSpecialFibreEnvelope {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (x : adamsEnvelope M K) :
    specialFibreEnvelopeMap M φ hKL (toSpecialFibreEnvelope M K x) =
      toSpecialFibreEnvelope M L (adamsEnvelopeMap M φ hKL x) := rfl

private theorem specialFibreEnvelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (r : ℕ) :
    specialOrderIdeal M K r ≤ (specialOrderIdeal M L r).comap
      (specialFibreEnvelopeMap M φ hKL).toRingHom := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  let I : Ideal P[ι] := Ideal.span {(MvPolynomial.C PowerSeries.X : P[ι])}
  let J : Ideal P[κ] := Ideal.span {(MvPolynomial.C PowerSeries.X : P[κ])}
  have hIJ : I ≤ J.comap a.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change MvPolynomial.rename φ (MvPolynomial.C PowerSeries.X) ∈ J
    rw [MvPolynomial.rename_C]
    exact Ideal.mem_span_singleton_self _
  let q : specialFibrePoly H ι →ₐ[𝓞 H] specialFibrePoly H κ := Ideal.quotientMapₐ J a hIJ
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  let li : Localization (allDenoms M ι) →+* TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
    IsLocalization.lift (allDenoms_units_specialRat M ι)
  let lk : Localization (allDenoms M κ) →+* TensorProduct (𝓞 H) (specialFibrePoly H κ) H :=
    IsLocalization.lift (allDenoms_units_specialRat M κ)
  let ren : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
  have he : lk.comp ren = f.toRingHom.comp li := by
    apply IsLocalization.ringHom_ext (allDenoms M ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, li, lk, ren, IsLocalization.map_eq, IsLocalization.lift_eq]
    rfl
  have hq : q.toRingHom.comp (toSpecialFibrePoly H ι) =
      (toSpecialFibrePoly H κ).comp (MvPolynomial.rename φ).toRingHom :=
    RingHom.ext (fun _ ↦ rfl)
  have hK : (specialFibreIdeal K).map q.toRingHom ≤ specialFibreIdeal L := by
    rw [specialFibreIdeal, specialFibreIdeal, Ideal.map_map, hq, ← Ideal.map_map]
    exact Ideal.map_mono hKL
  have hK' : (specialFibreIdeal K ^ r).map q.toRingHom ≤ specialFibreIdeal L ^ r := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hK r
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span
    {algebraMap S (adamsEnvelope M K) PowerSeries.X}) x
  let lι : specialFibrePoly H ι →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H ι) H :=
    Algebra.TensorProduct.includeLeft
  let lκ : specialFibrePoly H κ →ₐ[𝓞 H] TensorProduct (𝓞 H) (specialFibrePoly H κ) H :=
    Algebra.TensorProduct.includeLeft
  change li y.val ∈ (specialFibreIdeal K ^ r).map lι.toRingHom at hx
  change (lk.comp ren) y.val ∈ (specialFibreIdeal L ^ r).map lκ.toRingHom
  rw [he, RingHom.comp_apply]
  have hf : f.toRingHom.comp lι.toRingHom = lκ.toRingHom.comp q.toRingHom := by
    exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeLeft q (AlgHom.id (𝓞 H) H))
  have hmap : ((specialFibreIdeal K ^ r).map lι.toRingHom).map f.toRingHom ≤
      (specialFibreIdeal L ^ r).map lκ.toRingHom := by
    rw [Ideal.map_map, hf, ← Ideal.map_map]
    exact Ideal.map_mono hK'
  exact hmap (Ideal.mem_map_of_mem f.toRingHom hx)

end RenameSpecialOrderHelpers

private theorem specialFibreEnvelopeMap_level_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    (specialFactorialSystem M K).level r ≤
      ((specialFactorialSystem M L).level r).comap (specialFibreEnvelopeMap M φ hKL).toRingHom := by
  rw [specialFactorialSystem_level, specialFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (specialFibreEnvelopeMap_order_le M φ hKL r))
private theorem specialFactorialCompletionRename_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (b : 𝓞 H) :
    (specialFactorialSystem M K).map (specialFactorialSystem M L)
        (specialFibreEnvelopeMap M φ hKL).toRingHom id monotone_id
        (specialFibreEnvelopeMap_level_le M φ hKL)
        (algebraMap (𝓞 H) (specialFactorialCompletion M K) b) =
      algebraMap (𝓞 H) (specialFactorialCompletion M L) b := by
  rw [specialFactorialCompletion_algebraMap, specialFactorialCompletion_algebraMap,
    Masullo.System.map_of, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 311–312. Induced `B`-algebra map on special-fibre
factorial completions from a variable reindexing `φ : ι → κ` carrying `K` into `L`. -/
def specialFactorialCompletionRename {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    specialFactorialCompletion M K →ₐ[𝓞 H] specialFactorialCompletion M L where
  __ := (specialFactorialSystem M K).map (specialFactorialSystem M L)
    (specialFibreEnvelopeMap M φ hKL).toRingHom id monotone_id
    (specialFibreEnvelopeMap_level_le M φ hKL)
  commutes' b := specialFactorialCompletionRename_commutes M φ hKL b

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 311–312. On polynomials,
`specialFactorialCompletionRename` acts by `MvPolynomial.rename φ`. -/
theorem specialFactorialCompletionRename_toSpecialFactorialCompletion {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (p : P[ι]) :
    specialFactorialCompletionRename M φ hKL
        (toSpecialFactorialCompletion M K
          (toSpecialFibreEnvelope M K (algebraMap P[ι] (adamsEnvelope M K) p))) =
      toSpecialFactorialCompletion M L
        (toSpecialFibreEnvelope M L
          (algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p))) := by
  rw [toSpecialFactorialCompletion_apply, toSpecialFactorialCompletion_apply]
  change (specialFactorialSystem M K).map (specialFactorialSystem M L)
      (specialFibreEnvelopeMap M φ hKL).toRingHom id monotone_id
      (specialFibreEnvelopeMap_level_le M φ hKL) ((specialFactorialSystem M K).of _) = _
  rw [Masullo.System.map_of, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, specialFibreEnvelopeMap_toSpecialFibreEnvelope,
    adamsEnvelopeMap_algebraMap]

/-- Functoriality of `specialFactorialCompletionRename` on the identity reindexing. -/
theorem specialFactorialCompletionRename_id {ι : Type} {K : Ideal P[ι]}
    (hKL : K.map (MvPolynomial.rename id).toRingHom ≤ K) :
    specialFactorialCompletionRename M id hKL = AlgHom.id (𝓞 H) (specialFactorialCompletion M K) := by
  apply AlgHom.ext
  intro x
  apply system_map_id_apply
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) y
  change specialFibreEnvelopeMap M id hKL (toSpecialFibreEnvelope M K a) =
    toSpecialFibreEnvelope M K a
  rw [specialFibreEnvelopeMap_toSpecialFibreEnvelope, adamsEnvelopeMap_id_apply]

/-- Functoriality of `specialFactorialCompletionRename` on composite reindexings. -/
theorem specialFactorialCompletionRename_comp {ι κ μ : Type} {K : Ideal P[ι]} {L : Ideal P[κ]}
    {N : Ideal P[μ]} (φ : ι → κ) (ψ : κ → μ)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLN : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (hKN : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N) :
    specialFactorialCompletionRename M (ψ ∘ φ) hKN =
      (specialFactorialCompletionRename M ψ hLN).comp
        (specialFactorialCompletionRename M φ hKL) := by
  apply AlgHom.ext
  intro x
  apply system_map_comp_apply
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {algebraMap S (adamsEnvelope M K) PowerSeries.X}) y
  change specialFibreEnvelopeMap M (ψ ∘ φ) hKN (toSpecialFibreEnvelope M K a) =
    specialFibreEnvelopeMap M ψ hLN (specialFibreEnvelopeMap M φ hKL (toSpecialFibreEnvelope M K a))
  rw [specialFibreEnvelopeMap_toSpecialFibreEnvelope, specialFibreEnvelopeMap_toSpecialFibreEnvelope,
    specialFibreEnvelopeMap_toSpecialFibreEnvelope, adamsEnvelopeMap_comp_apply]

end RenameFunctoriality

end FactorialFiltration

end Masullo.ADIII
