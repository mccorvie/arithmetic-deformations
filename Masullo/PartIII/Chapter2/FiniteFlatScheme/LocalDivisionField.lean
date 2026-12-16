module

public import Masullo.PartIII.Chapter2.GaloisRealization.OrbitFields
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §8.1, pp. 28–29 (TeX lines 2729–2833), first part. The local fields and the
two parts of the level (Definition 8.1, (8.1.1)) and the local division field and its
Lubin–Tate reciprocity (Definition 8.2, (8.1.2)–(8.1.3)). The complementary division labels,
the sign torsor and the unramified factors (Definition 8.3, Lemma 8.4) and §§8.2–8.3 are in
Sec8b; the integral orders of §8.4 are in Sec8.

The literature input of (8.1.3) is isolated on an abstract local interface
(`RelativeLubinTateDatum`, `relativeLubinTate_reciprocity`) that mentions none of the global
objects `Ground`, `CoherentGenerators`, `IntegralModel` or `normParameter`; the statements
about the division field of an integral model (`localDivisionField_isAbelianGalois`, …) are
project theorems, to be derived from it through the local formal module of Sec1 and the norm
parameter of Sec2a.

Encoding.
* K = F_v and L = H_w are `v.adicCompletion F` and `w.adicCompletion H`; their integers are
  the adic completion integers, and the inclusion of integers is the continuous map
  `LocalGround.intMap`. An `Algebra K L` is compatible when it extends that map
  (`IsCompatibleCompletion`).
* An algebraic closure L̄ of L is a field Ω with `[Algebra L Ω] [IsAlgClosure L Ω]`. The
  geometric generic points of G_w[𝔭^m] are the L-algebra maps L ⊗_{𝒪_L} D → Ω out of the
  division algebra D = 𝒪_L⟦X⟧/([𝔭^m]) of Definition 3.1 (as in Lemma 3.2). The scalar
  [a]P of a point is recorded by its coordinate, P evaluated at the series [a](X)
  (`IsScalarDivisionPoint`).
* Local class field theory is not in Mathlib. The local reciprocity map is the interface
  `IsLocalArtinMap`: a choice rec(x) ∈ Gal(Ω/K) of lifts, multiplicative on every finite
  abelian subextension, killing the norms from each such subextension on it, and acting on
  the residue field as arithmetic Frobenius at each uniformizer. These conditions determine
  rec on every finite abelian extension (`IsLocalArtinMap.eq_on_abelian`). The residue
  action is read on the integral closure of 𝒪_K in Ω through its non-units
  (`IsLocalNonunit`), since that closure is local.
* Functoriality of local reciprocity under norms (rec_L(x) = rec_K(N_{L/K} x) on abelian
  extensions of K) is the separate standard result `IsLocalArtinMap.norm_functorial`, since
  `IsLocalArtinMap` concerns one field at a time. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

section Sec8aHelpers

open HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

/-- The valuation of a global integer in the completion is its integral valuation. -/
private theorem sec8a_valued_coe (x : 𝓞 K) :
    Valued.v (algebraMap K (u.adicCompletion K) (x : K)) = u.intValuation x := by
  change Valued.v (↑((x : 𝓞 K) : K) : u.adicCompletion K) = _
  rw [valuedAdicCompletion_eq_valuation', show ((x : K)) = algebraMap (𝓞 K) K x from rfl,
    valuation_of_algebraMap]

/-- The same for the image in the completed integers. -/
private theorem sec8a_valued_int (x : 𝓞 K) :
    Valued.v ((algebraMap (𝓞 K) (u.adicCompletionIntegers K) x : u.adicCompletionIntegers K) :
      u.adicCompletion K) = u.intValuation x :=
  sec8a_valued_coe u x

/-- An element of normalized valuation one generates the maximal ideal of the completed
integers. -/
private theorem sec8a_maximalIdeal_eq_span {d : u.adicCompletionIntegers K}
    (hval : Valued.v (d : u.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.maximalIdeal (u.adicCompletionIntegers K) = Ideal.span {d} := by
  have hd : (d : u.adicCompletion K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : ¬ IsUnit x := (IsLocalRing.notMem_maximalIdeal (x := x)).not.mp (not_not_intro hx)
    have hle : Valued.v (x : u.adicCompletion K) ≤ 1 := x.property
    have hlt : Valued.v (x : u.adicCompletion K) < 1 :=
      lt_of_le_of_ne hle (adicCompletionIntegers.isUnit_iff_valued_eq_one.not.mp hx')
    have hdiv : (x : u.adicCompletion K) / (d : u.adicCompletion K) ∈
        u.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers, map_div₀, div_le_one₀, hval]
      · rcases eq_or_ne (Valued.v (x : u.adicCompletion K)) 0 with h | h
        · rw [h]
          exact zero_le
        · rw [← WithZero.exp_log h, WithZero.exp_lt_one_iff] at hlt
          rw [← WithZero.exp_log h, WithZero.exp_le_exp]
          omega
      · rw [hval]
        exact WithZero.exp_pos
    exact Ideal.mem_span_singleton'.mpr ⟨⟨_, hdiv⟩, Subtype.ext (div_mul_cancel₀ _ hd)⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Classical.not_not.mp
    apply (IsLocalRing.notMem_maximalIdeal (x := d)).not.mpr
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, hval]
    exact ((WithZero.exp_lt_one_iff).mpr (by decide : (-1 : ℤ) < 0)).ne

end Sec8aHelpers

section Sec8aLocalHelpers

open HeightOneSpectrum

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- A global uniformizer at v stays a uniformizer at w under the inclusion of integers
(L/K is unramified). -/
private theorem sec8a_intMap_uniformizer (s : LocalGround g v w) :
    ∃ ϖ : 𝓞 F,
      Valued.v ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ :
        v.adicCompletionIntegers F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ) ∧
      Valued.v ((s.intMap (algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ) :
        w.adicCompletionIntegers H) : w.adicCompletion H) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  refine ⟨ϖ, ?_, ?_⟩
  · rw [sec8a_valued_int v ϖ, hϖ]
  · have hc := sec8a_valued_int w (algebraMap (𝓞 F) (𝓞 H) ϖ)
    have h : v.intValuation ϖ = w.intValuation (algebraMap (𝓞 F) (𝓞 H) ϖ) := by
      let := s.liesOver
      let := g.unramified w
      have h := intValuation_liesOver v w ϖ
      rwa [Ideal.ramificationIdx_eq_one, pow_one] at h
    rw [s.intMap_extends, hc, ← h, hϖ]

end Sec8aLocalHelpers

section Sec8aCompletionGalois

/-! The Galois group of the completed extension H_w/F_v, read on H: the argument of
Lemma 2.3 (Sec2a), here used for the degree. -/

open IsDedekindDomain.HeightOneSpectrum
open scoped Valued Pointwise

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [IsScalarTower F (v.adicCompletion F) (w.adicCompletion H)]
  [ContinuousSMul (v.adicCompletion F) (w.adicCompletion H)]

local notation "K" => v.adicCompletion F
local notation "E" => w.adicCompletion H

/-- The roots of a global splitting polynomial generate a closed subspace containing
the dense image of `H` in its completion. -/
private theorem sec8a_local_galois [IsGalois F H] : IsGalois K E := by
  obtain ⟨p, hp, hsplit⟩ := IsGalois.is_separable_splitting_field F H
  suffices (p.map (algebraMap F K)).IsSplittingField K E from
    IsGalois.of_separable_splitting_field (p := p.map (algebraMap F K)) hp.map
  constructor
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Polynomial.Splits.of_algHom hsplit.splits' (IsScalarTower.toAlgHom F H E)
  · rw [Polynomial.rootSet_map]
    let A := Algebra.adjoin K (p.rootSet E)
    have hrange : (IsScalarTower.toAlgHom F H E).range ≤ A.restrictScalars F := by
      rw [← Polynomial.IsSplittingField.adjoin_rootSet_eq_range H p]
      exact Algebra.adjoin_le Algebra.subset_adjoin
    apply top_unique
    intro x _
    have hc : IsClosed (A : Set E) := A.toSubmodule.isClosed_of_finiteDimensional
    exact closure_minimal (show Set.range (algebraMap H E) ⊆ A from hrange) hc
      (w.denseRange_algebraMap H x)

private def sec8a_completionRestriction [Normal F H] : Gal(E/K) →* Gal(H/F) :=
  (AlgEquiv.restrictNormalHom H).comp (AlgEquiv.restrictScalarsHom F)

private theorem sec8a_completionRestriction_apply [Normal F H] (φ : Gal(E/K)) (x : H) :
    algebraMap H E (sec8a_completionRestriction (v := v) φ x) = φ (algebraMap H E x) :=
  (φ.restrictScalars F).restrictNormal_commutes H x

private theorem sec8a_completionRestriction_injective [Normal F H] :
    Function.Injective (sec8a_completionRestriction (v := v) (w := w)) := by
  intro φ ψ h
  apply AlgEquiv.ext
  apply congrFun
  apply (w.denseRange_algebraMap H).equalizer
    φ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    ψ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  funext x
  exact (sec8a_completionRestriction_apply φ x).symm.trans
    ((congrArg (fun σ : Gal(H/F) ↦ algebraMap H E (σ x)) h).trans
      (sec8a_completionRestriction_apply ψ x))

/-- An integral element lies in `w` precisely when its powers tend to zero in the completion. -/
private theorem sec8a_completionRestriction_mem [Normal F H] (φ : Gal(E/K)) :
    sec8a_completionRestriction (v := v) φ ∈ MulAction.stabilizer (Gal(H/F)) w.asIdeal := by
  let r := sec8a_completionRestriction (v := v) (w := w)
  have maps (ψ : Gal(E/K)) (x : 𝓞 H) (hx : x ∈ w.asIdeal) : r ψ • x ∈ w.asIdeal := by
    rw [← FinitePlace.norm_lt_one_iff_mem H] at hx ⊢
    rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hx ⊢
    have hc : Continuous ψ := ψ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have ht := (hc.tendsto 0).comp hx
    change Filter.Tendsto (fun n : ℕ ↦ (algebraMap H E (r ψ x)) ^ n) _ _
    rw [sec8a_completionRestriction_apply]
    simpa only [Function.comp_def, map_zero, map_pow, FinitePlace.embedding_apply,
      algebraMap_adicCompletion, Algebra.algebraMap_self, RingHom.id_apply,
      RingOfIntegers.coe_eq_algebraMap, Function.comp_apply] using ht
  change r φ • w.asIdeal = w.asIdeal
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  exact ⟨fun hx ↦ by simpa only [map_inv, smul_inv_smul] using maps φ _ hx,
    maps φ⁻¹ x⟩

/-- Every restriction stabilizes `w`, and the continuous lift of Frobenius supplies a
generator. -/
private theorem sec8a_completionRestriction_range {g : Ground F H} [Normal F H]
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (sec8a_completionRestriction (v := v) (w := w)).range =
      Subgroup.zpowers (g.sigma (primeIdeal v)) := by
  let := g.abelian
  let := g.unramified w
  have hf : IsArithFrobAt (𝓞 F) (g.sigma (primeIdeal v)) w.asIdeal := g.arithmetic v w hw
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rw [Ideal.zpowers_eq_stabilizer_of_isArithFrobAt w.asIdeal hf]
    rintro _ ⟨φ, rfl⟩
    exact sec8a_completionRestriction_mem φ
  · obtain ⟨s⟩ := localGround_nonempty g hw
    have hfix (a : K) : s.tau (algebraMap K E a) = algebraMap K E a := by
      have hc := continuous_algebraMap K E
      apply congrFun ((v.denseRange_algebraMap F).equalizer (s.tau_continuous.comp hc) hc ?_) a
      funext x
      simp only [Function.comp_apply, ← IsScalarTower.algebraMap_apply F K E,
        IsScalarTower.algebraMap_apply F H E, s.tau_extends, AlgEquiv.commutes]
    let φ : Gal(E/K) := { s.tau with
      map_smul' a b := by
        change s.tau (a • b) = a • s.tau b
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hfix] }
    refine ⟨φ, AlgEquiv.ext fun x ↦ (algebraMap H E).injective ?_⟩
    exact (sec8a_completionRestriction_apply φ x).trans (s.tau_extends x)

/-- [H_w : F_v] is the order of the Frobenius at v. -/
private theorem sec8a_completion_finrank {g : Ground F H} (hw : w.asIdeal.LiesOver v.asIdeal) :
    Module.finrank K E = orderOf (g.sigma (primeIdeal v)) := by
  let := g.abelian
  let : IsGalois K E := sec8a_local_galois
  have hinj : Function.Injective (sec8a_completionRestriction (v := v) (w := w)) :=
    sec8a_completionRestriction_injective
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv,
    sec8a_completionRestriction_range (g := g) hw, Nat.card_zpowers]

end Sec8aCompletionGalois

section LocalFields

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]

/-- Paper: Complete Definition III.2.6.1.1, (III.2.6.1.1), p. 272. The local degree f = ord_{Cl(F)}[𝔭] of the class
of the prime 𝔭 = 𝔭_v in the ideal class group of F. -/
@[expose] def localDegree (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  orderOf (ClassGroup.mk0 (primeIdeal v))

/-- Paper: Complete Definition III.2.6.1.1, p. 272. Through the Artin isomorphism of the ordinary Hilbert class
field, f is also the order of the arithmetic Frobenius σ_v ∈ Gal(H/F). -/
theorem localDegree_eq_orderOf_sigma (g : Ground F H) (v : HeightOneSpectrum (𝓞 F)) :
    localDegree v = orderOf (g.sigma (primeIdeal v)) :=
  (orderOf_injective g.artin.toMonoidHom g.artin.injective _).symm

/-- Paper: Complete Definition III.2.6.1.1, (III.2.6.1.1), p. 272. A prime dividing the finite level splits it as
I = 𝔭^m J with m ≥ 1 and (𝔭, J) = 1. -/
theorem exists_levelSplit (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal ∣ I.val) :
    ∃ (m : ℕ+) (J : (Ideal (𝓞 F))⁰), I = primeIdeal v ^ (m : ℕ) * J ∧ ¬ v.asIdeal ∣ J.val := by
  have hI : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  have hfin : FiniteMultiplicity v.asIdeal I.val := FiniteMultiplicity.of_prime_left v.prime hI
  obtain ⟨J, hJ, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hm : 0 < multiplicity v.asIdeal I.val := by
    rcases Nat.eq_zero_or_pos (multiplicity v.asIdeal I.val) with h0 | h0
    · rw [h0, pow_zero, one_mul] at hJ
      exact absurd (hJ ▸ hv) hnd
    · exact h0
  have hJ0 : J ≠ 0 := by
    rintro rfl
    exact hI (by rw [hJ, mul_zero])
  exact ⟨⟨_, hm⟩, ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩, Subtype.ext hJ, hnd⟩

variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H

/-- Paper: Complete Definition III.2.6.1.1, (III.2.6.1.1), p. 272. f = [L : K]: for every continuous inclusion
K = F_v → L = H_w extending F → H, the degree of L over K is the local degree f. -/
theorem localDegree_eq_finrank (s : LocalGround g v w) (ι : Kv →+* Lw) (hι : Continuous ι)
    (hext : ∀ x : F, ι (algebraMap F Kv x) = algebraMap H Lw (algebraMap F H x)) :
    letI := ι.toAlgebra
    Module.finrank Kv Lw = localDegree v := by
  let := ι.toAlgebra
  have : IsScalarTower F Kv Lw := .of_algebraMap_eq fun x ↦ (hext x).symm
  have := continuousSMul_of_algebraMap Kv Lw hι
  rw [localDegree_eq_orderOf_sigma g v]
  exact sec8a_completion_finrank s.liesOver

/-- Paper: Complete Definition III.2.6.1.1, p. 272. L/K is unramified: the maximal ideal of 𝒪_K generates the
maximal ideal of 𝒪_L. -/
theorem maximalIdeal_map_intMap (s : LocalGround g v w) :
    (IsLocalRing.maximalIdeal Ov).map s.intMap = IsLocalRing.maximalIdeal Rw := by
  obtain ⟨ϖ, hv, hw⟩ := sec8a_intMap_uniformizer s
  rw [sec8a_maximalIdeal_eq_span v hv, Ideal.map_span, Set.image_singleton,
    ← sec8a_maximalIdeal_eq_span w hw]

/-- Paper: Complete Definition III.2.6.1.1, p. 272. The normalized valuation of the descended norm parameter
ξ = ξ_v (whose ideal is 𝔭^f, Lemma 2.3) is v_K(ξ) = f. (That ξ is a unit at every prime
dividing J is `normParameter_residue_signs`, and N_{L/K} π_v = ξ is
`normParameter_localNorm`.) -/
theorem adicOrd_normParameter (c : CoherentGenerators g) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    adicOrd v (algebraMap F Kv (ξ : F)) = localDegree v := by
  obtain ⟨ξ', hξ', hspan⟩ := normParameter_descends c v
  have hξξ : ξ = ξ' := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (hξ.trans hξ'.symm)
  subst hξξ
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero] at hspan
    exact pow_ne_zero _ v.ne_bot hspan.symm
  rw [localDegree_eq_orderOf_sigma g v, adicOrd, sec8a_valued_coe v ξ,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hξ0, hspan,
    multiplicity_pow_self_of_prime v.prime, WithZero.log_exp, neg_neg]

variable (v w) in
/-- Paper: Complete Definition III.2.6.1.1 and §III.2.6.2, p. 272. An algebra structure K → L is compatible with
the local data when it extends the continuous inclusion of integers 𝒪_K → 𝒪_L of
`LocalGround`. -/
@[expose] def IsCompatibleCompletion (s : LocalGround g v w) [Algebra Kv Lw] : Prop :=
  ∀ a : Ov, algebraMap Kv Lw (a : Kv) = (s.intMap a : Lw)

/-- Paper: Complete Definition III.2.6.1.1, p. 272. Non-vacuity of `IsCompatibleCompletion`: the continuous
inclusion of integers extends to the completed fields. -/
theorem exists_isCompatibleCompletion (s : LocalGround g v w) :
    ∃ ι : Kv →+* Lw, letI := ι.toAlgebra; IsCompatibleCompletion v w s := by
  obtain ⟨ϖ, hv, hw⟩ := sec8a_intMap_uniformizer s
  have hirr : Irreducible (algebraMap (𝓞 F) Ov ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (sec8a_maximalIdeal_eq_span v hv)
  have hφ : ((w.adicCompletionIntegers H).subtype.comp s.intMap) (algebraMap (𝓞 F) Ov ϖ) ≠ 0 := by
    intro h0
    have h1 : Valued.v ((s.intMap (algebraMap (𝓞 F) Ov ϖ) : Rw) : Lw) = 0 := by
      rw [show ((s.intMap (algebraMap (𝓞 F) Ov ϖ) : Rw) : Lw) = 0 from h0, map_zero]
    rw [hw] at h1
    exact WithZero.exp_ne_zero h1
  have hinj : Function.Injective ((w.adicCompletionIntegers H).subtype.comp s.intMap : Ov →+* Lw) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 hirr
    obtain ⟨y, hy⟩ := hn.dvd
    have h := congrArg ((w.adicCompletionIntegers H).subtype.comp s.intMap) hy
    rw [map_pow, map_mul, hx, zero_mul] at h
    exact pow_ne_zero n hφ h
  refine ⟨IsFractionRing.lift hinj, ?_⟩
  intro a
  exact IsFractionRing.lift_algebraMap hinj a

end LocalFields

section DivisionField

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

/-- Paper: Complete Definition III.2.6.1.2, (III.2.6.1.2), p. 273. The coordinate P(X) ∈ L̄ of a geometric generic
point P of the local division group G_w[𝔭^m]. -/
@[expose] def divisionPointCoord (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Ω :=
  P (1 ⊗ₜ Ideal.Quotient.mk _ PowerSeries.X)

/-- Paper: Complete Definition III.2.6.1.2, (III.2.6.1.2), p. 273. The local division field
T_m = L(G_w[𝔭^m](L̄)), generated over L by the coordinates of all geometric points. -/
@[expose] def localDivisionField : IntermediateField Lw Ω :=
  IntermediateField.adjoin Lw (Set.range (divisionPointCoord M s m Ω))

/-- Paper: Complete Definition III.2.6.1.2, (III.2.6.1.2), p. 273. T_m is generated by the point coordinates. -/
theorem localDivisionField_def :
    localDivisionField M s m Ω = IntermediateField.adjoin Lw (Set.range (divisionPointCoord M s m Ω)) :=
  rfl

/-- Paper: Complete Definition III.2.6.1.2, p. 273. The A-module structure of the geometric points: Q = [a]P,
recorded by the coordinate Q(X) = [a](P(X)), that is P evaluated at the series [a](X) of the
formal module. -/
@[expose] def IsScalarDivisionPoint (a : 𝓞 F) (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) : Prop :=
  divisionPointCoord M s m Ω Q =
    P (1 ⊗ₜ Ideal.Quotient.mk _ ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)))

/-- Paper: Complete Definition III.2.6.1.2, p. 273. Characterization of Q = [a]P on coordinates. -/
theorem isScalarDivisionPoint_iff (a : 𝓞 F) (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    IsScalarDivisionPoint M s m Ω a P Q ↔ divisionPointCoord M s m Ω Q =
      P (1 ⊗ₜ Ideal.Quotient.mk _ ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw))) :=
  Iff.rfl

/-- A geometric point is determined by its coordinate: by Weierstrass preparation the
division algebra is generated over 𝒪_L by the parameter. -/
private theorem sec8a_divisionPoint_ext (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω)
    (h : divisionPointCoord M s m Ω P = divisionPointCoord M s m Ω Q) : P = Q := by
  have hn : (M.divisionSeries s m).map (IsLocalRing.residue Rw) ≠ 0 := by
    rw [M.divisionSeries_reduction s m]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨W, U, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  let e : (Polynomial Rw ⧸ Ideal.span {W}) ≃ₐ[Rw] D := hW.algEquivQuotient
  have he : e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
      Ideal.Quotient.mk (M.divisionIdeal s m) PowerSeries.X := by
    change hW.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X) =
      Ideal.Quotient.mk (Ideal.span {M.divisionSeries s m}) PowerSeries.X
    rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X,
      Ideal.quotientEquivAlgOfEq_mk]
  have hC : ∀ a : Rw, P (1 ⊗ₜ[Rw] (algebraMap Rw D a)) = Q (1 ⊗ₜ[Rw] (algebraMap Rw D a)) := by
    intro a
    have h1 : (1 : Lw) ⊗ₜ[Rw] (algebraMap Rw D a) = algebraMap Lw (Lw ⊗[Rw] D) (a : Lw) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    rw [h1, AlgHom.commutes, AlgHom.commutes]
  have hmul : ∀ d d' : D, P (1 ⊗ₜ[Rw] d) = Q (1 ⊗ₜ[Rw] d) → P (1 ⊗ₜ[Rw] d') = Q (1 ⊗ₜ[Rw] d') →
      P (1 ⊗ₜ[Rw] (d * d')) = Q (1 ⊗ₜ[Rw] (d * d')) := by
    intro d d' hd hd'
    have h1 : (1 : Lw) ⊗ₜ[Rw] (d * d') = (1 ⊗ₜ[Rw] d) * (1 ⊗ₜ[Rw] d') := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [h1, map_mul, map_mul, hd, hd']
  have hX : P (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X)) =
      Q (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) Polynomial.X)) := by
    rw [he]
    exact h
  have key : ∀ f : Polynomial Rw, P (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f)) =
      Q (1 ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f)) := by
    intro f
    induction f using Polynomial.induction_on with
    | C a =>
      have h1 : e (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C a)) = algebraMap Rw D a :=
        e.commutes a
      rw [h1]
      exact hC a
    | add f f' hf hf' =>
      rw [map_add, map_add, TensorProduct.tmul_add, map_add, map_add, hf, hf']
    | monomial n a hna =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact hmul _ _ hna hX
  apply Algebra.TensorProduct.ext'
  intro l d
  obtain ⟨x, rfl⟩ := e.surjective d
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : l ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f) =
      l • ((1 : Lw) ⊗ₜ[Rw] e (Ideal.Quotient.mk (Ideal.span {W}) f)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, key f]

/-- Existence of [a]P: substitution of the series [a] preserves the division ideal, the
[ϖ^m]-torsion ideal of the completed formal module (Lemma 3.2). -/
private theorem sec8a_exists_scalarDivisionPoint (a : 𝓞 F) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    ∃ Q, IsScalarDivisionPoint M s m Ω a P Q := by
  obtain ⟨ϖ, hv, -⟩ := sec8a_intMap_uniformizer s
  have hπ : Irreducible (algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (sec8a_maximalIdeal_eq_span v hv)
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  have hsub : PowerSeries.HasSubst
      ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) := by
    rw [← hρ a]
    exact (ρ.act _).hasSubst
  have hle : M.divisionIdeal s m ≤
      (M.divisionIdeal s m).comap (PowerSeries.substAlgHom hsub) := by
    rw [hspan _ hπ, Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton,
      PowerSeries.coe_substAlgHom, ← hρ a, ← ρ.act_mul_toPowerSeries]
    exact ρ.act_dvd_act_of_dvd (Dvd.intro _ rfl)
  refine ⟨P.comp (Algebra.TensorProduct.map (AlgHom.id Lw Lw)
    (Ideal.quotientMapₐ (M.divisionIdeal s m) (PowerSeries.substAlgHom hsub) hle)), ?_⟩
  rw [isScalarDivisionPoint_iff, divisionPointCoord, AlgHom.comp_apply,
    Algebra.TensorProduct.map_tmul, Ideal.quotient_map_mkₐ, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsub]
  rfl

/-- Paper: Complete Definition III.2.6.1.2, p. 273. The scalar action on geometric points is well defined:
[a]P is a unique geometric point. -/
theorem existsUnique_isScalarDivisionPoint (a : 𝓞 F) (P : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    ∃! Q, IsScalarDivisionPoint M s m Ω a P Q := by
  obtain ⟨Q, hQ⟩ := sec8a_exists_scalarDivisionPoint M s m Ω a P
  exact ⟨Q, hQ, fun Q' hQ' ↦ sec8a_divisionPoint_ext M s m Ω Q' Q
    (((isScalarDivisionPoint_iff M s m Ω a P Q').mp hQ').trans
      ((isScalarDivisionPoint_iff M s m Ω a P Q).mp hQ).symm)⟩

/-- Paper: Complete Definition III.2.6.1.2, p. 273. [0]P is the origin, the point with coordinate 0. -/
theorem isScalarDivisionPoint_zero (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) :
    IsScalarDivisionPoint M s m Ω 0 P Q ↔ divisionPointCoord M s m Ω Q = 0 := by
  rw [isScalarDivisionPoint_iff, M.action.act_zero, map_zero, map_zero, TensorProduct.tmul_zero,
    map_zero]

section PrimitivePoint

local notation "Ov" => v.adicCompletionIntegers F
local notation "Pt" n => (Lw ⊗[Rw] (PowerSeries Rw ⧸ M.divisionIdeal s n)) →ₐ[Lw] Ω

private theorem sec8a_point_card [IsAlgClosure Lw Ω] :
    Nat.card (Pt m) = v.asIdeal.absNorm ^ (m : ℕ) := by
  let e := IsAlgClosure.equiv Lw Ω (AlgebraicClosure Lw)
  exact (Nat.card_congr (AlgEquiv.arrowCongr (AlgEquiv.refl : (Lw ⊗[Rw] D) ≃ₐ[Lw] _) e)).trans
    (M.divisionGeneric_card s m)

/-- One can take a global integer which is a uniformizer at v to cut out every level. -/
private theorem sec8a_global_span (ϖ : 𝓞 F) (hπ : Irreducible (algebraMap (𝓞 F) Ov ϖ)) :
    M.divisionIdeal s m =
      Ideal.span {(M.action.act (ϖ ^ (m : ℕ))).toPowerSeries.map (algebraMap (𝓞 H) Rw)} := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  rw [hspan _ hπ, ← map_pow, hρ]

variable [Algebra (w.adicCompletionIntegers H) Ω]
  [IsScalarTower (w.adicCompletionIntegers H) (w.adicCompletion H) Ω]

private def sec8a_point_eval (P : Pt m) : PowerSeries Rw →ₐ[Rw] Ω :=
  ((AlgHom.liftEquiv Rw Lw D Ω).symm P).comp (Ideal.Quotient.mkₐ Rw (M.divisionIdeal s m))

private theorem sec8a_point_eval_apply (P : Pt m) (f : PowerSeries Rw) :
    sec8a_point_eval M s m Ω P f = P (1 ⊗ₜ Ideal.Quotient.mk _ f) := by
  rw [sec8a_point_eval, AlgHom.comp_apply, AlgHom.liftEquiv_symm_apply,
    Ideal.Quotient.mkₐ_eq_mk]

/-- A point annihilating the ideal of level n gives a point there with the same coordinate. -/
private theorem sec8a_point_factor (P : Pt m) (n : ℕ+)
    (h : ∀ f ∈ M.divisionIdeal s n, sec8a_point_eval M s m Ω P f = 0) :
    ∃ Q : Pt n, divisionPointCoord M s n Ω Q = divisionPointCoord M s m Ω P := by
  let Q := Ideal.Quotient.liftₐ (M.divisionIdeal s n) (sec8a_point_eval M s m Ω P) h
  refine ⟨AlgHom.liftEquiv Rw Lw _ Ω Q, ?_⟩
  rw [divisionPointCoord, AlgHom.liftEquiv_tmul, one_smul]
  exact sec8a_point_eval_apply M s m Ω P PowerSeries.X

/-- There are more points at level m than can factor through level m − 1.
At level one the latter set consists just of the origin. -/
private theorem sec8a_primitive [IsAlgClosure Lw Ω] (ϖ : 𝓞 F)
    (hπ : Irreducible (algebraMap (𝓞 F) Ov ϖ)) :
    ∃ P : Pt m, sec8a_point_eval M s m Ω P
      ((M.action.act (ϖ ^ ((m : ℕ) - 1))).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ≠ 0 := by
  by_contra! h
  have hq := HeightOneSpectrum.one_lt_absNorm v
  have hlt : v.asIdeal.absNorm ^ ((m : ℕ) - 1) < Nat.card (Pt m) := by
    rw [sec8a_point_card]
    exact pow_lt_pow_right₀ hq (Nat.sub_lt m.pos Nat.one_pos)
  apply hlt.not_ge
  rcases Nat.eq_zero_or_pos ((m : ℕ) - 1) with h0 | hn
  · have hz (P : Pt m) : divisionPointCoord M s m Ω P = 0 := by
      have he := h P
      rw [h0, pow_zero, M.action.act_one, TauCeti.FormalGroupHom.id_toPowerSeries,
        PowerSeries.map_X, sec8a_point_eval_apply] at he
      exact he
    have hunit : Nat.card Unit = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_unit]
    rw [h0, pow_zero, ← hunit]
    exact Nat.card_le_card_of_injective (fun _ ↦ ()) fun P Q _ ↦
      sec8a_divisionPoint_ext M s m Ω P Q ((hz P).trans (hz Q).symm)
  · let n : ℕ+ := ⟨_, hn⟩
    have hf (P : Pt m) : ∃ Q : Pt n,
        divisionPointCoord M s n Ω Q = divisionPointCoord M s m Ω P := by
      apply sec8a_point_factor M s m Ω P n
      rw [sec8a_global_span M s n ϖ hπ]
      intro f hmem
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      rw [map_mul]
      exact mul_eq_zero_of_left (h P) _
    choose f hf using hf
    have hi : Function.Injective f := fun P Q he ↦ sec8a_divisionPoint_ext M s m Ω P Q
      ((hf P).symm.trans ((congrArg (divisionPointCoord M s n Ω) he).trans (hf Q)))
    have hpos : 0 < Nat.card (Pt n) := by
      rw [sec8a_point_card]
      exact pow_pos (lt_trans Nat.zero_lt_one hq) _
    have : Finite (Pt n) := (Nat.card_pos_iff.mp hpos).2
    exact (Nat.card_le_card_of_injective f hi).trans (sec8a_point_card M s n Ω).le

/-- The annihilator of a point outside level m − 1 is precisely the m-th prime power. -/
private theorem sec8a_annihilator (ϖ : 𝓞 F)
    (hπ : Irreducible (algebraMap (𝓞 F) Ov ϖ)) (P : Pt m)
    (hP : sec8a_point_eval M s m Ω P
      ((M.action.act (ϖ ^ ((m : ℕ) - 1))).toPowerSeries.map (algebraMap (𝓞 H) Rw)) ≠ 0)
    (a : 𝓞 F) :
    sec8a_point_eval M s m Ω P ((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)) = 0 ↔
      a ∈ v.asIdeal ^ (m : ℕ) := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s m
  have hd : a ∈ v.asIdeal ^ (m : ℕ) ↔
      algebraMap (𝓞 F) Ov ϖ ^ (m : ℕ) ∣ algebraMap (𝓞 F) Ov a := by
    have he : a ∈ v.asIdeal ^ (m : ℕ) ↔ algebraMap (𝓞 F) Ov a ∈
        IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
      rw [← HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers
        (K := F) (v := v) (m : ℕ)]
      rfl
    rw [he, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [← hρ, hd]
  constructor
  · intro ha
    by_contra hn
    have ha0 : algebraMap (𝓞 F) Ov a ≠ 0 := fun h ↦ hn (by rw [h]; exact dvd_zero _)
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hπ
    have hkm : k < (m : ℕ) :=
      lt_of_not_ge fun h ↦ hn ((pow_dvd_pow _ h).trans hk.symm.dvd)
    obtain ⟨u, hu⟩ := ρ.act_dvd_act_of_dvd
      (hk.dvd.trans (pow_dvd_pow _ (show k ≤ (m : ℕ) - 1 by omega)))
    apply hP
    rw [← hρ, map_pow, hu, map_mul, ha, zero_mul]
  · intro ha
    have hmem := Ideal.mem_span_singleton.mpr (ρ.act_dvd_act_of_dvd ha)
    rw [← hspan _ hπ] at hmem
    rw [sec8a_point_eval_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem,
      TensorProduct.tmul_zero, map_zero]

end PrimitivePoint

/-- Paper: Complete Definition III.2.6.1.2, p. 273. The geometric generic points of G_w[𝔭^m] form a free
rank-one A/𝔭^m-module: for some point P₀, every point is [a]P₀, and [a]P₀ = [b]P₀ exactly
when a ≡ b mod 𝔭^m. (Its order q_v^m is `IntegralModel.divisionGeneric_card`.)
Deviation: the module structure is recorded through the scalar action on a generator. -/
theorem divisionPoints_freeRankOne [IsAlgClosure Lw Ω] :
    ∃ P₀ : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, (∀ Q, ∃ a : 𝓞 F, IsScalarDivisionPoint M s m Ω a P₀ Q) ∧
      ∀ (a b : 𝓞 F) (Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω), IsScalarDivisionPoint M s m Ω a P₀ Q →
        (IsScalarDivisionPoint M s m Ω b P₀ Q ↔ a - b ∈ v.asIdeal ^ (m : ℕ)) := by
  let : Algebra Rw Ω := ((algebraMap Lw Ω).comp (algebraMap Rw Lw)).toAlgebra
  have : IsScalarTower Rw Lw Ω := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨ϖ, hv, -⟩ := sec8a_intMap_uniformizer s
  have hπ : Irreducible (algebraMap (𝓞 F) (v.adicCompletionIntegers F) ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (sec8a_maximalIdeal_eq_span v hv)
  obtain ⟨P, hP⟩ := sec8a_primitive M s m Ω ϖ hπ
  have heq (a b : 𝓞 F) (Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω) (ha : IsScalarDivisionPoint M s m Ω a P Q) :
      IsScalarDivisionPoint M s m Ω b P Q ↔ a - b ∈ v.asIdeal ^ (m : ℕ) := by
    obtain ⟨u, hu, hd⟩ := M.action.exists_act_sub_act_eq_mul a b
    have hunit := (hu.map (PowerSeries.map (algebraMap (𝓞 H) Rw))).map (sec8a_point_eval M s m Ω P)
    rw [isScalarDivisionPoint_iff, ← sec8a_point_eval_apply] at ha ⊢
    rw [ha, ← sub_eq_zero, ← map_sub, ← map_sub, hd, map_mul, map_mul, mul_eq_zero,
      or_iff_left hunit.ne_zero, sec8a_annihilator M s m Ω ϖ hπ P hP]
  refine ⟨P, ?_, heq⟩
  let lift (r : 𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) := (Ideal.Quotient.mk_surjective r).choose
  have hlift (r : 𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) : Ideal.Quotient.mk _ (lift r) = r :=
    (Ideal.Quotient.mk_surjective r).choose_spec
  choose f hf using fun r ↦ sec8a_exists_scalarDivisionPoint M s m Ω (lift r) P
  have hinj : Function.Injective f := by
    intro r t h
    rw [← hlift r, ← hlift t]
    exact Ideal.Quotient.eq.mpr ((heq _ _ _ (hf r)).mp (h.symm ▸ hf t))
  have hc := sec8a_point_card M s m Ω
  have hpos : 0 < Nat.card ((Lw ⊗[Rw] D) →ₐ[Lw] Ω) := by
    rw [hc]
    exact pow_pos (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)) _
  have := (Nat.card_pos_iff.mp hpos).2
  have hcard : Nat.card (𝓞 F ⧸ v.asIdeal ^ (m : ℕ)) = v.asIdeal.absNorm ^ (m : ℕ) := by
    rw [← Ideal.absNorm_eq_natCard, map_pow]
  intro Q
  obtain ⟨r, rfl⟩ := (hinj.bijective_of_nat_card_le (hc.trans hcard.symm).le).2 Q
  exact ⟨lift r, hf r⟩

end DivisionField

section LocalArtin

variable {F : Type uF} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

local notation "Kv" => v.adicCompletion F

/-- Paper: Complete §III.2.6.2. y ∈ Ω is integral over 𝒪_K. -/
@[expose] def IsLocalIntegral (y : Ω) : Prop :=
  ((algebraMap Kv Ω).comp (v.adicCompletionIntegers F).subtype).IsIntegralElem y

/-- Paper: Complete §III.2.6.2. y lies in the maximal ideal of the integral closure of 𝒪_K in Ω: it
is integral over 𝒪_K and has no inverse integral over 𝒪_K. -/
@[expose] def IsLocalNonunit (y : Ω) : Prop :=
  IsLocalIntegral v y ∧ ∀ t : Ω, t * y = 1 → ¬ IsLocalIntegral v t

/-- Paper: Complete §III.2.6.2. σ ∈ Gal(Ω/K) acts on the residue field of the integral closure of
𝒪_K as the n-th power of arithmetic Frobenius x ↦ x^q, q = #(𝒪_K/𝔭): for n ≥ 0,
σ(y) ≡ y^{q^n}, and for n < 0, y ≡ σ(y)^{q^{-n}}, modulo the maximal ideal. -/
@[expose] def IsResidueFrobeniusPower (σ : Ω ≃ₐ[Kv] Ω) (n : ℤ) : Prop :=
  ∀ y : Ω, IsLocalIntegral v y →
    IsLocalNonunit v (if 0 ≤ n then σ y - y ^ (v.asIdeal.absNorm ^ n.toNat)
      else y - σ y ^ (v.asIdeal.absNorm ^ (-n).toNat))

/-- Paper: Complete §III.2.6.2. Sanity check: the identity acts as the zeroth power of Frobenius. -/
theorem isResidueFrobeniusPower_one_zero : IsResidueFrobeniusPower v (1 : Ω ≃ₐ[Kv] Ω) 0 := by
  intro y _
  simp only [le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, pow_one, AlgEquiv.one_apply, sub_self]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact ⟨Polynomial.X, Polynomial.monic_X, by simp only [Polynomial.eval₂_X]⟩
  · simp only [mul_zero, zero_ne_one] at ht

/-- Paper: Complete §III.2.6.1 (III.2.6.1.3) and §III.2.6.2, p. 273 (local reciprocity rec_K). A local Artin map for K:
for every x ∈ K^× a lift rec(x) ∈ Gal(Ω/K) of the reciprocity symbol, such that
(i) at every uniformizer π, rec(π) acts on the residue field as arithmetic Frobenius;
(ii) on every finite abelian subextension E/K, x ↦ rec(x)|_E is multiplicative and kills the
norms N_{E/K}(E^×). These conditions determine every restriction rec(x)|_E. -/
@[expose] def IsLocalArtinMap (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) : Prop :=
  (∀ π : Kvˣ, adicOrd v (π : Kv) = 1 → IsResidueFrobeniusPower v (rec π) 1) ∧
  ∀ E : IntermediateField Kv Ω, FiniteDimensional Kv E → IsAbelianGalois Kv E →
    (∀ (x y : Kvˣ), ∀ z ∈ E, rec (x * y) z = rec x (rec y z)) ∧
    ∀ (y : E) (hy : Algebra.norm Kv y ≠ 0), ∀ z ∈ E, rec (Units.mk0 _ hy) z = z

/-- Paper: Complete §III.2.6.1 (cited as [10, Ch. VI] and [12]). Standard result: existence of the
local reciprocity map of local class field theory with the arithmetic Frobenius normalization
(Neukirch, Algebraic Number Theory, Ch. V, Theorem 1.3 and Proposition 1.8; Milne, Class
Field Theory, Ch. I, Theorem 1.1). -/
theorem exists_isLocalArtinMap [IsAlgClosure Kv Ω] :
    ∃ rec : Kvˣ → (Ω ≃ₐ[Kv] Ω), IsLocalArtinMap v rec := by
  sorry

/-- Paper: Complete §III.2.6.1. Standard result: uniqueness of the local reciprocity map (Milne,
Class Field Theory, Ch. I, Theorem 1.1): two local Artin maps agree on every finite abelian
extension. -/
theorem IsLocalArtinMap.eq_on_abelian [IsAlgClosure Kv Ω] {rec rec' : Kvˣ → (Ω ≃ₐ[Kv] Ω)}
    (h : IsLocalArtinMap v rec) (h' : IsLocalArtinMap v rec') (E : IntermediateField Kv Ω)
    [FiniteDimensional Kv E] [IsAbelianGalois Kv E] (x : Kvˣ) (z : Ω) (hz : z ∈ E) :
    rec x z = rec' x z := by
  sorry

end LocalArtin

section Sec8aWitnessHelpers

open HeightOneSpectrum Polynomial

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

/-- An element of K is integral over 𝒪_K in Ω exactly when it lies in 𝒪_K. -/
private theorem sec8a_isLocalIntegral_algebraMap_iff (x : v.adicCompletion F) :
    IsLocalIntegral v (algebraMap (v.adicCompletion F) Ω x) ↔ Valued.v x ≤ 1 := by
  constructor
  · rintro ⟨P, hP, hroot⟩
    rw [← Polynomial.hom_eval₂, map_eq_zero] at hroot
    have hint : IsIntegral (v.adicCompletionIntegers F) x := ⟨P, hP, hroot⟩
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact y.property
  · intro hx
    refine ⟨X - C (⟨x, hx⟩ : v.adicCompletionIntegers F), monic_X_sub_C _, ?_⟩
    rw [eval₂_sub, eval₂_X, eval₂_C]
    exact sub_self _

private theorem sec8a_not_isLocalNonunit_one : ¬ IsLocalNonunit v (1 : Ω) := by
  intro h
  refine h.2 1 (one_mul 1) ?_
  have h1 := (sec8a_isLocalIntegral_algebraMap_iff v (Ω := Ω) 1).mpr (by rw [map_one])
  rwa [map_one] at h1

private theorem sec8a_isLocalNonunit_algebraMap {x : v.adicCompletion F}
    (hx : Valued.v x < 1) : IsLocalNonunit v (algebraMap (v.adicCompletion F) Ω x) := by
  refine ⟨(sec8a_isLocalIntegral_algebraMap_iff v x).mpr hx.le, fun t ht hint ↦ ?_⟩
  have ht' : t = algebraMap (v.adicCompletion F) Ω x⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left ht
  rw [ht', sec8a_isLocalIntegral_algebraMap_iff, map_inv₀] at hint
  have hx0 : Valued.v x ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hint
    rw [ht', (Valuation.zero_iff _).mp h0, inv_zero, map_zero, zero_mul] at ht
    exact zero_ne_one ht
  have h1 : (Valued.v x)⁻¹ * Valued.v x ≤ 1 * Valued.v x := mul_le_mul' hint le_rfl
  rw [inv_mul_cancel₀ hx0, one_mul] at h1
  exact absurd hx (not_lt.mpr h1)

/-- Over an algebraically closed Ω the identity is not the first power of residue Frobenius:
a root y of X^q − X − 1 is integral and y − y^q = −1 is a unit. -/
private theorem sec8a_not_isResidueFrobeniusPower_one_one [IsAlgClosed Ω] :
    ¬ IsResidueFrobeniusPower v (1 : Ω ≃ₐ[v.adicCompletion F] Ω) 1 := by
  intro hF
  have hq : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
  have hdegΩ : degree (X ^ v.asIdeal.absNorm - (X + C (1 : Ω))) ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt (by
      rw [degree_X_pow, degree_X_add_C]
      exact_mod_cast hq), degree_X_pow]
    exact_mod_cast (by omega : v.asIdeal.absNorm ≠ 0)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdegΩ
  have hyq : y ^ v.asIdeal.absNorm = y + 1 := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_C] at hy
    exact sub_eq_zero.mp hy
  have hint : IsLocalIntegral v y := by
    refine ⟨X ^ v.asIdeal.absNorm - (X + C 1), monic_X_pow_sub (by
      rw [degree_X_add_C]
      exact_mod_cast hq), ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_X, eval₂_C, map_one, hyq, sub_self]
  have h := hF y hint
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one, AlgEquiv.one_apply] at h
  rw [hyq, sub_add_cancel_left] at h
  refine h.2 (-1) (by ring) ?_
  have h1 := (sec8a_isLocalIntegral_algebraMap_iff v (Ω := Ω) (-1)).mpr (by
    rw [Valuation.map_neg, map_one])
  rwa [map_neg, map_one] at h1

/-- The prime `(2)` of `𝓞 ℚ`. -/
private theorem sec8a_exists_prime_two :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal = Ideal.span {((2 : ℕ) : 𝓞 ℚ)} := by
  let J : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : J.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  let e := Rat.ringOfIntegersEquiv.symm
  have hJ : Ideal.map e J = Ideal.span {((2 : ℕ) : 𝓞 ℚ)} := by
    change Ideal.map e (Ideal.span {(2 : ℤ)}) = _
    rw [Ideal.map_span, Set.image_singleton, map_ofNat, Nat.cast_ofNat]
  have h2 : (2 : 𝓞 ℚ) ≠ 0 := fun h ↦ by
    have h' := congrArg Rat.ringOfIntegersEquiv h
    rw [map_ofNat, map_zero] at h'
    exact absurd h' (by decide)
  exact ⟨⟨Ideal.map e J, Ideal.map_isPrime_of_equiv (I := J) e, by
    rw [hJ, Nat.cast_ofNat]
    exact fun h ↦ h2 (Ideal.span_singleton_eq_bot.mp h)⟩, hJ⟩

end Sec8aWitnessHelpers

section LocalArtinNorm

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H

/-- Paper: Complete §III.2.6.2, proof of Proposition III.2.6.2.1, p. 274 (rec_L read through rec_K, cited as
[10, Ch. VI]). Functoriality of local reciprocity under the norm: for a finite extension L/K
of local fields inside Ω and x ∈ L^×, the local Artin symbols rec_L(x) and rec_K(N_{L/K} x)
agree on every finite abelian extension E of K in Ω.
Standard result: Neukirch, Algebraic Number Theory, Ch. IV, Proposition 5.8 (functoriality
of the reciprocity map), applied to local fields by Ch. V, Theorem 1.3. The embedding K → L
is required to carry 𝒪_K into 𝒪_L (`hO`), so that L/K is an extension of valued fields as in
the cited statement. -/
theorem IsLocalArtinMap.norm_functorial [Algebra Kv Lw] [FiniteDimensional Kv Lw]
    (hO : ∀ a : v.adicCompletionIntegers F, algebraMap Kv Lw (a : Kv) ∈ w.adicCompletionIntegers H)
    [IsScalarTower Kv Lw Ω] [IsAlgClosure Lw Ω] {recK : Kvˣ → (Ω ≃ₐ[Kv] Ω)}
    {recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)} (hK : IsLocalArtinMap v recK) (hL : IsLocalArtinMap w recL)
    (E : IntermediateField Kv Ω) [FiniteDimensional Kv E] [IsAbelianGalois Kv E] (x : Lwˣ)
    (z : Ω) (hz : z ∈ E) :
    recL x z = recK (Units.map (Algebra.norm Kv : Lw →* Kv) x) z := by
  sorry

end LocalArtinNorm

section RelativeLubinTate

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]

local notation "Kv" => HeightOneSpectrum.adicCompletion F
local notation "Lw" => HeightOneSpectrum.adicCompletion H
local notation "Ov" => HeightOneSpectrum.adicCompletionIntegers F
local notation "Rw" => HeightOneSpectrum.adicCompletionIntegers H

/-- Paper: Complete §III.2.6.1, (III.2.6.1.3), p. 273 (the relative Lubin–Tate input, cited there as
[12, Proposition IX.3]; de Shalit [9] is cited for the construction in §1).
An abstract relative Lubin–Tate datum over a finite unramified extension L = H_w of K = F_v
(de Shalit, Relative Lubin–Tate groups, Proc. Amer. Math. Soc. 95 (1985), 1–4): an algebra
structure K → L extending an unramified inclusion 𝒪_K → 𝒪_L, a lift τ ∈ Aut(𝒪_L/𝒪_K) of
arithmetic residue Frobenius, a formal 𝒪_K-module G over 𝒪_L, and a relative Frobenius
homomorphism φ : G → G^τ with φ ≡ X^q mod 𝔪_L (q = #(𝒪_K/𝔭)), intertwining the 𝒪_K-action,
whose linear coefficient π = φ'(0) is a uniformizer of L with N_{L/K}(π) = ξ.
It mentions none of the global objects of the paper. -/
structure RelativeLubinTateDatum (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [Algebra (Kv v) (Lw w)] [Algebra (Ov v) (Rw w)] where
  finite : FiniteDimensional (Kv v) (Lw w)
  compat : ∀ a : Ov v, algebraMap (Kv v) (Lw w) (a : Kv v) = (algebraMap (Ov v) (Rw w) a : Lw w)
  unramified : (IsLocalRing.maximalIdeal (Ov v)).map (algebraMap (Ov v) (Rw w)) =
    IsLocalRing.maximalIdeal (Rw w)
  tau : Rw w ≃+* Rw w
  tau_fix : ∀ a : Ov v, tau (algebraMap (Ov v) (Rw w) a) = algebraMap (Ov v) (Rw w) a
  tau_frob : ∀ x : Rw w,
    IsLocalRing.residue (Rw w) (tau x) = IsLocalRing.residue (Rw w) x ^ v.asIdeal.absNorm
  law : FormalGroup (Rw w)
  action : TauCeti.FormalModule (Ov v) law
  frobHom : TauCeti.FormalGroupHom law (law.map tau.toRingHom)
  frob_ord : adicOrd w ((PowerSeries.coeff 1 frobHom.toPowerSeries : Rw w) : Lw w) = 1
  frob_reduction : frobHom.toPowerSeries.map (IsLocalRing.residue (Rw w)) =
    PowerSeries.X ^ v.asIdeal.absNorm
  frob_intertwine : ∀ a : Ov v,
    frobHom.toPowerSeries.subst (action.act a).toPowerSeries =
      ((action.act a).toPowerSeries.map tau.toRingHom).subst frobHom.toPowerSeries
  xi : (Kv v)ˣ
  xi_norm : (xi : Kv v) =
    Algebra.norm (Kv v) ((PowerSeries.coeff 1 frobHom.toPowerSeries : Rw w) : Lw w)

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [Algebra (v.adicCompletionIntegers F) (w.adicCompletionIntegers H)]

/-- Paper: Complete §III.2.6.1, (III.2.6.1.2), p. 273 (abstract form). The n-fold relative Frobenius
φ^{(n)} = φ^{τ^{n-1}} ∘ ⋯ ∘ φ^τ ∘ φ : G → G^{τ^n}, whose kernel is the 𝔭^n-division group;
for n = f it is the endomorphism [ξ]. -/
@[expose] def RelativeLubinTateDatum.iterate (D : RelativeLubinTateDatum v w) :
    ℕ → PowerSeries (Rw w)
  | 0 => PowerSeries.X
  | n + 1 => ((D.iterate n).map D.tau.toRingHom).subst D.frobHom.toPowerSeries

/-- Paper: Complete §III.2.6.1. φ^{(0)} = X. -/
theorem RelativeLubinTateDatum.iterate_zero (D : RelativeLubinTateDatum v w) :
    D.iterate 0 = PowerSeries.X :=
  rfl

/-- Paper: Complete §III.2.6.1. φ^{(n+1)} = (φ^{(n)})^τ ∘ φ. -/
theorem RelativeLubinTateDatum.iterate_succ (D : RelativeLubinTateDatum v w) (n : ℕ) :
    D.iterate (n + 1) = ((D.iterate n).map D.tau.toRingHom).subst D.frobHom.toPowerSeries :=
  rfl

/-- Paper: Complete §III.2.6.1, (III.2.6.1.3), p. 273, abstract form. Relative Lubin–Tate reciprocity for a datum
D at level 𝔭^m, with D_m = 𝒪_L⟦X⟧/(φ^{(m)}) and T_m = L(G[𝔭^m](L̄)) generated by the
coordinates of the geometric points: T_m/K is finite abelian; T_m/L is totally ramified;
ker(K^× → Gal(T_m/K)) = ξ^ℤ (1 + 𝔭^m 𝒪_K); and a unit b ∈ 𝒪_K^× acts on the points by
[a] for any a ∈ 𝒪_K with a b ≡ 1 mod 𝔭^m (arithmetic Frobenius normalization).
Standard result: de Shalit, Relative Lubin–Tate groups, Proc. Amer. Math. Soc. 95 (1985),
1–4; Shnidman, Heights of generalized Heegner cycles, Ph.D. thesis, Michigan, 2015,
Ch. IX, Proposition IX.3 (cited as [12, Proposition IX.3] in §8.1 and as [9] in §1 of the
paper). -/
theorem relativeLubinTate_reciprocity (D : RelativeLubinTateDatum v w) (m : ℕ+)
    (Ω : Type*) [Field Ω] [Algebra (Lw w) Ω] [Algebra (Kv v) Ω] [IsScalarTower (Kv v) (Lw w) Ω]
    [IsAlgClosure (Lw w) Ω] (rec : (Kv v)ˣ → (Ω ≃ₐ[Kv v] Ω)) (hrec : IsLocalArtinMap v rec) :
    let Dm := PowerSeries (Rw w) ⧸ Ideal.span {D.iterate m}
    let coord : ((Lw w ⊗[Rw w] Dm) →ₐ[Lw w] Ω) → Ω :=
      fun P ↦ P (1 ⊗ₜ Ideal.Quotient.mk _ PowerSeries.X)
    let Tm : IntermediateField (Lw w) Ω := IntermediateField.adjoin (Lw w) (Set.range coord)
    FiniteDimensional (Kv v) (Tm.restrictScalars (Kv v)) ∧
    IsAbelianGalois (Kv v) (Tm.restrictScalars (Kv v)) ∧
    (∀ y ∈ Tm, IsLocalIntegral w y →
      ∃ a : Rw w, IsLocalNonunit w (y - algebraMap (Lw w) Ω (a : Lw w))) ∧
    (∀ x : (Kv v)ˣ, (∀ z ∈ Tm, rec x z = z) ↔
      ∃ (k : ℤ) (h : Ov v), (x : Kv v) = (D.xi : Kv v) ^ k * (h : Kv v) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal (Ov v) ^ (m : ℕ)) ∧
    (∀ (b : (Ov v)ˣ) (a : Ov v), a * b - 1 ∈ IsLocalRing.maximalIdeal (Ov v) ^ (m : ℕ) →
      ∀ P Q : (Lw w ⊗[Rw w] Dm) →ₐ[Lw w] Ω,
        (∀ t, Q t = rec (Units.map (algebraMap (Ov v) (Kv v)).toMonoidHom b) (P t)) →
        coord Q = P (1 ⊗ₜ Ideal.Quotient.mk _ (D.action.act a).toPowerSeries)) := by
  sorry

end RelativeLubinTate

section RelativeLubinTateWitness

local notation "Kp" v => HeightOneSpectrum.adicCompletion ℚ v

section RationalHelpers

open TauCeti

/-- Restrict the binomial action through an isomorphism of the coefficient rings. -/
private theorem sec8a_multiplicative_action {A B : Type*} [CommRing A] [CommRing B]
    [BinomialRing B] (e : A ≃+* B) :
    Nonempty (FormalModule A (FormalGroup.𝔾ₘ (R := A))) := by
  let := e.toRingHom.toAlgebra
  let := e.symm.toRingHom.toAlgebra
  have : IsScalarTower A B A := .of_algebraMap_eq fun x ↦ (e.symm_apply_apply x).symm
  exact ⟨(FormalModule.𝔾ₘ B A).restrictScalars A⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "O" => v.adicCompletionIntegers ℚ

private theorem sec8a_rational_frobenius (x : O) :
    IsLocalRing.residue O x = IsLocalRing.residue O x ^ v.asIdeal.absNorm := by
  let e := v.residueFieldEquivAdicCompletionIntegers (K := ℚ)
  have hcard : v.asIdeal.absNorm = Nat.card (IsLocalRing.ResidueField O) :=
    (Ideal.absNorm_eq_natCard _).trans (Nat.card_congr e.toEquiv)
  let := Fintype.ofFinite (IsLocalRing.ResidueField O)
  rw [hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]

private theorem sec8a_two_valuation (hv : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)}) :
    Valued.v ((2 : O) : Kp v) = WithZero.exp (-1 : ℤ) := by
  have h2 : (2 : 𝓞 ℚ) ≠ 0 := fun h ↦ v.ne_bot (by rw [hv, h, Ideal.span_singleton_zero])
  rw [← map_ofNat (algebraMap (𝓞 ℚ) O), sec8a_valued_int v 2,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v h2, ← hv,
    multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot), Nat.cast_one]

private theorem sec8a_two_reduction (hv : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)}) :
    ((1 + PowerSeries.X) ^ 2 - 1 : PowerSeries O).map (IsLocalRing.residue O) =
      PowerSeries.X ^ v.asIdeal.absNorm := by
  have hq : v.asIdeal.absNorm = 2 := by
    rw [hv, ← Nat.cast_ofNat, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
      Module.finrank_self, pow_one]
  have hm := sec8a_maximalIdeal_eq_span v (d := 2) (sec8a_two_valuation v hv)
  have hz : IsLocalRing.residue O 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hm.symm ▸ Ideal.mem_span_singleton_self (2 : O))
  have hz' : (2 : PowerSeries (IsLocalRing.ResidueField O)) = 0 := by
    rw [map_ofNat] at hz
    rw [← map_ofNat PowerSeries.C, hz, map_zero]
  rw [hq, map_sub, map_pow, map_add, map_one, PowerSeries.map_X, add_sq, hz',
    zero_mul, zero_mul, add_zero, one_pow, add_sub_cancel_left]

end RationalHelpers

/-- Paper: Complete §III.2.6.1. Non-vacuity of `RelativeLubinTateDatum` (the classical case
K = L = ℚ_p, τ = id): the multiplicative formal group 𝔾_m with φ(X) = (1 + X)^p − 1 and
ξ = p. -/
theorem relativeLubinTateDatum_rational_witness :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (p : ℕ), p.Prime ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} ∧
      ∃ D : RelativeLubinTateDatum v v, D.law = FormalGroup.𝔾ₘ ∧
        D.frobHom.toPowerSeries =
          ((1 + PowerSeries.X) ^ p - 1 : PowerSeries (HeightOneSpectrum.adicCompletionIntegers ℚ v)) ∧
        (D.xi : Kp v) = p := by
  obtain ⟨v, hv⟩ := sec8a_exists_prime_two
  refine ⟨v, 2, Nat.prime_two, hv, ?_⟩
  rw [Nat.cast_ofNat] at hv
  let A := v.adicCompletionIntegers ℚ
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  obtain ⟨ρ⟩ := sec8a_multiplicative_action e.toAlgEquiv.toRingEquiv
  let τ := RingEquiv.refl A
  have hex : ∃ φ : TauCeti.FormalGroupHom (FormalGroup.𝔾ₘ (R := A))
      (FormalGroup.𝔾ₘ.map τ.toRingHom), φ.toPowerSeries = (ρ.act ((2 : ℕ) : A)).toPowerSeries := by
    rw [FormalGroup.map_𝔾ₘ]
    exact ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := hex
  have hlin : PowerSeries.coeff 1 φ.toPowerSeries = 2 := by
    rw [hφ, ρ.coeff_one_act, Algebra.algebraMap_self_apply, Nat.cast_ofNat]
  have hseries : φ.toPowerSeries = (1 + PowerSeries.X) ^ 2 - 1 := by
    rw [hφ, ρ.act_natCast, FormalGroup.nsmulSeries_𝔾ₘ]
  have hv2 := sec8a_two_valuation v hv
  have hn : ((2 : A) : Kp v) ≠ 0 := by
    intro h
    rw [h, map_zero] at hv2
    exact WithZero.exp_ne_zero hv2.symm
  let d : RelativeLubinTateDatum v v :=
    { finite := inferInstance
      compat := fun _ ↦ rfl
      unramified := by rw [Algebra.algebraMap_self, Ideal.map_id]
      tau := τ, tau_fix := fun _ ↦ rfl, tau_frob := sec8a_rational_frobenius v
      law := FormalGroup.𝔾ₘ, action := ρ, frobHom := φ
      frob_ord := by rw [adicOrd, hlin, hv2, WithZero.log_exp, neg_neg]
      frob_reduction := by rw [hseries]; exact sec8a_two_reduction v hv
      frob_intertwine := fun a ↦ by
        have hid : τ.toRingHom = RingHom.id A := rfl
        rw [hφ, hid, PowerSeries.map_id, id_eq, ← ρ.act_mul_toPowerSeries,
          ← ρ.act_mul_toPowerSeries, mul_comm]
      xi := Units.mk0 _ hn
      xi_norm := by rw [hlin, Algebra.norm_self]; rfl }
  exact ⟨d, rfl, hseries, by rw [Nat.cast_ofNat]; rfl⟩

/-- Paper: Complete §III.2.6.2. Non-vacuity and non-triviality of `IsLocalNonunit`,
`IsResidueFrobeniusPower` and `IsLocalArtinMap` over K = ℚ_p: a uniformizer π is a nonzero
local nonunit, 1 is not a local nonunit, the identity is not the first power of residue
Frobenius, and there is a local Artin map with rec(π) ≠ 1. -/
theorem localArtin_nontrivial_witness :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (p : ℕ) (π : (Kp v)ˣ)
      (rec : (Kp v)ˣ → (AlgebraicClosure (Kp v) ≃ₐ[Kp v] AlgebraicClosure (Kp v))),
      p.Prime ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} ∧
      adicOrd v (π : Kp v) = 1 ∧
      IsLocalNonunit v (algebraMap (Kp v) (AlgebraicClosure (Kp v)) (π : Kp v)) ∧
      algebraMap (Kp v) (AlgebraicClosure (Kp v)) (π : Kp v) ≠ 0 ∧
      ¬ IsLocalNonunit v (1 : AlgebraicClosure (Kp v)) ∧
      ¬ IsResidueFrobeniusPower v (1 : AlgebraicClosure (Kp v) ≃ₐ[Kp v] AlgebraicClosure (Kp v)) 1 ∧
      IsLocalArtinMap v rec ∧ rec π ≠ 1 := by
  obtain ⟨v, hv⟩ := sec8a_exists_prime_two
  have hv' : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by rw [hv, Nat.cast_ofNat]
  have h2 : (2 : 𝓞 ℚ) ≠ 0 := fun h ↦ v.ne_bot (by rw [hv', h, Ideal.span_singleton_zero])
  have hval : Valued.v ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) 2 :
      v.adicCompletionIntegers ℚ) : Kp v) = WithZero.exp (-1 : ℤ) := by
    rw [sec8a_valued_int v 2, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v h2, ← hv',
      multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot), Nat.cast_one]
  have hne : ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) 2 :
      v.adicCompletionIntegers ℚ) : Kp v) ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  obtain ⟨rec, hrec⟩ := exists_isLocalArtinMap v (Ω := AlgebraicClosure (Kp v))
  have hord : adicOrd v ((Units.mk0 _ hne : (Kp v)ˣ) : Kp v) = 1 := by
    rw [Units.val_mk0, adicOrd, hval, WithZero.log_exp, neg_neg]
  have hF := sec8a_not_isResidueFrobeniusPower_one_one v (Ω := AlgebraicClosure (Kp v))
  refine ⟨v, 2, Units.mk0 _ hne, rec, Nat.prime_two, hv, hord, ?_, ?_,
    sec8a_not_isLocalNonunit_one v, hF, hrec, ?_⟩
  · refine sec8a_isLocalNonunit_algebraMap v ?_
    rw [Units.val_mk0, hval]
    exact WithZero.exp_lt_one_iff.mpr (by decide)
  · rw [Units.val_mk0]
    exact (map_ne_zero _).mpr hne
  · intro h
    exact hF (h ▸ hrec.1 _ hord)

end RelativeLubinTateWitness

section LubinTate

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)] [Algebra (v.adicCompletion F) Ω]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω]

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

section ModelComparison

/-- The continuous inclusion realizing the local norm agrees with the given algebra
on the dense global integers, hence on the completed integers and their fraction field. -/
private theorem sec8a_model_norm (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    FiniteDimensional Kv Lw ∧
      Algebra.norm Kv (algebraMap H Lw (c.pi v)) = algebraMap F Kv ξ := by
  obtain ⟨ι, hι, hext, h⟩ := normParameter_localNorm c v w s.liesOver ξ hξ
  have hi : ι = algebraMap Kv Lw := by
    apply IsFractionRing.ringHom_ext (A := Ov)
    intro a
    refine Eq.trans ?_ (hKL a).symm
    have hc := continuous_subtypeVal.comp s.intMap_continuous
    refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
      (hι.comp continuous_subtypeVal) hc ?_) a
    funext x
    simp only [Function.comp_apply, s.intMap_extends]
    exact hext (x : F)
  rwa [hi, toAlgebra_algebraMap] at h

private theorem sec8a_tau_fix (a : Ov) : s.tauInt (s.intMap a) = s.intMap a := by
  apply Subtype.ext
  rw [s.tauInt_coe]
  have hc := continuous_subtypeVal.comp s.intMap_continuous
  refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
    (s.tau_continuous.comp hc) hc ?_) a
  funext x
  simp only [Function.comp_apply, s.intMap_extends]
  exact (s.tau_extends (algebraMap F H (x : F))).trans
    (congrArg (algebraMap H Lw) (AlgEquiv.commutes _ _))

private theorem sec8a_tau_extends (x : 𝓞 H) :
    s.tauInt (algebraMap (𝓞 H) Rw x) = algebraMap (𝓞 H) Rw
      ((RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom x) := by
  apply Subtype.ext
  rw [s.tauInt_coe]
  exact s.tau_extends x

/-- Base change of the prime isogeny has the Frobenius twist as target. -/
private theorem sec8a_model_frob :
    let G := M.law.map (algebraMap (𝓞 H) Rw)
    ∃ φ : TauCeti.FormalGroupHom G (G.map s.tauInt.toRingHom),
      φ.toPowerSeries = (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw) := by
  let f := algebraMap (𝓞 H) Rw
  let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom
  have ht : (M.law.map f).map s.tauInt.toRingHom = (M.law.map σ).map f := by
    apply FormalGroup.ext
    apply MvPowerSeries.ext
    intro d
    simp only [FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map]
    exact sec8a_tau_extends s _
  dsimp only
  rw [ht]
  exact ⟨(M.idealHom (primeIdeal v)).toFormalGroupHom.map f,
    TauCeti.FormalGroupHom.map_toPowerSeries _ _⟩

/-- Twisted iteration agrees with multiplication of prime ideals in the integral model. -/
private theorem sec8a_model_iterate [Algebra Ov Rw] (d : RelativeLubinTateDatum v w)
    (ht : d.tau = s.tauInt)
    (hf : d.frobHom.toPowerSeries =
      (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw)) :
    d.iterate m = M.divisionSeries s m := by
  let f := algebraMap (𝓞 H) Rw
  let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom
  have twist (A : PowerSeries (𝓞 H)) :
      (A.map f).map s.tauInt.toRingHom = (A.map σ).map f := by
    apply PowerSeries.ext
    intro i
    simp only [PowerSeries.coeff_map]
    exact sec8a_tau_extends s _
  have step (n : ℕ) : d.iterate (n + 1) =
      (M.idealHom (primeIdeal v ^ (n + 1))).toPowerSeries.map f := by
    induction n with
    | zero =>
      rw [d.iterate_succ, d.iterate_zero, PowerSeries.map_X,
        PowerSeries.subst_X d.frobHom.hasSubst, hf, Nat.zero_add, pow_one]
    | succ n ih =>
      rw [d.iterate_succ, ih, hf, ht, twist, pow_succ' _ (n + 1), M.idealHom_mul]
      exact (PowerSeries.map_subst
        (M.idealHom (primeIdeal v)).toFormalGroupHom.hasSubst _).symm
  obtain ⟨n, hn⟩ := m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact step k

/-- The datum records both the descended norm and the original action on global integers. -/
private theorem sec8a_model_datum (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    letI := s.intMap.toAlgebra
    ∃ d : RelativeLubinTateDatum v w,
      d.iterate m = M.divisionSeries s m ∧ (d.xi : Kv) = algebraMap F Kv ξ ∧
      ∀ a : 𝓞 F, (d.action.act (algebraMap (𝓞 F) Ov a)).toPowerSeries =
        (M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw) := by
  let := s.intMap.toAlgebra
  obtain ⟨hfin, hnorm⟩ := sec8a_model_norm s hKL ξ hξ
  obtain ⟨ρ, hρ, hinter⟩ := M.localFormalModule s
  obtain ⟨φ, hφ⟩ := sec8a_model_frob M s
  have hlin : PowerSeries.coeff 1 φ.toPowerSeries = algebraMap (𝓞 H) Rw (c.pi v) := by
    rw [hφ, PowerSeries.coeff_map, M.primeHom_linear]
  have hirr := primeGenerator_uniformizer c s.liesOver
  have hne : algebraMap H Lw (c.pi v) ≠ 0 := fun h ↦ hirr.ne_zero (Subtype.ext h)
  have hξ0 : algebraMap F Kv ξ ≠ 0 := hnorm ▸ Algebra.norm_ne_zero_iff.mpr hne
  have hord : adicOrd w ((PowerSeries.coeff 1 φ.toPowerSeries : Rw) : Lw) = 1 := by
    have hv : Valued.v ((algebraMap (𝓞 H) Rw (c.pi v) : Rw) : Lw) =
        WithZero.exp (-1 : ℤ) := w.valued_algebraMap_eq_exp_neg_one_of_irreducible hirr
    rw [adicOrd, hlin, hv, WithZero.log_exp, neg_neg]
  have hred : φ.toPowerSeries.map (IsLocalRing.residue Rw) = PowerSeries.X ^ v.asIdeal.absNorm := by
    have h1 : M.divisionSeries s 1 =
        (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw) :=
      congrArg (fun I ↦ (M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) Rw))
        (pow_one (primeIdeal v))
    rw [hφ, ← h1, M.divisionSeries_reduction, PNat.one_coe, pow_one]
  let d : RelativeLubinTateDatum v w :=
    { finite := hfin, compat := hKL, unramified := maximalIdeal_map_intMap s
      tau := s.tauInt, tau_fix := sec8a_tau_fix s, tau_frob := s.residue_pow
      law := M.law.map (algebraMap (𝓞 H) Rw), action := ρ, frobHom := φ
      frob_ord := hord, frob_reduction := hred
      frob_intertwine := fun a ↦ by rw [hφ]; exact hinter a
      xi := Units.mk0 _ hξ0
      xi_norm := by rw [hlin]; exact hnorm.symm }
  exact ⟨d, sec8a_model_iterate M s m d rfl hφ, rfl, hρ⟩

/-- Apply relative reciprocity in the coordinate of the integral model. -/
private theorem sec8a_model_reciprocity [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) (hrec : IsLocalArtinMap v rec) :
    FiniteDimensional Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    IsAbelianGalois Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    (∀ y ∈ localDivisionField M s m Ω, IsLocalIntegral w y →
      ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw))) ∧
    (∀ x : Kvˣ, (∀ z ∈ localDivisionField M s m Ω, rec x z = z) ↔
      ∃ (k : ℤ) (h : Ov), (x : Kv) = algebraMap F Kv (ξ : F) ^ k * (h : Kv) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ)) ∧
    (∀ (b : Ovˣ) (a : 𝓞 F), algebraMap (𝓞 F) Ov a * b - 1 ∈
        IsLocalRing.maximalIdeal Ov ^ (m : ℕ) →
      ∀ P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω,
        (∀ t, Q t = rec (Units.map (algebraMap Ov Kv).toMonoidHom b) (P t)) →
        IsScalarDivisionPoint M s m Ω a P Q) := by
  let := s.intMap.toAlgebra
  obtain ⟨d, hit, hnorm, hact⟩ := sec8a_model_datum M s m hKL ξ hξ
  have h := relativeLubinTate_reciprocity d m Ω rec hrec
  rw [hit, hnorm] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro b a hab P Q hQ
  rw [isScalarDivisionPoint_iff, ← hact]
  exact h.2.2.2.2 b _ hab P Q hQ

/-- The first three conclusions are independent of the choice of Artin lifts. -/
private theorem sec8a_field_properties [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s) :
    FiniteDimensional Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    IsAbelianGalois Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
    (∀ y ∈ localDivisionField M s m Ω, IsLocalIntegral w y →
      ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw))) := by
  obtain ⟨ξ, hξ, -⟩ := normParameter_descends c v
  have := (sec8a_model_norm s hKL ξ hξ).1
  have : IsAlgClosure Kv Ω :=
    ⟨IsAlgClosure.isAlgClosed Lw, Algebra.IsAlgebraic.trans Kv Lw Ω⟩
  obtain ⟨rec, hrec⟩ := exists_isLocalArtinMap v (Ω := Ω)
  have h := sec8a_model_reciprocity M s m Ω hKL ξ hξ rec hrec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end ModelComparison

/-- Paper: Complete §III.2.6.1. Relative Lubin–Tate reciprocity: T_m/K is finite abelian.
Project theorem: to be derived from `relativeLubinTate_reciprocity` applied to the relative
Lubin–Tate datum of the integral model at w (the local formal module
`IntegralModel.localFormalModule` and `IntegralModel.primeHom_reduction` of Sec1, with
ξ = ξ_v by `normParameter_localNorm` of Sec2a). -/
theorem localDivisionField_isAbelianGalois [IsAlgClosure Lw Ω]
    (hKL : IsCompatibleCompletion v w s) :
    FiniteDimensional Kv ((localDivisionField M s m Ω).restrictScalars Kv) ∧
      IsAbelianGalois Kv ((localDivisionField M s m Ω).restrictScalars Kv) := by
  have h := sec8a_field_properties M s m Ω hKL
  exact ⟨h.1, h.2.1⟩

/-- Paper: Complete §III.2.6.1. T_m/L is totally ramified: every element of T_m integral over 𝒪_L
is congruent modulo the maximal ideal to an element of 𝒪_L (the residue extension is
trivial). Project theorem: derived from `relativeLubinTate_reciprocity` as in
`localDivisionField_isAbelianGalois`. -/
theorem localDivisionField_totallyRamified [IsAlgClosure Lw Ω]
    (hKL : IsCompatibleCompletion v w s) (y : Ω) (hy : y ∈ localDivisionField M s m Ω)
    (hint : IsLocalIntegral w y) :
    ∃ a : Rw, IsLocalNonunit w (y - algebraMap Lw Ω (a : Lw)) := by
  exact (sec8a_field_properties M s m Ω hKL).2.2 y hy hint

/-- Paper: Complete §III.2.6.1, (III.2.6.1.3), p. 273. ker(K^× → Gal(T_m/K)) = ξ^ℤ (1 + 𝔭^m 𝒪_K): x ∈ K^× fixes
T_m under local reciprocity exactly when x = ξ^k h with k ∈ ℤ and h ∈ 1 + 𝔭^m 𝒪_K. Project
theorem: derived from `relativeLubinTate_reciprocity` as in
`localDivisionField_isAbelianGalois`. -/
theorem localDivisionField_artin_ker [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) (hrec : IsLocalArtinMap v rec) (x : Kvˣ) :
    (∀ z ∈ localDivisionField M s m Ω, rec x z = z) ↔
      ∃ (k : ℤ) (h : Ov), (x : Kv) = algebraMap F Kv (ξ : F) ^ k * (h : Kv) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
  exact (sec8a_model_reciprocity M s m Ω hKL ξ hξ rec hrec).2.2.2.1 x

/-- Paper: Complete §III.2.6.1. With the arithmetic Frobenius convention a unit b ∈ 𝒪_K^× acts on the
division points by the scalar b⁻¹ mod 𝔭^m: if a ∈ A has a b ≡ 1 mod 𝔭^m and Q = rec_K(b) ∘ P,
then Q = [a]P (cited as [12, Proposition IX.3]). Project theorem: derived from
`relativeLubinTate_reciprocity` as in `localDivisionField_isAbelianGalois`. -/
theorem localArtin_unit_divisionPoint [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) (hrec : IsLocalArtinMap v rec) (b : Ovˣ) (a : 𝓞 F)
    (hab : algebraMap (𝓞 F) Ov a * b - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ))
    (P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω)
    (hQ : ∀ t, Q t = rec (Units.map (algebraMap Ov Kv).toMonoidHom b) (P t)) :
    IsScalarDivisionPoint M s m Ω a P Q := by
  obtain ⟨ξ, hξ, -⟩ := normParameter_descends c v
  exact (sec8a_model_reciprocity M s m Ω hKL ξ hξ rec hrec).2.2.2.2 b a hab P Q hQ

end LubinTate

end Masullo.ADIII
