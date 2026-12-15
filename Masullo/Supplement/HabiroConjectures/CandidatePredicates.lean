module

public import Masullo.Supplement.HabiroConjectures.StageCandidates
public import Mathlib.RingTheory.Artinian.Ring
import Masullo.Supplement.HabiroConjectures.CandidatePredicates_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.8, pp. 43–44 (TeX lines 3542–3608). The parts of Conjectures 10.8.1 and
10.8.2 on the wider candidates `EnvelopeCandidate` of `Sec10p`, whose domain is the category
of all constant presentations and labelled substitutions (`Sec10o`). This domain is larger
than the diagram of Definition 7.1.1 fixed at the opening of §10.8 (see the `Deviation:` of
`EnvelopeCandidate`), so these predicates are a wider test; the predicates of the
conjectures on the printed diagram are stated on `StageCandidate` in `Sec10`.

Also here: the support condition `SupportedAtIntersection` of Conjecture 10.8.1(3), the
ordinary criterion for the derived reduction of Conjecture 10.8.2(3) (`derived_reduction`)
and the strictness condition after Conjecture 10.8.2 (`isSMulRegular_limit_of_colon`), which
apply to both kinds of candidate. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => smoothRings.FullSubcategory

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. An Artinian local scalar algebra `Λ` (through
`ψ : ℋ → Λ`) supported at an intersection of cyclotomic divisors: two distinct `t_a`,
`t_b`, `a, b ≥ 1` (with `t₁ = h`), lie in the maximal ideal.
This predicate records the support condition only; the Artinian hypothesis is the separate
instance argument `[IsArtinianRing Λ]` at its use in `RedundantInvariance`. Alone it is
satisfied by non-Artinian local rings, e.g. `ℤ₍₃₎` with `q ↦ −1` (where `t₂ = 0` and
`t₆ = 3` lie in the maximal ideal). -/
@[expose] def SupportedAtIntersection {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
    (ψ : Habiro →+* Λ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ≠ b ∧
    ψ (algebraMap S Habiro (cycl a)) ∈ IsLocalRing.maximalIdeal Λ ∧
      ψ (algebraMap S Habiro (cycl b)) ∈ IsLocalRing.maximalIdeal Λ

section Sec10rSupport

private theorem sec10r_lam_mem :
    letI := testRing_isLocalRing
    lam ∈ IsLocalRing.maximalIdeal testRing := by
  let _ := testRing_isLocalRing
  rw [IsLocalRing.mem_maximalIdeal]
  have hnil : IsNilpotent lam := ⟨16, lam_pow_sixteen⟩
  exact hnil.not_isUnit

end Sec10rSupport

/-- Paper: ADII Conjecture 10.8.1(3), p. 43, with Theorem 10.6.3. Non-vacuity: the test ring of
Theorem 10.6.3 is supported at the intersection of `V(t₂)` and `V(t₆)`. -/
theorem supportedAtIntersection_testPoint :
    letI := testRing_isLocalRing
    SupportedAtIntersection testPoint := by
  let _ := testRing_isLocalRing
  refine ⟨2, 6, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [testPoint, habiroPoint_algebraMap, testHom_cycl_two]
    exact sec10r_lam_mem
  · rw [testPoint, habiroPoint_algebraMap, testHom_cycl_six]
    exact Ideal.pow_mem_of_mem _ sec10r_lam_mem 3 (by norm_num)

/-! ### Conjecture 10.8.1 -/

namespace EnvelopeCandidate

variable (B : EnvelopeCandidate)

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. The empty presentation of the point has value `S`.
Deviation: the empty presentation is that of `S ⊗ ℤ` (canonically `S`), so that it is an
object of the category of constant presentations. -/
@[expose] def EmptyIsS : Prop :=
  ∀ U₀ : ToricPresentation 0 (S ⊗[ℤ] pointZ.obj),
    Function.Bijective (B.scalar (ConstPresentation.empty pointZ U₀))

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. Multiplication by `h` and by each `t_m` is
injective. -/
@[expose] def ScalarsRegular : Prop :=
  ∀ U : ConstPresentation,
    IsSMulRegular (B.obj U) (B.scalar U h) ∧
      ∀ m : ℕ, 1 ≤ m → IsSMulRegular (B.obj U) (B.scalar U (cycl m))

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. For every `s ≥ 1` the identifications
`B_ℋ(P,J)/hˢ ≃ B(P,J)/hˢ` are over `P/hˢ`, compatible with reduction from `s'` to `s`,
and natural in the simplex maps and labelled substitutions. -/
@[expose] def TaylorIsoCompatible : Prop :=
  (∀ (U : ConstPresentation) (s : ℕ), 1 ≤ s → ∀ x : P[U.e],
    B.taylorIso U s (Ideal.Quotient.mk _ (algebraMap P[U.e] (B.obj U) x)) =
      Ideal.Quotient.mk _ (algebraMap P[U.e] (U.U.toAmbient.Bf U.U.J) x)) ∧
  (∀ (U : ConstPresentation) (s s' : ℕ), 1 ≤ s → s ≤ s' →
    ∀ (x : B.obj U) (y : U.U.toAmbient.Bf U.U.J),
      B.taylorIso U s' (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y →
        B.taylorIso U s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y) ∧
  (∀ {U V : ConstPresentation} (g : LabelledMap U V) (s : ℕ), 1 ≤ s →
    ∀ (x : B.obj U) (y : U.U.toAmbient.Bf U.U.J),
      B.taylorIso U s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y →
        B.taylorIso V s (Ideal.Quotient.mk _ (B.map g x)) =
          Ideal.Quotient.mk _ (ToricPresentation.fractionalMap g.toPresentationMap y))

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. The first part of Conjecture 10.8.1. -/
@[expose] def Env1 : Prop := B.EmptyIsS ∧ B.ScalarsRegular ∧ B.TaylorIsoCompatible

-- TODO(paper-gap): ADII p. 43, Conjecture 10.8.1(2) (TeX lines 3553–3562): "the cosimplicial
-- spectra of its values over ℚ[q]_(t_m)/(t_m^s) and the translation groupoid Spec(D^•) of
-- Theorem 10.5.1 admit compatible faithfully flat refinements inducing the same derived
-- functions". Neither the refinements, their compatibility, nor the comparison carrying
-- degree-zero functions and first-order translation to those on X and T_{X/k_m} is
-- specified precisely enough to state; this part is not formalized.

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The normalized cosimplicial construction of the
completed envelopes is invariant under adjoining a redundant variable, also after derived
base change to an Artinian local scalar algebra supported at an intersection of cyclotomic
divisors. A redundant variable is a last variable `T_e` of a constant presentation `V` of
the same algebra whose other variables have the values of those of `U`; the comparison is
the labelled substitution `T_i ↦ T_i` (`LabelledMap.addVariable`). -/
@[expose] def RedundantInvariance : Prop :=
  ∀ (U : ConstPresentation) (V : ToricPresentation (U.e + 1) (S ⊗[ℤ] U.A.obj))
    (hV : IsConstantPresentation U.A V)
    (hv : ∀ i, U.U.ε (MvPolynomial.X i) = V.ε (MvPolynomial.X (Fin.castSucc i))),
    IsIso (totalMap (B.substitution (LabelledMap.addVariable U V hV hv))) ∧
      ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsArtinianRing Λ] (ψ : Habiro →+* Λ),
        SupportedAtIntersection ψ →
          IsIso ((CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0, 0, 0}
            ψ).functor.map (totalMap (B.substitution (LabelledMap.addVariable U V hV hv))))

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. For the point `A = ℤ` the map from the empty
presentation to any constant presentation is the unit and induces an equivalence with the
scalar complex `ℋ[0]`. The constant presentations of the point send every variable to an
integer label `1 ⊗ n`. -/
@[expose] def PointUnit : Prop :=
  ∀ (U : ConstPresentation), U.A = pointZ → ∀ U₀ : ToricPresentation 0 (S ⊗[ℤ] U.A.obj),
    IsIso (totalMap (B.substitution (LabelledMap.fromEmpty U U₀))) ∧
      Nonempty (presentationTotal (B.cech (ConstPresentation.empty U.A U₀)) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj (ModuleCat.of Habiro Habiro))

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The third part of Conjecture 10.8.1. -/
@[expose] def Env3 : Prop := B.RedundantInvariance ∧ B.PointUnit

/-! ### Conjecture 10.8.2 -/

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The topology on `B_ℋ(S,0) = S` has basis `(a_n)`,
and the reductions of the basis on the divided power special fibre are exactly
`n! Ī^{[n]}` (through `B_ℋ/h ≃ B/h` and `ρ : B → C`). The continuity of the scalar map and
of the cosimplicial operators is built into `EnvelopeCandidate` (`scalar_continuous`,
`map_continuous`). -/
@[expose] def Fil1 : Prop :=
  (∀ U₀ : ToricPresentation 0 (S ⊗[ℤ] pointZ.obj),
    (∀ n, ∃ N, (B.basis (ConstPresentation.empty pointZ U₀)).level N ≤
        Ideal.span {B.scalar (ConstPresentation.empty pointZ U₀) (a n)}) ∧
      ∀ n, ∃ N, Ideal.span {B.scalar (ConstPresentation.empty pointZ U₀) (a N)} ≤
        (B.basis (ConstPresentation.empty pointZ U₀)).level n) ∧
  ∀ (U : ConstPresentation) (n : ℕ) (y : U.U.toPresentation.C),
    y ∈ (pdSystem (R := U.U.toPresentation.C)
        U.U.toPresentation.specialEnvelope.object.dividedPowers).level n ↔
      ∃ x ∈ (B.basis U).level n, ∃ b : U.U.toAmbient.Bf U.U.J,
        B.taylorIso U 1 (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ b ∧ U.U.fractional.rho b = y

/-- Paper: ADII Conjecture 10.8.2(2), p. 43. At each Taylor precision `hˢ` the ideals induced by
the `K_n` and by the `G_n` of Definition 3.3.1 are cofinal in the common quotient
`B_ℋ/hˢ ≃ B/hˢ`, and the reduction of `B̂_ℋ = lim_n B_ℋ/K_n` modulo `hˢ` is the double
completion `𝒟(P,J)/hˢ` of §4, compatibly with the maps from `P`. -/
@[expose] def Fil2 : Prop :=
  ∀ (U : ConstPresentation) (s : ℕ), 1 ≤ s →
    ((∀ n, ∃ N, ∀ x ∈ (B.basis U).level N, ∃ b ∈ U.U.fractional.G n,
        B.taylorIso U s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ b) ∧
      ∀ n, ∃ N, ∀ b ∈ U.U.fractional.G N, ∃ x ∈ (B.basis U).level n,
        B.taylorIso U s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ b) ∧
    ∃ φ : ((B.basis U).limit ⧸ Ideal.span {(B.basis U).of (B.scalar U (h ^ s))}) ≃+*
        (U.U.coeff ⧸ Ideal.span {U.U.polynomial (algebraMap S P[U.e] (h ^ s))}),
      ∀ x : P[U.e], φ (Ideal.Quotient.mk _ ((B.basis U).of (algebraMap P[U.e] (B.obj U) x))) =
        Ideal.Quotient.mk _ (U.U.polynomial x)

/-- Paper: ADII Conjecture 10.8.2(3), p. 43. The decreasing ideals `K_n + cˢ B_ℋ`. -/
@[expose] def reducedBasis (U : ConstPresentation) (x : B.obj U) : Masullo.System (B.obj U) where
  level n := (B.basis U).level n ⊔ Ideal.span {x}
  anti _ _ hij := sup_le_sup_right ((B.basis U).anti hij) _

/-- Paper: ADII Conjecture 10.8.2(3), p. 43. The natural map
`B̂_ℋ → lim_n B_ℋ/(K_n + cˢ B_ℋ)`. -/
@[expose] def reductionMap (U : ConstPresentation) (x : B.obj U) :
    (B.basis U).limit →+* (B.reducedBasis U x).limit :=
  (B.basis U).map (B.reducedBasis U x) (RingHom.id _) id monotone_id
    (fun _ _ hy => Ideal.mem_comap.mpr (Ideal.mem_sup_left hy))

/-- Paper: ADII Conjecture 10.8.2(3), pp. 43–44 (TeX lines 3593–3608). For `c = h, t_m, [m]_q`
(`m ≥ 1`, with `t₁ = h`; for `[1]_q = 1` both sides vanish) and `s ≥ 1`, the completed
algebra has regular scalar `c` whenever `c` is a nonunit, and
`B̂_ℋ/ᴸcˢ ≃ Rlim_n B_ℋ/(K_n + cˢ B_ℋ)`.
Deviation: the equivalence is stated by the ordinary criterion: the natural map
`B̂_ℋ → lim_n B_ℋ/(K_n + cˢ)` is surjective with kernel `cˢ B̂_ℋ`. Under the regularity
clause this criterion gives the printed derived statement by `derived_reduction` (applied
with `ρ = (algebraMap P (B.obj U)).comp (algebraMap S P)`, `K = B.basis U`, `x = cˢ`); without
regularity it would not (e.g. `h` on `S/(h)` has a copy of `S/(h)` in degree `−1` of the
derived reduction, invisible to the ordinary quotient). -/
@[expose] def Fil3 : Prop :=
  ∀ (U : ConstPresentation) (c : S),
    (c = h ∨ ∃ m, 1 ≤ m ∧ (c = cycl m ∨ c = qInt m)) → ∀ s : ℕ, 1 ≤ s →
      (¬ IsUnit ((B.basis U).of (B.scalar U c)) →
        IsSMulRegular (B.basis U).limit ((B.basis U).of (B.scalar U c))) ∧
      Function.Surjective (B.reductionMap U (B.scalar U c ^ s)) ∧
      RingHom.ker (B.reductionMap U (B.scalar U c ^ s)) =
        Ideal.span {(B.basis U).of (B.scalar U c) ^ s}

-- TODO(paper-gap): ADII p. 44, Conjecture 10.8.2(3), last two sentences (TeX lines
-- 3604–3608): "At rational t_m-precision s = 1, 2, the completed nerves still have the
-- derived functions and transition between precisions specified in Conjecture 10.8.1. In
-- particular the topology must retain the first-order translation which computes the
-- Bockstein." This refers to the unformalized Conjecture 10.8.1(2); it is not stated.

end EnvelopeCandidate

section DerivedReduction

open CochainComplex.DerivedExtensionScalars Pretriangulated

/-- Paper: ADII Conjecture 10.8.2(3), pp. 43–44 (TeX lines 3593–3608; "a quotient of a complex by a
scalar denotes derived reduction", p. 43). The ordinary criterion computes the derived
reduction: for a decreasing system `K` on an `S`-algebra `A` (through `ρ`) and a scalar `x`
regular on `S`, if `ρ x` is regular on the completion `lim_n A/K_n` and the reduction map
`lim_n A/K_n → lim_n A/(K_n + (ρ x))` has kernel `(ρ x)`, then the derived reduction
`(lim_n A/K_n) ⊗ᴸ_S S/(x)` is the derived limit of the tower `A/(K_n + (ρ x))` in `D(S)`. -/
theorem derived_reduction {A : Type} [CommRing A] (ρ : S →+* A) (K : Masullo.System A) (x : S)
    (hx : IsSMulRegular S x)
    (hreg : IsSMulRegular K.limit (K.of (ρ x)))
    (hker : RingHom.ker (K.addIdealMap (Ideal.span {ρ x})) = Ideal.span {K.of (ρ x)}) :
    let J := K.addIdeal (Ideal.span {ρ x})
    let M := (ModuleCat.restrictScalars (K.of.comp ρ)).obj (ModuleCat.of K.limit K.limit)
    let sing := DerivedCategory.singleFunctor (ModuleCat.{0} S) 0
    let tower : ℕᵒᵖ ⥤ ModuleCat.{0} A :=
      Functor.ofOpSequence (X := fun n => ModuleCat.of A (A ⧸ J.level n))
        (fun n => ModuleCat.ofHom (Ideal.Quotient.factorₐ A (J.anti (Nat.le_succ n))).toLinearMap)
    IsDerivedLimit (tower ⋙ ModuleCat.restrictScalars ρ ⋙ sing)
      (((canonicalDerivedTensorProductFunctor S).obj (sing.obj M)).obj
        (sing.obj (ModuleCat.of S (S ⧸ Ideal.span {x})))) := by
  sorry

end DerivedReduction

/-- Paper: ADII §10.8, p. 44 (after Conjecture 10.8.2). A sufficient strictness condition for
scalar regularity: if `c` is regular on the uncompleted algebra and for each `n, s` there
is `N ≥ n` with `(K_N : cˢ) ⊂ K_n`, then `c` is regular on the completion. (The printed
regularity hypothesis is retained; the colon condition at `s = 1` alone already suffices, by
`Masullo.System.regular_of_colonShrinks`.) -/
theorem isSMulRegular_limit_of_colon {A : Type} [CommRing A] (K : Masullo.System A) {c : A}
    (hc : IsSMulRegular A c)
    (hK : ∀ n s : ℕ, ∃ N, n ≤ N ∧ (K.level N).colon {c ^ s} ≤ K.level n) :
    IsSMulRegular K.limit (K.of c) := by
  have hcol : K.ColonShrinks c := by
    intro r
    obtain ⟨N, hN, hle⟩ := hK r 1
    refine ⟨N, hN, fun x hx => hle ?_⟩
    rw [Submodule.mem_colon_singleton, pow_one, smul_eq_mul, mul_comm]
    exact hx
  exact K.regular_of_colonShrinks c hcol

section Sec10rColon

private def sec10r_twoSystem : Masullo.System ℤ where
  level n := Ideal.span {(2 : ℤ) ^ n}
  anti := antitone_nat_of_succ_le fun n =>
    Ideal.span_singleton_le_span_singleton.mpr ⟨2, pow_succ 2 n⟩

end Sec10rColon

/-- Paper: ADII §10.8, p. 44 (after Conjecture 10.8.2). Joint non-vacuity for
`isSMulRegular_limit_of_colon`: the `2`-adic system on `ℤ` (levels `(2^n)`) with `c = 2`
satisfies both hypotheses (take `N = n + s`), and its completion is nonzero. -/
theorem colon_sanity :
    ∃ (K : Masullo.System ℤ) (c : ℤ), c = 2 ∧ IsSMulRegular ℤ c ∧
      (∀ n s : ℕ, ∃ N, n ≤ N ∧ (K.level N).colon {c ^ s} ≤ K.level n) ∧
      K.of 1 ≠ 0 := by
  refine ⟨sec10r_twoSystem, 2, rfl, ?_, ?_, ?_⟩
  · exact fun x y hxy => mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hxy
  · intro n s
    refine ⟨n + s, Nat.le_add_right n s, fun x hx => ?_⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    refine Ideal.mem_span_singleton.mpr ⟨y, ?_⟩
    have h2 : (2 : ℤ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_right_cancel₀ h2
    rw [hy, pow_add]
    ring
  · intro h0
    have h1 := congrArg (fun z : sec10r_twoSystem.limit => z.val 1) h0
    have h2 : Ideal.Quotient.mk (sec10r_twoSystem.level 1) (1 : ℤ) = 0 := h1
    rw [Ideal.Quotient.eq_zero_iff_mem] at h2
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h2
    omega

section Sec10rHab

private theorem sec10r_h_dvd (r : ℕ) : h ∣ 1 - (Polynomial.X : S) ^ (r + 1) := by
  have h3 : (1 : S) - Polynomial.X ∣ 1 ^ (r + 1) - Polynomial.X ^ (r + 1) :=
    sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h3
  exact Dvd.dvd.trans ⟨-1, by rw [h]; ring⟩ h3

private theorem sec10r_h_ne_zero : h ≠ 0 := by
  rw [h]
  exact Polynomial.X_sub_C_ne_zero (1 : ℤ)

private theorem sec10r_colonShrinks_h : habiroSystem.ColonShrinks h := by
  intro r
  refine ⟨r + 1, Nat.le_succ r, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨u, hu⟩ := sec10r_h_dvd r
  refine Ideal.mem_span_singleton.mpr ⟨u * y, ?_⟩
  apply mul_left_cancel₀ sec10r_h_ne_zero
  rw [hy, a_succ, hu]
  ring

end Sec10rHab

/-- Paper: ADII Conjecture 10.8.2(3), pp. 43–44 (TeX lines 3593–3608). Joint non-vacuity of the
hypotheses of `derived_reduction` on an actual tower, with `ρ = RingHom.id S`,
`K = habiroSystem` (levels `(a_n)`) and `x = h`: `h` is regular on `S` and on Habiro's ring
`ℋ = lim_n S/(a_n)`, the reduction map `ℋ → lim_n S/(a_n, h)` has kernel `hℋ` (by
`Masullo.System.ker_addIdealMap_span`, since `a_{n+1} = −h · a_n · [n+1]_q` gives the colon
condition), and the quotient `ℋ/hℋ` is nonzero (evaluate at `q = 1`). -/
theorem derived_reduction_sanity :
    IsSMulRegular S h ∧ IsSMulRegular habiroSystem.limit (habiroSystem.of h) ∧
    RingHom.ker (habiroSystem.addIdealMap (Ideal.span {h})) =
      Ideal.span {habiroSystem.of h} ∧
    habiroSystem.of 1 ∉ Ideal.span {habiroSystem.of h} := by
  refine ⟨fun x y hxy => mul_left_cancel₀ sec10r_h_ne_zero hxy,
    habiroSystem.regular_of_colonShrinks h sec10r_colonShrinks_h,
    habiroSystem.ker_addIdealMap_span h sec10r_colonShrinks_h, ?_⟩
  intro hmem
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hmem
  have h1 := congrArg (fun z : habiroSystem.limit => z.val 1) hw
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (w.val 1)
  have h2 : Ideal.Quotient.mk (habiroSystem.level 1) (v * h) =
      Ideal.Quotient.mk (habiroSystem.level 1) 1 := by
    rw [map_mul, hv]
    exact h1
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h2
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp h2
  have h3 := congrArg (Polynomial.eval 1) hy
  rw [a_succ, a, Finset.prod_range_zero, h] at h3
  simp at h3

/-- Paper: ADII Conjectures 10.8.1(1) and 10.8.2, p. 43 (TeX lines 3544–3608). Consistency of the
represented clauses on an actual candidate: the primewise candidate (the fractional algebras
`B(P,J)` with the factorial ideals `H_n`) satisfies `Env1`, the indexed
`FunctorialBasis`, and `Fil1`–`Fil3` (by Theorem 3.3.2 and the cofinality of `H` with `G`).
This does not assert any conjecture: the cyclotomic clause Conjecture 10.8.1(2) is not
represented (see the `TODO(paper-gap)` notes). A candidate with all levels `⊤` passes the
input checks `primewise_functorial`, `point_pair` and `root_inputs` but fails `Fil1`, since
`⊤ ⊄ (a₁) = (1 − q)`. -/
theorem primewise_tests_sanity :
    let B := primewiseCandidate
    B.Env1 ∧ B.FunctorialBasis ∧ B.Fil1 ∧ B.Fil2 ∧ B.Fil3 := by
  sorry

/-- Paper: ADII Conjecture 10.8.1(3), p. 43 (TeX lines 3563–3575). Joint witness for the point
clauses of `Env3` on the primewise candidate: for the point `A = ℤ`, the empty presentation
`U` and a one-variable constant presentation `V` with the redundant label `T ↦ 0`, the empty
presentation computes `ℋ[0]`, and the substitution `U → V` adding `T` induces an isomorphism
of constructions, also after derived base change along `testPoint` (the test ring of
Theorem 10.6.3). Setting the first block to `0` contracts the augmented nerve. -/
theorem primewise_redundant_sanity :
    let B := primewiseCandidate
    ∃ (U₀ : ToricPresentation 0 (S ⊗[ℤ] pointZ.obj))
      (V : ToricPresentation 1 (S ⊗[ℤ] pointZ.obj))
      (hv : IsConstantPresentation pointZ V),
      V.ε (MvPolynomial.X 0) = 0 ∧
      let U := ConstPresentation.empty pointZ U₀
      let f := LabelledMap.addVariable U V hv (fun i => Fin.elim0 i)
      let g := totalMap (B.substitution f)
      Nonempty (presentationTotal (B.cech U) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
          (ModuleCat.of Habiro Habiro)) ∧
      IsIso g ∧
      IsIso ((CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0, 0, 0}
        testPoint).functor.map g) := by
  sorry


end Masullo.ADII.Hab
