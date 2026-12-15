module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Masullo.Supplement.HabiroTests.IntegralRootTests_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.6, p. 39 (TeX lines 3118–3246). Integral tests at intersecting cyclotomic
divisors: the ordinary numerator at orders two and six (Example 10.6.1), the full décalage
on the framed line (Proposition 10.6.1) and the obstruction to primitive décalage
(Proposition 10.6.2). Theorem 10.6.3 is in `Sec10k`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

/-! ### The point, the line and the residue point at `q = −1` -/

/-- Paper: ADII §10.6, p. 39. `ℤ` is smooth over itself. -/
theorem pointZ_smooth : _root_.Masullo.ADII.Affine.smoothRings (CommRingCat.of ℤ) := by
  change Algebra.Smooth ℤ ℤ
  exact { formallySmooth := inferInstance, finitePresentation := inferInstance }

/-- Paper: ADII §10.6, p. 39. The point `A = ℤ`. -/
@[expose] def pointZ : SmoothZ := ⟨CommRingCat.of ℤ, pointZ_smooth⟩

/-- Paper: ADII Propositions 10.6.1–10.6.2, p. 39. `ℤ[x]` is smooth over `ℤ`. -/
theorem lineZ_smooth : _root_.Masullo.ADII.Affine.smoothRings (CommRingCat.of (Polynomial ℤ)) := by
  change Algebra.Smooth ℤ (Polynomial ℤ)
  exact { formallySmooth := inferInstance, finitePresentation := inferInstance }

/-- Paper: ADII Propositions 10.6.1–10.6.2, p. 39. The affine line `A = ℤ[x]`. -/
@[expose] def lineZ : SmoothZ := ⟨CommRingCat.of (Polynomial ℤ), lineZ_smooth⟩

section LineRawSanity

open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings
open _root_.Masullo.ADII.Affine
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

/-- Paper: Complete Example I.3.1.3.2, p. 78. Joint witness for the labelled
raw class on the line: at `m = 2`, with a generating set `V` containing the label `x`, the
degree-zero cochain `X²` of the label `x` (a `t₂`-décalage cycle `x̃`) has distinct images
under the two points `x ↦ 0` and `x ↦ 1` after `− ⊗_{ℋ,ζ₂} k₂` (they are `0` and `1`), and
its Bockstein `β_{t₂}` stays nonzero after `− ⊗_{ℋ,ζ₂} k₂` (it corresponds to `dx ≠ 0`). -/
theorem line_raw_sanity (ν : Enlargement) :
    let k := CyclotomicField 2 ℚ
    let t := algebraMap S Habiro (cycl 2)
    let f := fun a : ℤ => (ObjectProperty.homMk
      (CommRingCat.ofHom (Polynomial.evalRingHom a)) : lineZ ⟶ pointZ)
    let reg := nerve_regular ν lineZ (by decide : 1 < 2) (isCyclOrQInt_cycl 2)
    ∃ (V : generatingSets lineZ.obj) (i : Fin V.val.card)
      (x : decalageCycles t E[ν,lineZ] 0),
      (V.val.equivFin.symm i).val = (Polynomial.X : S) ∧
      x.val = stageClass ν lineZ V 0 (labelPower ν lineZ V 0 2 0 i) ∧
      (1 : k) ⊗ₜ[Habiro,zetaHom 2] ((nerveArrow ν (f 0)).f 0 x.val) ≠
        (1 : k) ⊗ₜ[Habiro,zetaHom 2] ((nerveArrow ν (f 1)).f 0 x.val) ∧
      (1 : k) ⊗ₜ[Habiro,zetaHom 2]
        (bocksteinD t E[ν,lineZ] reg 0 (Submodule.Quotient.mk x)) ≠ 0 := by sorry

end LineRawSanity

/-- Paper: ADII Example 10.6.1, p. 39. The specialization `S → T`, `q ↦ −1`. -/
@[expose] def evalNegOne (T : Type) [CommRing T] : S →+* T :=
  Polynomial.eval₂RingHom (Int.castRingHom T) (-1)

/-- Paper: ADII Example 10.6.1, p. 39. `a_2(−1) = (1 + 1)(1 − 1) = 0`. -/
theorem evalNegOne_a (T : Type) [CommRing T] : evalNegOne T (a 2) = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, a_succ, map_mul, map_sub, map_one, map_pow, evalNegOne,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, neg_one_sq, sub_self, mul_zero]

/-- Paper: ADII Example 10.6.1, p. 39. The point `q ↦ −1` of `ℋ`. For `T = 𝔽₃` it is the
common residue point of the divisors `t₂ = q + 1` and `t₆ = q² − q + 1`. -/
@[expose] def negOneHom (T : Type) [CommRing T] : Habiro →+* T :=
  habiroPoint (evalNegOne T) 2 (evalNegOne_a T)

/-- Paper: ADII §10.6, p. 39. `Φ₂(q) = q + 1` and `Φ₆(q) = q² − q + 1` both vanish at `q = −1`
modulo `3`. -/
theorem cycl_two_six_eval_negOne :
    evalNegOne (ZMod 3) (cycl 2) = 0 ∧ evalNegOne (ZMod 3) (cycl 6) = 0 := by
  constructor
  · rw [cycl, Polynomial.cyclotomic_two, evalNegOne, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one, neg_add_cancel]
  · rw [cycl, Polynomial.cyclotomic_six, evalNegOne, Polynomial.coe_eval₂RingHom]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one]
    decide

/-! ### Example 10.6.1 -/

/-- Paper: ADII Example 10.6.1, p. 39. The presentation `S[T] → S`, `T ↦ 2`, of the point. -/
@[expose] def IsTwoPresentation (U : ToricPresentation 1 S) : Prop :=
  U.ε = MvPolynomial.aeval (fun _ : Fin 1 => (2 : S))

/-- Paper: ADII Example 10.6.1, p. 39. Non-vacuity: the presentation `T ↦ 2` exists. -/
theorem exists_twoPresentation : ∃ U : ToricPresentation 1 S, IsTwoPresentation U :=
  ToricPresentation.exists_of_eval (e := 1) (R := S) inferInstance
    (MvPolynomial.aeval (fun _ : Fin 1 => (2 : S)))
    (fun s => ⟨MvPolynomial.C s, by simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]⟩)

/-- Paper: ADII Example 10.6.1, p. 39 (TeX lines 3130–3157). Joint witness for the inputs of
`ord_two_prime_isUnit` at `m = 2`, `ℓ = 3`: the presentation `T ↦ 2` exists, `2` is a prime
power, `3` is prime and `3 ∤ 2(2² − 2)`. -/
theorem ord_two_inputs :
    ∃ U : ToricPresentation 1 S, IsTwoPresentation U ∧ IsPrimePow (2 : ℕ) ∧
      Nat.Prime 3 ∧ ¬ (3 : ℕ) ∣ 2 * (2 ^ 2 - 2) := by
  obtain ⟨U, hU⟩ := exists_twoPresentation
  exact ⟨U, hU, Nat.prime_two.isPrimePow, Nat.prime_three, by decide⟩

section Sec10jOrd

open _root_.Masullo.ADII.ToricPresentation in
private theorem sec10j_frac_spec {e : ℕ} (x : P[e]) {j : ℕ} (hj : 1 < j) :
    algebraMap S (Localization (commonDenominators e)) (cycl j) * frac x hj =
      algebraMap P[e] _ x := by
  rw [IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e)), frac,
    Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_spec' _ x ⟨_, cycl_mem_commonDenominators e hj⟩

private theorem sec10j_toric_adams_X {e : ℕ} (L : Ambient P[e]) (toric : L.IsToric) (i : Fin e)
    (m : ℕ) (hm : m ≠ 0) : L.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => rw [L.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := fun h0 => hm (by rw [h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    rw [← L.special.adams_adams, hb hb0, ← L.special.coe_adamsRingHom ha0, map_pow,
      L.special.coe_adamsRingHom ha0, ha ha0, ← pow_mul]

private theorem sec10j_toEnlarged_val {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (b : U.toAmbient.Bf U.J) :
    ((U.toEnlarged ν b : U.enlarged ν) : Localization (commonDenominators e)) =
      ToricPresentation.toCommon U b := rfl

private theorem sec10j_ofPν_val {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (f : P[e]) :
    ((ofPν U ν f : U.enlarged ν) : Localization (commonDenominators e)) =
      algebraMap P[e] _ f := by
  rw [ofPν, sec10j_toEnlarged_val, AlgHom.commutes]

private theorem sec10j_ofPν_var {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (i : Fin e) (m : ℕ) :
    ofPν U ν (MvPolynomial.X i ^ m - 2) = ofPν U ν (MvPolynomial.X i) ^ m - 2 := by
  rw [ofPν, ofPν, map_sub, map_sub, map_pow, map_pow, map_ofNat, map_ofNat]

private theorem sec10j_fractions {U : ToricPresentation 1 S} (hU : IsTwoPresentation U)
    {m j : ℕ} (hm : IsPrimePow m) (hj : TwoPrimes j) :
    ∃ u v : U.enlarged .ord,
      algebraMap S _ (cycl m) * u = ofPν U .ord (MvPolynomial.X 0 ^ m - 2) ∧
        algebraMap S _ (cycl j) * v = ofPν U .ord (MvPolynomial.X 0 - 2) := by
  have hU' : U.ε = MvPolynomial.aeval (fun _ : Fin 1 => (2 : S)) := hU
  have hf : (MvPolynomial.X 0 - 2 : P[1]) ∈ U.J := by
    refine (RingHom.mem_ker (f := U.ε.toRingHom)).mpr ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hU', map_sub, MvPolynomial.aeval_X,
      map_ofNat, sub_self]
  have hm0 : m ≠ 0 := hm.ne_zero
  have hψ : U.toAmbient.lambda.adams m (MvPolynomial.X 0 - 2 : P[1]) =
      MvPolynomial.X 0 ^ m - 2 := by
    have hX := sec10j_toric_adams_X U.toAmbient U.toric 0 m hm0
    rw [← U.toAmbient.special.coe_adamsRingHom hm0] at hX ⊢
    rw [map_sub, map_ofNat, hX]
  obtain ⟨b, hb⟩ := ToricPresentation.adams_frac_mem_range U hf hm
  refine ⟨U.toEnlarged .ord b, ⟨frac (MvPolynomial.X 0 - 2 : P[1]) hj.one_lt,
    Algebra.subset_adjoin (Or.inr ⟨_, hf, j, hj, rfl⟩)⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, sec10j_toEnlarged_val, hb,
      sec10j_frac_spec, hψ, sec10j_ofPν_val]
  · apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, sec10j_frac_spec, sec10j_ofPν_val]

private theorem sec10j_isUnit_natCast_quot {B : Type*} [CommRing B] {w T u v c : B} {m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : m ≠ 0) (hcop : Nat.Coprime ℓ (2 ^ m - 2))
    (h1 : w * u = T ^ m - 2) (h2 : (w ^ (ℓ - 1) + (ℓ : B) * c) * v = T - 2) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {w}) (ℓ : B)) := by
  have hw : Ideal.Quotient.mk (Ideal.span {w}) w = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self w)
  have e1 : Ideal.Quotient.mk (Ideal.span {w}) T ^ m = 2 := by
    have h := congrArg (Ideal.Quotient.mk (Ideal.span {w})) h1
    rw [map_mul, hw, zero_mul, map_sub, map_pow, map_ofNat] at h
    exact sub_eq_zero.mp h.symm
  have e2 : (ℓ : B ⧸ Ideal.span {w}) * (Ideal.Quotient.mk (Ideal.span {w}) c *
      Ideal.Quotient.mk (Ideal.span {w}) v) = Ideal.Quotient.mk (Ideal.span {w}) T - 2 := by
    have h := congrArg (Ideal.Quotient.mk (Ideal.span {w})) h2
    rw [map_mul, map_add, map_pow, hw, zero_pow (by omega), zero_add, map_mul, map_natCast,
      map_sub, map_ofNat] at h
    rw [← h, mul_assoc]
  have h3 : (ℓ : B ⧸ Ideal.span {w}) ∣
      Ideal.Quotient.mk (Ideal.span {w}) T ^ m - 2 ^ m :=
    (Dvd.intro _ e2).trans (sub_dvd_pow_sub_pow _ 2 m)
  rw [e1] at h3
  have hd : (ℓ : B ⧸ Ideal.span {w}) ∣ ((2 ^ m - 2 : ℕ) : B ⧸ Ideal.span {w}) := by
    rw [Nat.cast_sub (Nat.le_self_pow hm 2), Nat.cast_pow, Nat.cast_ofNat]
    exact (dvd_sub_comm).mp h3
  have hc : IsCoprime (ℓ : B ⧸ Ideal.span {w}) ((2 ^ m - 2 : ℕ) : B ⧸ Ideal.span {w}) := by
    have h := (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom (B ⧸ Ideal.span {w}))
    simpa only [eq_intCast, Int.cast_natCast] using h
  rw [map_natCast]
  exact hc.isUnit_of_dvd' dvd_rfl hd

private theorem sec10j_twoPrimes_mul {m ℓ : ℕ} (hm : IsPrimePow m) (hℓ : ℓ.Prime)
    (hℓm : ¬ ℓ ∣ m) : TwoPrimes (m * ℓ) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hm
  have hp' : p.Prime := hp.nat_prime
  have hne : p ≠ ℓ := fun h => hℓm (h ▸ dvd_pow_self p hk.ne')
  rw [TwoPrimes, Nat.primeFactors_mul (pow_ne_zero k hp'.ne_zero) hℓ.ne_zero,
    Nat.primeFactors_prime_pow hk.ne' hp', hℓ.primeFactors, ← Finset.insert_eq,
    Finset.card_pair hne]

private theorem sec10j_cycl_mul_prime {m ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) :
    ∃ g : S, cycl (m * ℓ) = cycl m ^ (ℓ - 1) + (ℓ : S) * g := by
  have := Fact.mk hℓ
  have hmod : (cycl (m * ℓ)).map (Int.castRingHom (ZMod ℓ)) =
      ((cycl m).map (Int.castRingHom (ZMod ℓ))) ^ (ℓ - 1) := by
    rw [cycl, cycl, Polynomial.map_cyclotomic_int, Polynomial.map_cyclotomic_int]
    exact Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod ℓ) hℓm
  have hdvd : Polynomial.C ((ℓ : ℕ) : ℤ) ∣ cycl (m * ℓ) - cycl m ^ (ℓ - 1) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod ℓ)),
      ← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_pow, hmod, sub_self,
      Polynomial.coeff_zero]
  obtain ⟨g, hg⟩ := hdvd
  rw [map_natCast] at hg
  exact ⟨g, by rw [← hg, add_sub_cancel]⟩

private theorem sec10j_ord_isUnit {U : ToricPresentation 1 S} (hU : IsTwoPresentation U)
    {m ℓ : ℕ} (hm : IsPrimePow m) (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (hℓ2 : ¬ ℓ ∣ 2 ^ m - 2) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap S (U.enlarged .ord) (cycl m)})
      (ℓ : U.enlarged .ord)) := by
  obtain ⟨u, v, hu, hv⟩ := sec10j_fractions hU hm (sec10j_twoPrimes_mul hm hℓ hℓm)
  obtain ⟨g, hg⟩ := sec10j_cycl_mul_prime hℓ hℓm
  rw [sec10j_ofPν_var] at hu
  have hv' := hv
  rw [hg, map_add, map_pow, map_mul, map_natCast, ← pow_one (MvPolynomial.X 0 : P[1]),
    sec10j_ofPν_var, pow_one] at hv'
  exact sec10j_isUnit_natCast_quot hℓ.two_le hm.ne_zero
    ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓ2) hu hv'

end Sec10jOrd

/-- Paper: ADII Example 10.6.1, p. 39. For `T ↦ 2`, `B^ord` contains `u, v` with
`(q + 1)u = T² − 2` and `t₆ v = T − 2`. -/
theorem ord_two_fractions {U : ToricPresentation 1 S} (hU : IsTwoPresentation U) :
    ∃ u v : U.enlarged .ord,
      algebraMap S _ (cycl 2) * u = ofPν U .ord (MvPolynomial.X 0 ^ 2 - 2) ∧
        algebraMap S _ (cycl 6) * v = ofPν U .ord (MvPolynomial.X 0 - 2) :=
  sec10j_fractions hU Nat.prime_two.isPrimePow twoPrimes_six

/-- Paper: ADII Example 10.6.1, p. 39. At `q = −1` these equations give `T² = 2` and
`T = 2 + 3v`, whence `1 = 3(1 + 4v + 3v²)`: the integer `3` is a unit in `B^ord/t₂`. -/
theorem ord_two_three_isUnit {U : ToricPresentation 1 S} (hU : IsTwoPresentation U) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap S (U.enlarged .ord) (cycl 2)})
      (3 : U.enlarged .ord)) := by
  have h := sec10j_ord_isUnit hU Nat.prime_two.isPrimePow Nat.prime_three (by decide)
    (by decide)
  rwa [Nat.cast_ofNat] at h

/-- Paper: ADII Example 10.6.1, p. 39. More generally, at `m = p^a` a prime `ℓ ∤ m(2^m − 2)`
gives the same obstruction in residue characteristic `ℓ`: for `T ↦ 2` the integer `ℓ` is a
unit in `B^ord/t_m`. -/
theorem ord_two_prime_isUnit {U : ToricPresentation 1 S} (hU : IsTwoPresentation U) {m : ℕ}
    (hm : IsPrimePow m) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m * (2 ^ m - 2)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap S (U.enlarged .ord) (cycl m)})
      (ℓ : U.enlarged .ord)) :=
  sec10j_ord_isUnit hU hm hℓ (fun h => hℓm (h.mul_right _)) (fun h => hℓm (h.mul_left _))

/-- Paper: ADII Example 10.6.1, p. 39. For a prime `ℓ ∤ m`,
`Φ_{mℓ}(q) ≡ Φ_m(q)^{ℓ−1} (mod ℓ)`. -/
theorem cycl_mul_prime_mod {m ℓ : ℕ} (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) :
    (cycl (m * ℓ)).map (Int.castRingHom (ZMod ℓ)) =
      ((cycl m).map (Int.castRingHom (ZMod ℓ))) ^ (ℓ - 1) := by
  have := Fact.mk hℓ
  rw [cycl, cycl, Polynomial.map_cyclotomic_int, Polynomial.map_cyclotomic_int]
  exact Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod ℓ) hℓm

/-- Paper: ADII Example 10.6.1, p. 39 (TeX lines 3149–3157). The Adams numerator repairs this
congruence: in characteristic `ℓ`, `ψ^{mℓ}(f) ≡ ψ^m(f)^ℓ` for constant toric presentations,
for every `f ∈ P` and `m = p^a` as in the example. No restriction on `f` is printed or needed:
for a toric presentation the congruence holds for every polynomial by Frobenius (a constant
presentation only fixes the evaluation of the variables; e.g. for `T ↦ 2` the ideal still
contains `q(T − 2)`, which has non-integer coefficients). -/
theorem adams_mul_prime_congr {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) {m : ℕ} (hm : IsPrimePow m) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (f : P[e]) :
    U.toAmbient.lambda.adams (m * ℓ) f - (U.toAmbient.lambda.adams m f) ^ ℓ ∈
      Ideal.span {(ℓ : P[e])} := by
  have _ := hm
  rw [Ideal.mem_span_singleton, mul_comm m ℓ, ← U.toAmbient.special.adams_adams]
  exact U.toAmbient.lambda.natCast_dvd_adams_sub_pow hℓ _

-- Note: ADII p. 39 (Example 10.6.1, last sentence, TeX line 3157): "Higher congruences
-- remain to be checked." This is not a manuscript gap but a forward signpost: Theorem 10.6.3
-- (p. 40, `Sec10k.lean`) checks the next congruence. No separate claim is stated here.

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: ADII Example 10.6.1, p. 39. The same calculation applies in every simplicial degree
and after adjoining further labels, so the terms of the Bockstein for `[2]_q = t₂` are
uniquely `3`-divisible and its derived reduction modulo `3` vanishes: for the global nerve
of the point built from `B̂^ord`, `(Lη_{t₂} C_ord(ℤ)) ⊗ᴸ_ℋ 𝔽₃ = 0`, with `𝔽₃` an
`ℋ`-algebra through `q ↦ −1`. -/
theorem ord_point_decalage_mod_three {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData .ord) pointZ) C)
    (hL : IsLEta (algebraMap S Habiro (cycl 2)) C L) :
    IsZero (derivedBaseChange (negOneHom (ZMod 3)) L) := by
  sorry

/-- Paper: ADII Example 10.6.1, p. 39. Consequently the integral comparison fails for `B^ord`
at order two on the point, whose de Rham complex reduces to `𝔽₃[0]` modulo `3`:
`(Lη_{[2]_q} C_ord(ℤ)) ⊗ᴸ_ℋ O₂` is not the de Rham complex of `O₂ = ℤ`. -/
theorem ord_point_comparison_fails {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData .ord) pointZ) C)
    (hL : IsLEta (algebraMap S Habiro (qInt 2)) C L) :
    IsEmpty (derivedBaseChange (zetaOHom 2) L ≅ deRhamOver (Om 2) pointZ) := by
  sorry

section Sec10jQInt

private theorem sec10j_qInt_comp (a g : ℕ) :
    (qInt a).comp (Polynomial.X ^ g) = ∑ i ∈ Finset.range a, ((Polynomial.X : S) ^ g) ^ i := by
  rw [qInt_eq_sum, Polynomial.sum_comp]
  simp only [Polynomial.pow_comp, Polynomial.X_comp]

private theorem sec10j_evalZetaO_X (m : ℕ) [NeZero m] :
    evalZetaO m Polynomial.X = zetaO m := by
  rw [evalZetaO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem sec10j_evalZetaO_qInt_comp (m a g : ℕ) [NeZero m] :
    evalZetaO m ((qInt a).comp (Polynomial.X ^ g)) =
      ∑ i ∈ Finset.range a, (zetaO m ^ g) ^ i := by
  rw [sec10j_qInt_comp, map_sum]
  simp only [map_pow, sec10j_evalZetaO_X]

private theorem sec10j_zetaO_isPrimitiveRoot (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (zetaO m) m :=
  IsPrimitiveRoot.of_map_of_injective (f := (Om m).val) (zeta_isPrimitiveRoot m)
    Subtype.val_injective

private theorem sec10j_geom_isUnit {A : Type*} [CommRing A] [IsDomain A] {η : A} {n k : ℕ}
    (hη : IsPrimitiveRoot η n) (hn : 1 < n) (hk : Nat.Coprime k n) :
    IsUnit (∑ i ∈ Finset.range k, η ^ i) := by
  obtain ⟨k', -, hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk hn
  have h1 : η ^ (k * k') = η := by
    conv_lhs => rw [← Nat.div_add_mod (k * k') n, hk', pow_add, pow_mul, hη.pow_eq_one,
      one_pow, one_mul, pow_one]
  have hne : η - 1 ≠ 0 := sub_ne_zero.mpr (hη.ne_one hn)
  refine IsUnit.of_mul_eq_one (∑ j ∈ Finset.range k', (η ^ k) ^ j) ?_
  apply mul_right_cancel₀ hne
  rw [one_mul, mul_right_comm, geom_sum_mul, mul_comm, geom_sum_mul, ← pow_mul, h1]

private theorem sec10j_qInt_ne_zero {m : ℕ} (hm : 0 < m) : qInt m ≠ 0 := by
  intro h0
  have h := geom_sum_mul (Polynomial.X : S) m
  rw [← qInt_eq_sum, h0, zero_mul] at h
  exact Polynomial.X_pow_sub_C_ne_zero hm (1 : ℤ) (by rw [map_one]; exact h.symm)

end Sec10jQInt

/-! ### Proposition 10.6.1 -/

/-- Paper: ADII Proposition 10.6.1, p. 39. The polynomial Aomoto–Jackson complex
`S[x] → S[x] dx`, `x^r ↦ [r]_q x^{r−1} dx`, of the standard line over `S`, in degrees
`0, 1`. The one-forms `S[x] dx` are identified with `S[x]` through the coefficient of `dx`. -/
@[expose] def aomotoJackson : CochainComplex (ModuleCat.{0} S) ℤ :=
  HomologicalComplex.double (ModuleCat.ofHom (jacksonPolynomial (0 : Fin 1)))
    (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

/-- Paper: ADII Proposition 10.6.1, p. 39. Non-vacuity of the hypothesis of
`framedLine_decalage`: the décalage of the Aomoto–Jackson complex exists. -/
theorem exists_isLEta_aomotoJackson (m : ℕ) [NeZero m] :
    ∃ L, IsLEta (qInt m) (DerivedCategory.Q.obj aomotoJackson) L :=
  exists_isLEta (IsRegular.of_ne_zero (sec10j_qInt_ne_zero (NeZero.pos m))).left _

/-- Paper: ADII Proposition 10.6.1, p. 39. The full décalage on a framed line: for all
`m ≥ 1`, the specialization at `ζ_m` of `Lη_{[m]_q}` of the polynomial Aomoto–Jackson
complex is integrally isomorphic in `D(O_m)` to the de Rham complex of `O_m[y]`. -/
theorem framedLine_decalage (m : ℕ) [NeZero m] {L : DerivedCategory (ModuleCat.{0} S)}
    (hL : IsLEta (qInt m) (DerivedCategory.Q.obj aomotoJackson) L) :
    Nonempty (derivedBaseChange (evalZetaO m) L ≅ deRhamOver (Om m) lineZ) := by
  sorry

/-- Paper: ADII Proposition 10.6.1 (proof), p. 39. `[ma]_q = [m]_q [a]_{q^m}`. -/
theorem qInt_mul (m n : ℕ) : qInt (m * n) = qInt m * (qInt n).comp (Polynomial.X ^ m) := by
  have hX : (Polynomial.X - 1 : S) ≠ 0 := by
    have := Polynomial.X_sub_C_ne_zero (1 : ℤ)
    rwa [map_one] at this
  apply mul_right_cancel₀ hX
  rw [sec10j_qInt_comp, qInt_eq_sum (m * n), geom_sum_mul, qInt_eq_sum m, mul_right_comm,
    geom_sum_mul, mul_comm (Polynomial.X ^ m - 1 : S), geom_sum_mul, pow_mul]

/-- Paper: ADII Proposition 10.6.1 (proof), p. 39. For `r = ma` the new differential
`[r]_q/[m]_q = [a]_{q^m}` has value `a` at `ζ_m`. -/
theorem evalZetaO_qInt_comp (m n : ℕ) [NeZero m] :
    evalZetaO m ((qInt n).comp (Polynomial.X ^ m)) = n := by
  rw [sec10j_evalZetaO_qInt_comp, (sec10j_zetaO_isPrimitiveRoot m).pow_eq_one]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Paper: ADII Proposition 10.6.1 (proof), p. 39. For `m ∤ r`, with `g = gcd(m, r)`, the new
differential `[r]_q/[g]_q = [r/g]_{q^g}` is a unit at `ζ_m`: these weights are
contractible over `O_m`. -/
theorem evalZetaO_qInt_unit (m : ℕ) [NeZero m] {r : ℕ} (hr : 0 < r) (hmr : ¬ m ∣ r) :
    ∃ u : Om m, IsUnit u ∧ evalZetaO m (qInt r) = u * evalZetaO m (qInt (Nat.gcd m r)) := by
  have _ := hr
  have hm : 0 < m := NeZero.pos m
  have hg : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_left r hm
  have hgm : Nat.gcd m r * (m / Nat.gcd m r) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m r)
  have hgr : Nat.gcd m r * (r / Nat.gcd m r) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right m r)
  have h1 : 1 < m / Nat.gcd m r := by
    by_contra hle
    have hcases : m / Nat.gcd m r = 0 ∨ m / Nat.gcd m r = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (not_lt.mp hle)
    rcases hcases with h0 | h0
    · rw [h0, mul_zero] at hgm
      omega
    · rw [h0, mul_one] at hgm
      exact hmr (hgm ▸ Nat.gcd_dvd_right m r)
  refine ⟨evalZetaO m ((qInt (r / Nat.gcd m r)).comp (Polynomial.X ^ Nat.gcd m r)), ?_, ?_⟩
  · rw [sec10j_evalZetaO_qInt_comp]
    exact sec10j_geom_isUnit ((sec10j_zetaO_isPrimitiveRoot m).pow hm hgm.symm) h1
      (Nat.coprime_div_gcd_div_gcd hg).symm
  · rw [← map_mul, mul_comm, ← qInt_mul, hgr]

-- Not formalized: the remark after Proposition 10.6.1 (p. 39, TeX lines 3187–3194) on the
-- same computation for the torus over `ℤ[q, q⁻¹]` with the basis `x^r dlog x`.

/-! ### Proposition 10.6.2 -/

section Sec10jFour

private theorem sec10j_cycl_four : cycl 4 = Polynomial.X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
  rw [cycl, show (4 : ℕ) = 2 ^ (1 + 1) from rfl, h, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, pow_one, add_comm]

private theorem sec10j_ker_evalNegOne_four :
    RingHom.ker (evalNegOne (ZMod 4)) = Ideal.span {cycl 4 ^ 2, Polynomial.X + 1} := by
  have hX : evalNegOne (ZMod 4) Polynomial.X = -1 := by
    rw [evalNegOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hC : ∀ n : ℤ, evalNegOne (ZMod 4) (Polynomial.C n) = (n : ZMod 4) := fun n => by
    rw [evalNegOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eq_intCast]
  have h4 : (4 : S) ∈ Ideal.span {cycl 4 ^ 2, Polynomial.X + 1} := by
    have h : (4 : S) = 1 * cycl 4 ^ 2 +
        (-(Polynomial.X - 1) * ((Polynomial.X + 1) * (Polynomial.X - 1) + 4)) *
          (Polynomial.X + 1) := by
      rw [sec10j_cycl_four]
      ring
    rw [h]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hdiv := Polynomial.modByMonic_add_div f (Polynomial.X - Polynomial.C (-1 : ℤ))
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
    have hXC : (Polynomial.X - Polynomial.C (-1 : ℤ) : S) = Polynomial.X + 1 := by
      rw [map_neg, map_one, sub_neg_eq_add]
    rw [hXC] at hdiv
    rw [← hdiv, map_add, map_mul, map_add, map_one, hX, neg_add_cancel, zero_mul, add_zero,
      hC, ZMod.intCast_zmod_eq_zero_iff_dvd] at hf
    obtain ⟨c, hc⟩ := hf
    rw [← hdiv, hc]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have : (Polynomial.C (((4 : ℕ) : ℤ) * c) : S) = Polynomial.C c * 4 := by
      rw [map_mul, mul_comm]
      rfl
    rw [this]
    exact Ideal.mul_mem_left _ _ h4
  · rw [Ideal.span_le]
    intro f hf
    rcases hf with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker, sec10j_cycl_four, map_pow, map_add, map_pow, hX,
        map_one]
      decide
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_add, hX, map_one, neg_add_cancel]

end Sec10jFour

/-- Paper: ADII Proposition 10.6.2 (proof), p. 39. With `g = q + 1` and `t = q² + 1`,
`S/(t², g) = ℤ/4`. -/
theorem quotient_cycl_four_sq : Nonempty (S ⧸ Ideal.span {cycl 4 ^ 2, Polynomial.X + 1} ≃+* ZMod 4) := by
  have hsurj : Function.Surjective (evalNegOne (ZMod 4)) := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨Polynomial.C n, by
      rw [evalNegOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eq_intCast]⟩
  have hker : RingHom.ker (evalNegOne (ZMod 4)) =
      Ideal.span {cycl 4 ^ 2, Polynomial.X + 1} := sec10j_ker_evalNegOne_four
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)⟩

/-- Paper: ADII Proposition 10.6.2, p. 39. Joint non-vacuity of all three hypotheses of
`primitive_decalage_obstruction`: by Proposition 10.1.1 the complex `C_ℋ(ℤ[x])` has the
framed Taylor comparison, and it has a décalage `L` by the regular scalar `Φ₄`. -/
theorem primitive_decalage_hypotheses :
    ∃ C T L : DerivedCategory (ModuleCat.{0} Habiro), IsTaylorCompletion C T ∧
      Nonempty (T ≅ taylorRestrictedCochains lineZ) ∧
      IsLEta (algebraMap S Habiro (cycl 4)) C L := by
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (derivedTotal habiroData lineZ)
  obtain ⟨T, hT⟩ := exists_isTaylorCompletion C
  obtain ⟨L, hL⟩ := exists_isLEta
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨4, by norm_num, rfl⟩)).left C
  exact ⟨C, T, L, hT, taylor_comparison lineZ hC hT, hL⟩

/-- Paper: ADII Proposition 10.6.2, p. 39. An obstruction to primitive décalage: on the affine
line, no complex `C` over `ℋ` with the framed Taylor comparison of Proposition 10.1.1,
`Rlim_s (C ⊗ᴸ_ℋ ℋ/hˢ) ≃ 𝒦(ℤ[x])`, satisfies
`(Lη_{Φ₄} C) ⊗ᴸ_ℋ ℤ[i] ≃ Ω^•_{ℤ[i][x]/ℤ[i]}`, where `ℤ[i] = O₄`. -/
theorem primitive_decalage_obstruction {C T L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hT : IsTaylorCompletion C T) (hTK : Nonempty (T ≅ taylorRestrictedCochains lineZ))
    (hL : IsLEta (algebraMap S Habiro (cycl 4)) C L) :
    IsEmpty (derivedBaseChange (zetaOHom 4) L ≅ deRhamOver (Om 4) lineZ) := by
  sorry

end Masullo.ADII.Hab
