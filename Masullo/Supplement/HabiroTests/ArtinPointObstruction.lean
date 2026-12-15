module

public import Masullo.Supplement.HabiroTests.IntegralRootTests
public import Mathlib.RingTheory.AdjoinRoot
import Masullo.Supplement.HabiroTests.ArtinPointObstruction_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.6, p. 40 (TeX lines 3247–3363). The Adams numerator on the point:
Theorem 10.6.3, its Artinian test ring and the `3`-bound (10.6.1). -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### The Artinian test ring -/

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The Artinian local test ring
`R = (ℤ/3⁸)[λ]/(λ² + 3)`. -/
@[expose] def testRing : Type := AdjoinRoot (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The ring structure of the test ring. -/
instance instCommRingTestRing : CommRing testRing :=
  inferInstanceAs (CommRing (AdjoinRoot (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))))

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The element `λ`, with `λ² = −3`. -/
@[expose] def lam : testRing := AdjoinRoot.root (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. `λ² = −3`. -/
theorem lam_sq : lam ^ 2 = -3 := by
  have h : AdjoinRoot.mk (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))
      (Polynomial.X ^ 2 + 3) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_pow, AdjoinRoot.mk_X, map_ofNat] at h
  exact eq_neg_of_add_eq_zero_left h

section Sec10kTestRing

private theorem sec10k_three_pow_eight : (3 : testRing) ^ 8 = 0 := by
  have h : AdjoinRoot.of (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))
      ((3 ^ 8 : ℕ) : ZMod (3 ^ 8)) = 0 := by
    rw [ZMod.natCast_self, map_zero]
  rw [map_natCast, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private theorem sec10k_monic :
    (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8))).Monic := by
  have h3 : (3 : Polynomial (ZMod (3 ^ 8))) = Polynomial.C 3 := (map_ofNat Polynomial.C 3).symm
  rw [h3]
  exact Polynomial.monic_X_pow_add_C _ (by norm_num)

end Sec10kTestRing

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. In the test ring `λ¹⁶ = 0`. -/
theorem lam_pow_sixteen : lam ^ 16 = 0 := by
  calc lam ^ 16 = (lam ^ 2) ^ 8 := by ring
    _ = 3 ^ 8 := by rw [lam_sq]; ring
    _ = 0 := sec10k_three_pow_eight

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. Nontriviality: `3⁷ ≠ 0` in the test ring.
(The paper writes "length R" without giving a number; the length `16` follows from rank two
over `ℤ/3⁸` with residue field `𝔽₃`, and is not stated here.) -/
theorem three_pow_seven_ne_zero : (3 : testRing) ^ 7 ≠ 0 := by
  intro h
  have : Fact (1 < 3 ^ 8) := ⟨by norm_num⟩
  have h3 : ((3 ^ 7 : ℕ) : ZMod (3 ^ 8)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    norm_num
  have hC : Polynomial.C ((3 ^ 7 : ℕ) : ZMod (3 ^ 8)) ≠ 0 := by
    rwa [Ne, Polynomial.C_eq_zero]
  have hmk : AdjoinRoot.mk (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))
      (Polynomial.C ((3 ^ 7 : ℕ) : ZMod (3 ^ 8))) = 0 := by
    rw [AdjoinRoot.mk_C, map_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact h
  rw [AdjoinRoot.mk_eq_zero] at hmk
  refine sec10k_monic.not_dvd_of_degree_lt hC ?_ hmk
  have h3' : (3 : Polynomial (ZMod (3 ^ 8))) = Polynomial.C 3 := (map_ofNat Polynomial.C 3).symm
  rw [Polynomial.degree_C h3, h3', Polynomial.degree_X_pow_add_C (by norm_num)]
  norm_num

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The test ring as an `S`-algebra, `q = λ − 1`. -/
@[expose] def testHom : S →+* testRing := Polynomial.eval₂RingHom (Int.castRingHom _) (lam - 1)

section Sec10kTestHom

private theorem sec10k_testHom_X : testHom Polynomial.X = lam - 1 := by
  rw [testHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem sec10k_qInt_six : qInt 6 = cycl 2 * (cycl 3 * cycl 6) := by
  have hd : (6 : ℕ).divisors.erase 1 = {2, 3, 6} := by decide
  rw [qInt_eq_prod_cycl (by norm_num : 0 < 6), hd,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]

private theorem sec10k_cycl_six : cycl 6 = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  have key : cycl 2 * (cycl 3 * cycl 6) =
      cycl 2 * (cycl 3 * (Polynomial.X ^ 2 - Polynomial.X + 1)) := by
    rw [← sec10k_qInt_six, qInt_eq_sum, cycl, cycl, Polynomial.cyclotomic_two,
      Polynomial.cyclotomic_three]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  exact mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero 3 ℤ)
    (mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero 2 ℤ) key)

end Sec10kTestHom

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. `t₂ = λ`. -/
theorem testHom_cycl_two : testHom (cycl 2) = lam := by
  rw [cycl, Polynomial.cyclotomic_two, map_add, map_one, sec10k_testHom_X]
  ring

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. `t₆ = λ³`. -/
theorem testHom_cycl_six : testHom (cycl 6) = lam ^ 3 := by
  rw [sec10k_cycl_six, map_add, map_sub, map_pow, map_one, sec10k_testHom_X]
  linear_combination (1 - lam) * lam_sq

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. `t₃ = −2 − λ`. -/
theorem testHom_cycl_three : testHom (cycl 3) = -2 - lam := by
  rw [cycl, Polynomial.cyclotomic_three, map_add, map_add, map_pow, map_one, sec10k_testHom_X]
  linear_combination lam_sq

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. `D = [6]_q = t₂ t₃ t₆ = 9(−2 − λ)`. -/
theorem testHom_qInt_six : testHom (qInt 6) = 9 * (-2 - lam) := by
  rw [sec10k_qInt_six, map_mul, map_mul, testHom_cycl_two, testHom_cycl_three, testHom_cycl_six]
  linear_combination (-2 - lam) * (lam ^ 2 - 3) * lam_sq

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. In particular `D⁴ = 0` on the test ring. -/
theorem testHom_qInt_six_pow_four : testHom (qInt 6) ^ 4 = 0 := by
  rw [testHom_qInt_six]
  calc (9 * (-2 - lam)) ^ 4 = 3 ^ 8 * (-2 - lam) ^ 4 := by ring
    _ = 0 := by rw [sec10k_three_pow_eight, zero_mul]

section Sec10kLocal

/-- The structure map `ℤ/3⁸ → R` of the test ring. -/
private def sec10k_of : ZMod (3 ^ 8) →+* testRing :=
  AdjoinRoot.of (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))

private theorem sec10k_exists_decomp (x : testRing) :
    ∃ (c : ZMod (3 ^ 8)) (y : testRing),
      x = sec10k_of c + lam * y := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨p.coeff 0, AdjoinRoot.mk _ p.divX, ?_⟩
  have hp : AdjoinRoot.mk (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8))) p =
      AdjoinRoot.mk _ (p.divX * Polynomial.X + Polynomial.C (p.coeff 0)) := by
    rw [Polynomial.divX_mul_X_add]
  rw [hp, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_comm, mul_comm]
  rfl

end Sec10kLocal

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The test ring is local. (The paper also
identifies the maximal ideal as `(λ)` and the residue field as `k = R/(λ) = 𝔽₃`; those
identifications are not stated here.) -/
theorem testRing_isLocalRing : IsLocalRing testRing := by
  have : Nontrivial testRing := ⟨⟨3 ^ 7, 0, three_pow_seven_ne_zero⟩⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨c, y, rfl⟩ := sec10k_exists_decomp x
  have hnil : IsNilpotent (lam * y) :=
    (Commute.all lam y).isNilpotent_mul_right ⟨16, lam_pow_sixteen⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hc | hc
  · left
    exact IsNilpotent.isUnit_add_left_of_commute hnil (hc.map _) (Commute.all _ _)
  · right
    have h1 : 1 - (sec10k_of c + lam * y) = sec10k_of (1 - c) + -(lam * y) := by
      rw [map_sub, map_one]
      ring
    rw [h1]
    exact IsNilpotent.isUnit_add_left_of_commute hnil.neg (hc.map _) (Commute.all _ _)

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The test ring is Artinian (it is finite). -/
theorem testRing_isArtinianRing : IsArtinianRing testRing := by
  have hfin : Module.Finite (ZMod (3 ^ 8))
      (AdjoinRoot (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))) :=
    sec10k_monic.finite_adjoinRoot
  have hF : Finite (AdjoinRoot (Polynomial.X ^ 2 + 3 : Polynomial (ZMod (3 ^ 8)))) :=
    Module.finite_of_finite (ZMod (3 ^ 8))
  have : Finite testRing := hF
  exact isArtinian_of_finite

section Sec10kA

private theorem sec10k_lam_pow_dvd (n : ℕ) : lam ^ n ∣ testHom (a (2 * n)) := by
  induction n with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have h1 : a (2 * (n + 1)) = a (2 * n) * (1 - Polynomial.X ^ (2 * n + 1)) *
        (1 - Polynomial.X ^ (2 * (n + 1))) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, a_succ, a_succ]
    have h2 : lam ∣ testHom (1 - Polynomial.X ^ (2 * (n + 1))) := by
      rw [map_sub, map_one, map_pow, sec10k_testHom_X, pow_mul]
      have h3 : (1 : testRing) - (lam - 1) ^ 2 ∣ 1 ^ (n + 1) - ((lam - 1) ^ 2) ^ (n + 1) :=
        sub_dvd_pow_sub_pow _ _ _
      rw [one_pow] at h3
      exact Dvd.dvd.trans ⟨2 - lam, by ring⟩ h3
    rw [h1, map_mul, map_mul, pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_left ih _) h2

end Sec10kA

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. Since `t₂ = λ` and `λ¹⁶ = 0`, the scalar
`a₃₂`, which contains `t₂¹⁶`, vanishes on the test ring. -/
theorem testHom_a : testHom (a 32) = 0 := by
  obtain ⟨c, hc⟩ := sec10k_lam_pow_dvd 16
  have h32 : (32 : ℕ) = 2 * 16 := rfl
  rw [h32, hc, lam_pow_sixteen, zero_mul]

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The test ring as an `ℋ`-algebra. Since
`ℋ/D⁴ = S/D⁴`, base change from `S` and from `ℋ` agree on it. -/
@[expose] def testPoint : Habiro →+* testRing := habiroPoint testHom 32 testHom_a

/-! ### The vanishing of `3` -/

section Sec10kThree

open scoped TensorProduct

/-- The computation of Theorem 10.6.3: `(2 + λu)³ = 2 + λ³v` with `λ² = −3` nilpotent
forces `3 = 0`. -/
private theorem sec10k_three_eq_zero_of {A : Type*} [CommRing A] {l u v T : A}
    (hl : l ^ 2 = -3) (hnil : IsNilpotent l) (hu : l * u = T ^ 2 - 2)
    (hv : l ^ 3 * v = T ^ 6 - 2) : (3 : A) = 0 := by
  have hunit : IsUnit (-1 + l * (4 * u + 2 * l * u ^ 2 - (u ^ 3 - v) - l)) :=
    IsNilpotent.isUnit_add_left_of_commute
      ((Commute.all _ _).isNilpotent_mul_right hnil) isUnit_one.neg (Commute.all _ _)
  have key : (3 : A) * (-1 + l * (4 * u + 2 * l * u ^ 2 - (u ^ 3 - v) - l)) = 0 := by
    linear_combination ((2 + l * u) ^ 2 + (2 + l * u) * T ^ 2 + T ^ 4) * hu - hv +
      (-3 - l * u ^ 3 + l * v) * hl
  exact hunit.mul_left_eq_zero.mp key

/-- The same computation after base change of an arbitrary `S`-algebra to the test ring. -/
private theorem sec10k_tensor_three {L : Type*} [CommRing L] [Algebra S L] {u v T : L}
    (hu : algebraMap S L (cycl 2) * u = T ^ 2 - 2)
    (hv : algebraMap S L (cycl 6) * v = T ^ 6 - 2) :
    letI := testHom.toAlgebra
    (3 : TensorProduct S L testRing) = 0 := by
  let _ : Algebra S testRing := testHom.toAlgebra
  have hsm : ∀ (s : S) (x : L),
      (algebraMap S L s * x) ⊗ₜ[S] (1 : testRing) = x ⊗ₜ[S] testHom s := by
    intro s x
    rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have h2 : (2 : L) ⊗ₜ[S] (1 : testRing) = 2 :=
    map_ofNat (Algebra.TensorProduct.includeLeft : L →ₐ[S] TensorProduct S L testRing) 2
  have h3 : (1 : L) ⊗ₜ[S] (3 : testRing) = 3 :=
    map_ofNat (Algebra.TensorProduct.includeRight : testRing →ₐ[S] TensorProduct S L testRing) 3
  have hT2 : T ^ 2 = algebraMap S L (cycl 2) * u + 2 := by rw [hu]; ring
  have hT6 : T ^ 6 = algebraMap S L (cycl 6) * v + 2 := by rw [hv]; ring
  refine sec10k_three_eq_zero_of (l := (1 : L) ⊗ₜ[S] lam) (u := u ⊗ₜ[S] (1 : testRing))
    (v := v ⊗ₜ[S] (1 : testRing)) (T := T ⊗ₜ[S] (1 : testRing)) ?_ ?_ ?_ ?_
  · rw [Algebra.TensorProduct.tmul_pow, one_pow, lam_sq, TensorProduct.tmul_neg, h3]
  · exact ⟨16, by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, lam_pow_sixteen, TensorProduct.tmul_zero]⟩
  · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.TensorProduct.tmul_pow,
      one_pow, hT2, TensorProduct.add_tmul, hsm, testHom_cycl_two, h2, add_sub_cancel_right]
  · rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, Algebra.TensorProduct.tmul_pow, one_pow, hT6, TensorProduct.add_tmul, hsm,
      testHom_cycl_six, h2, add_sub_cancel_right]

open _root_.Masullo.ADII.ToricPresentation in
private theorem sec10k_frac_spec {e : ℕ} (x : P[e]) {j : ℕ} (hj : 1 < j) :
    algebraMap S (Localization (commonDenominators e)) (cycl j) * frac x hj =
      algebraMap P[e] _ x := by
  rw [IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e)), frac,
    Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_spec' _ x ⟨_, cycl_mem_commonDenominators e hj⟩

private theorem sec10k_toric_adams_X {e : ℕ} (L : Ambient P[e]) (toric : L.IsToric) (i : Fin e)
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

private theorem sec10k_toEnlarged_val {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (b : U.toAmbient.Bf U.J) :
    ((U.toEnlarged ν b : U.enlarged ν) : Localization (commonDenominators e)) =
      ToricPresentation.toCommon U b := rfl

private theorem sec10k_ofPν_val {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (f : P[e]) :
    ((ofPν U ν f : U.enlarged ν) : Localization (commonDenominators e)) =
      algebraMap P[e] _ f := by
  rw [ofPν, sec10k_toEnlarged_val, AlgHom.commutes]

private theorem sec10k_ofPν_var {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (i : Fin e) (m : ℕ) :
    ofPν U ν (MvPolynomial.X i ^ m - 2) = ofPν U ν (MvPolynomial.X i) ^ m - 2 := by
  rw [ofPν, ofPν, map_sub, map_sub, map_pow, map_pow, map_ofNat, map_ofNat]

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. The two Adams fractions `u = ψ²(T − 2)/t₂` and
`v = ψ⁶(T − 2)/t₆` of `B^Ad` for a variable `T` evaluating to `2`. -/
private theorem sec10k_fractions {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (i : Fin e) (hi : U.ε (MvPolynomial.X i) = 2) :
    ∃ u v : U.enlarged .ad,
      algebraMap S _ (cycl 2) * u = ofPν U .ad (MvPolynomial.X i) ^ 2 - 2 ∧
        algebraMap S _ (cycl 6) * v = ofPν U .ad (MvPolynomial.X i) ^ 6 - 2 := by
  have hf : (MvPolynomial.X i - 2 : P[e]) ∈ U.J := by
    refine (RingHom.mem_ker (f := U.ε.toRingHom)).mpr ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hi, map_ofNat, sub_self]
  have hψ : ∀ m, m ≠ 0 → U.toAmbient.lambda.adams m (MvPolynomial.X i - 2 : P[e]) =
      MvPolynomial.X i ^ m - 2 := by
    intro m hm0
    have hX := sec10k_toric_adams_X U.toAmbient U.toric i m hm0
    rw [← U.toAmbient.special.coe_adamsRingHom hm0] at hX ⊢
    rw [map_sub, map_ofNat, hX]
  obtain ⟨b, hb⟩ := ToricPresentation.adams_frac_mem_range U hf Nat.prime_two.isPrimePow
  refine ⟨U.toEnlarged .ad b,
    ⟨frac (U.toAmbient.lambda.adams 6 (MvPolynomial.X i - 2 : P[e])) twoPrimes_six.one_lt,
      Algebra.subset_adjoin (Or.inr ⟨_, hf, 6, twoPrimes_six, rfl⟩)⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, sec10k_toEnlarged_val, hb,
      sec10k_frac_spec, hψ 2 (by norm_num), ← sec10k_ofPν_var, sec10k_ofPν_val]
  · apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, sec10k_frac_spec, hψ 6 (by norm_num),
      ← sec10k_ofPν_var, sec10k_ofPν_val]

/-- Transport of a fraction equation along a ring map, stated over generic rings to keep
instance search off the completed algebra. -/
private theorem sec10k_map_fraction {B L : Type*} [CommRing B] [CommRing L] (φ : B →+* L)
    {c u T : B} {m : ℕ} (h : c * u = T ^ m - 2) : φ c * φ u = φ T ^ m - 2 := by
  rw [← map_mul, h, map_sub, map_pow, map_ofNat]

end Sec10kThree

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. On tensoring an envelope term with the test
ring, the two fractions `(q + 1)u = T² − 2` and `(q² − q + 1)v = T⁶ − 2` give
`(2 + λu)³ = 2 + λ³v`, whence `3·(unit) = 0`: the integer `3` vanishes in the ordinary
base change `B̂^Ad ⊗_S R` of every completed algebra of a presentation with a variable `T`
evaluating to the redundant label `2`. -/
theorem adams_three_eq_zero {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (i : Fin e) (hi : U.ε (MvPolynomial.X i) = 2) :
    letI := testHom.toAlgebra
    (3 : TensorProduct S (U.GνSystem .ad).limit testRing) = 0 := by
  obtain ⟨u, v, hu, hv⟩ := sec10k_fractions U i hi
  have hu' := sec10k_map_fraction (U.GνSystem .ad).of hu
  have hv' := sec10k_map_fraction (U.GνSystem .ad).of hv
  exact sec10k_tensor_three (u := (U.GνSystem .ad).of u) (v := (U.GνSystem .ad).of v)
    (T := (U.GνSystem .ad).of (ofPν U .ad (MvPolynomial.X i))) hu' hv'

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. Non-vacuity of `adams_three_eq_zero`: the
presentation `T ↦ 2` of the point has such a variable. -/
theorem exists_two_variable :
    ∃ (U : ToricPresentation 1 S) (i : Fin 1), U.ε (MvPolynomial.X i) = 2 := by
  obtain ⟨U, hU⟩ := exists_twoPresentation
  refine ⟨U, 0, ?_⟩
  rw [hU, MvPolynomial.aeval_X]

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

/-- Paper: ADII Equation (10.6.1), p. 40. With `E` the nerve complex of the point built from
`B̂^Ad` and `K = η_D E`, `D = [6]_q`, the bound `3⁷ H⁰(K ⊗ᴸ_S R) = 0`.
Deviation: the paper uses the normalized complex `E = N E^•_Ad(ℤ)`; we use the unnormalized
alternating complex `totalComplex`, which is chain homotopy equivalent to it, so their
décalages are quasi-isomorphic. -/
theorem adams_three_bound :
    let E := (totalComplex (enlargedData .ad) pointZ).extend ComplexShape.embeddingUpNat
    let K := decalage (algebraMap S Habiro (qInt 6)) E
      (nerve_regular .ad pointZ (by norm_num : 1 < 6) (Or.inr rfl))
    let KS := ((ModuleCat.restrictScalars (algebraMap S Habiro)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K
    ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{0} testRing) 0).obj
        (derivedBaseChange testHom (DerivedCategory.Q.obj KS)),
      (3 ^ 7 : ℤ) • x = 0 := by
  sorry

/-! ### Theorem 10.6.3 -/

/-- Paper: ADII Theorem 10.6.3, p. 40. The Adams numerator on the point: for `C_Ad(ℤ)` defined
by the global labelled Čech–Alexander nerve, the integral comparison
`(Lη_{[6]_q} C_Ad(ℤ)) ⊗ᴸ_ℋ O₆ ≃ O₆[0]` fails. -/
theorem adams_point_comparison_fails {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData .ad) pointZ) C)
    (hL : IsLEta (algebraMap S Habiro (qInt 6)) C L) :
    IsEmpty (derivedBaseChange (zetaOHom 6) L ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} (Om 6)) 0).obj (ModuleCat.of (Om 6) (Om 6))) := by
  sorry

/-- Paper: ADII Theorem 10.6.3, p. 40. It already fails after further derived reduction at the
prime over `3` of `O₆`, whose residue field is `𝔽₃` with `ζ₆ ↦ −1`:
`(Lη_{[6]_q} C_Ad(ℤ)) ⊗ᴸ_ℋ 𝔽₃ ≄ 𝔽₃[0]`. -/
theorem adams_point_comparison_fails_mod_three {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData .ad) pointZ) C)
    (hL : IsLEta (algebraMap S Habiro (qInt 6)) C L) :
    IsEmpty (derivedBaseChange (negOneHom (ZMod 3)) L ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 3)) 0).obj
        (ModuleCat.of (ZMod 3) (ZMod 3))) := by
  sorry

section Sec10kEmpty

open CochainComplex.DerivedExtensionScalars

/-- Derived base change of the free module of rank one in degree zero is the free module of
rank one in degree zero. -/
private theorem sec10k_baseChange_single {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) :
    Nonempty (derivedBaseChange φ
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} T) 0).obj (ModuleCat.of T T)) := by
  let _ : Algebra R T := φ.toAlgebra
  let M := ModuleCat.of R R
  let T' := ModuleCat.of T T
  let F := ModuleCat.extendScalars.{0} φ
  let e : F.obj M ≅ T' := (TensorProduct.AlgebraTensorModule.rid R T T).toModuleIso
  let K := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj M
  let L := derivedExtensionScalarsGeneral.{0, 0, 0} φ
  have : Projective M := inferInstanceAs (Projective (ModuleCat.of R R))
  have : ∀ n, Projective (K.X n) := fun n =>
    inferInstanceAs (Projective (((HomologicalComplex.single _ (.up ℤ) 0).obj M).X n))
  have : K.IsStrictlyLE 0 := inferInstanceAs
    (((CochainComplex.singleFunctor _ 0).obj M).IsStrictlyLE 0)
  have hL : IsIso (L.comparison.app K) := L.comparison_isIso_of_projective K 0
  let c := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app M
  have hc : IsIso (DerivedCategory.Q.map c.hom) := Functor.map_isIso _ _
  have he' : IsIso ((DerivedCategory.singleFunctor _ 0).map e.hom) := Functor.map_isIso _ _
  let h := L.comparison.app K ≫ DerivedCategory.Q.map c.hom ≫
    (DerivedCategory.singleFunctor _ 0).map e.hom
  have hh : IsIso h := IsIso.comp_isIso' hL (IsIso.comp_isIso' hc he')
  exact ⟨@asIso _ _ _ _ h hh⟩

end Sec10kEmpty

/-- Paper: ADII Theorem 10.6.3 (proof), p. 40. For the empty presentation alone the envelope is
`ℋ`, whose full décalage on the point has the expected fibre:
`(Lη_{[6]_q} ℋ[0]) ⊗ᴸ_ℋ O₆ ≃ O₆[0]`. -/
theorem empty_point_decalage {L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hL : IsLEta (algebraMap S Habiro (qInt 6))
      ((DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj (ModuleCat.of Habiro Habiro)) L) :
    Nonempty (derivedBaseChange (zetaOHom 6) L ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} (Om 6)) 0).obj (ModuleCat.of (Om 6) (Om 6))) := by
  have hc : IsSMulRegular Habiro (algebraMap S Habiro (qInt 6)) :=
    qInt_isSMulRegular (by norm_num)
  obtain ⟨e⟩ := IsLEta.nonempty_iso hc hL (isLEta_single hc)
  obtain ⟨e'⟩ := sec10k_baseChange_single (zetaOHom 6)
  exact ⟨(CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0, 0, 0}
    (zetaOHom 6)).functor.mapIso e ≪≫ e'⟩

end Masullo.ADII.Hab
