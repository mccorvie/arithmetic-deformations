module

public import Masullo.PartIV.Chapter2.Shtukas
public import Masullo.PartIV.Chapter2.HN.LocalDeterminant
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Masullo.PartIV.Chapter2.ElementaryDivisors_Imports

/-! Complete, Part IV, Chapter 2, §IV.2.3.1 ("The elementary divisors"), p. 416.

This module specializes the shtuka formalism of `Masullo.PartIV.Chapter2.Shtukas` to the base ring
`R = A = 𝓞 F` and establishes the local and global invariants of §IV.2.3.1:
* The base global disc `S = GlobalDisc F H (𝓞 F) ≃+* B⟦h⟧` is an integral domain, and every finite
  place `w` of `H` lies over a unique finite place `v = placeBelow F H w` of `F`.
* Each division disc `P^+_{w,j,A} = DivisionDisc G v w (𝓞 F) j` (`j : ℕ`, with `z_0 = h` and
  `z_j = d_{v,j}`) is a complete discrete valuation ring with uniformizer `z_j`, fraction field
  `P_{w,j,A} = PuncturedDivisionDisc G v w (𝓞 F) j`, and residue field
  `E_{w,j} ≃ (D_w / (d_{v,j}))[1 / ϖ]` (`E_{w,0} ≃ H_w`).
* The Frobenius transition `f_{j+1}^* : P^+_j → P^+_{j+1}` has ramification index `1` for these
  valuations and therefore preserves `Module.length` on scalar extension (directly via
  `Masullo.PartIV.Shtukas.HN.length_baseChange_of_uniformizer`).
* Ambient integral lattices `M^+_j` and `f_{j+1}^* M^+_j` inside the punctured fibres, the unique
  antitone Hodge type `λ_{x,1} ≥ ⋯ ≥ λ_{x,r}`, and the local degree and slope (IV.2.3.1.1)
  `δ_{w,j}(M) = -ord_{z_j} det(α_{w,j}) = -∑_i λ_{x,i}`, `μ_{w,j}(M) = δ_{w,j}(M) / r` connected
  directly to `Masullo.PartIV.Shtukas.HN.divisorDegree` and `HN.localDegree_eq_neg_ord_det`.
* Definition IV.2.3.1.1 (`sht:finite`, eq. (IV.2.3.1.2)): the finite-support hypothesis, the
  canonical weight `log |B/w| > 0`, global degree and slope for arbitrary positive place weights
  depending only on `w`, and the rank-1 line `allFirstFactorTwistLine` with comparison `t_v` at
  every first division divisor illustrating failure of finite support.

Standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `G : IntegralModel c`,
`hw : w.asIdeal.LiesOver v.asIdeal`) are passed explicitly rather than via proposition-typed
`variable` binders. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

/-! ### Base global disc (`R = A = 𝓞 F`) and places over `F` -/

section BaseGlobalDisc

variable (F H : Type*) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete IV.2.3.1, p. 416; IV.2.1.1, p. 411. Over `R = A = 𝓞 F`, the base global
formal disc `S_A = (B ⊗_A A)⟦h⟧` is canonically isomorphic to `S = B⟦h⟧ = PowerSeries (𝓞 H)`. -/
@[expose] def globalDiscBaseEquiv : GlobalDisc F H (𝓞 F) ≃+* PowerSeries (𝓞 H) :=
  let e : ((𝓞 H) ⊗[𝓞 F] (𝓞 F)) ≃+* 𝓞 H :=
    (Algebra.TensorProduct.rid (𝓞 F) (𝓞 F) (𝓞 H)).toRingEquiv
  (GlobalDisc.ringEquiv F H (𝓞 F)).trans
    { toFun := PowerSeries.map e.toRingHom
      invFun := PowerSeries.map e.symm.toRingHom
      left_inv := fun p => by ext n; simp [PowerSeries.coeff_map]
      right_inv := fun p => by ext n; simp [PowerSeries.coeff_map]
      map_mul' := map_mul _
      map_add' := map_add _ }

/-- Paper: Complete IV.2.3.1–IV.2.3.2, p. 416. Over `R = A = 𝓞 F`, `S = GlobalDisc F H (𝓞 F)`
is an integral domain, so its fraction field `K = FractionRing (GlobalDisc F H (𝓞 F))` is defined. -/
instance instIsDomainGlobalDiscBase : IsDomain (GlobalDisc F H (𝓞 F)) :=
  (globalDiscBaseEquiv F H).toMulEquiv.isDomain (PowerSeries (𝓞 H))

section PlaceBelowAux

private theorem under_ne_bot (w : HeightOneSpectrum (𝓞 H)) :
    w.asIdeal.under (𝓞 F) ≠ ⊥ := by
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  exact Ideal.under_ne_bot_of_algebraic_mem hx0 hxmem (Algebra.IsIntegral.isIntegral x).isAlgebraic

end PlaceBelowAux

/-- Paper: Complete IV.2.3.1, Definition IV.2.3.1.1, p. 416. The unique finite place `v` of `F`
below a finite place `w` of `H`, given by contraction `w ∩ 𝓞 F`. -/
def placeBelow (w : HeightOneSpectrum (𝓞 H)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := w.asIdeal.under (𝓞 F)
  isPrime := Ideal.IsPrime.under (𝓞 F) w.asIdeal
  ne_bot := under_ne_bot F H w

/-- Every finite place `w` of `H` lies over `placeBelow F H w`, characterizing
`(placeBelow F H w).asIdeal = w.asIdeal.under (𝓞 F)` via `(liesOver_placeBelow F H w).over`. -/
theorem liesOver_placeBelow (w : HeightOneSpectrum (𝓞 H)) :
    w.asIdeal.LiesOver (placeBelow F H w).asIdeal := by
  exact ⟨rfl⟩

/-- Uniqueness of the underlying finite place of `F`: if `w ∣ v` then `placeBelow F H w = v`. -/
theorem placeBelow_eq_of_liesOver {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    placeBelow F H w = v := by
  ext1
  exact hw.over.symm

end BaseGlobalDisc

/-! ### Complete DVRs, residue fields `E_{w,j}`, and ramification index `1` (p. 416) -/

section DivisionDVR

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

section DivisionDVRAux

private theorem fractionRing_of_uniformizer {A K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing K] [Algebra A K] {p : A} (hp : Irreducible p)
    [IsLocalization.Away p K] : IsFractionRing A K :=
  (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers p) (nonZeroDivisors A)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp.ne_zero) fun a ha => by
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero ha) hp
      exact ⟨p ^ n, ⟨n, rfl⟩, hu ▸
        (mul_dvd_right_iff_isUnit (pow_ne_zero n hp.ne_zero)).mpr u.isUnit⟩).mp
    inferInstance

private theorem field_of_integral_away {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.IsIntegral A B] {p : A} (hp : Irreducible p)
    (hinj : Function.Injective (algebraMap A B)) :
    IsField (Localization.Away (algebraMap A B p)) := by
  let M := Submonoid.powers p
  let N := M.map (algebraMap A B).toMonoidHom
  let S := Localization N
  have hN : N = Submonoid.powers (algebraMap A B p) := Submonoid.map_powers _ _
  have : IsLocalization.Away (algebraMap A B p) S := by
    show IsLocalization (Submonoid.powers (algebraMap A B p)) S
    rw [← hN]
    exact Localization.isLocalization
  have : IsDomain S := IsLocalization.Away.isDomain S
    (fun h => hp.ne_zero (hinj (h.trans (map_zero _).symm)))
  have : IsFractionRing A (Localization.Away p) := fractionRing_of_uniformizer hp
  let : Field (Localization.Away p) := IsFractionRing.toField A
  let f : Localization M →+* S := IsLocalization.map S (algebraMap A B) M.le_comap_map
  have hf : f.IsIntegral := isIntegral_localization'
    (algebraMap_isIntegral_iff.mpr inferInstance) M
  let : Algebra (Localization M) S := f.toAlgebra
  have : Algebra.IsIntegral (Localization M) S := ⟨hf⟩
  exact (IsLocalization.algEquiv (Submonoid.powers (algebraMap A B p))
    (Localization.Away (algebraMap A B p)) S).toRingEquiv.isField
    (isField_of_isIntegral_of_isField' (Field.toIsField (Localization M)))

private def divisionDiscBaseEquiv (w : HeightOneSpectrum (𝓞 H)) :
    PowerSeries (w.adicCompletionIntegers H) ≃+* LocalDisc F H w (𝓞 F) :=
  RingEquiv.ofBijective (LocalDisc.fromBase F H w (𝓞 F))
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H w).injective,
      PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective⟩

private theorem divisionDisc_baseUniformizer_irreducible
    (g : Ground F H)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    Irreducible (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))) := by
  have h := localUniformizer_irreducible (canonicalLocalGround g hw) _
    (canonicalLocalUniformizer_irreducible v)
  rw [canonicalLocalUniformizer_eq, (canonicalLocalGround g hw).intMap_extends] at h
  exact h

private def divisionDisc_originQuotient (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) :
    (PowerSeries (w.adicCompletionIntegers H) ⧸ Ideal.span {G.localDivisionFactor v w 0}) ≃+*
      w.adicCompletionIntegers H :=
  let hc : RingHom.ker (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H)) =
      Ideal.span {G.localDivisionFactor v w 0} :=
    Ideal.ext fun _ => by
      rw [RingHom.mem_ker, Ideal.mem_span_singleton,
        show G.localDivisionFactor v w 0 = PowerSeries.X from PowerSeries.map_X _,
        PowerSeries.X_dvd_iff]
  (Ideal.quotEquivOfEq hc.symm).trans
    (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)

private theorem divisionDisc_quotient_data (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    let V := w.adicCompletionIntegers H
    let Q := PowerSeries V ⧸ Ideal.span {G.localDivisionFactor v w j}
    G.localDivisionFactor v w j ≠ 0 ∧ IsDomain Q ∧
      Function.Injective (algebraMap V Q) ∧ Algebra.IsIntegral V Q := by
  dsimp only
  cases j with
  | zero =>
    let e := divisionDisc_originQuotient G v w
    have he (a : w.adicCompletionIntegers H) : e (algebraMap _ _ a) = a :=
      PowerSeries.constantCoeff_C a
    refine ⟨(PowerSeries.map_X _).trans_ne PowerSeries.X_ne_zero,
      e.injective.isDomain e, fun x y h => ?_, Algebra.isIntegral_of_surjective ?_⟩
    · exact (he x).symm.trans ((congrArg e h).trans (he y))
    · intro q
      exact ⟨e q, e.injective (he (e q))⟩
  | succ j =>
    obtain ⟨P, u, hm, hE, hdeg, hfactor⟩ := G.localDivisionFactor_exists_eisenstein hw j
    have hnorm : 0 < v.asIdeal.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    have hne : v.asIdeal.absNorm ≠ 1 :=
      fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have hpos : 0 < P.natDegree := by
      rw [hdeg]
      exact Nat.mul_pos (pow_pos hnorm _) (by omega)
    have hP : Irreducible P :=
      hE.irreducible inferInstance hm.isPrimitive hpos
    let hW : (G.localDivisionFactor v w (j + 1)).IsWeierstrassFactorization P
        (u : PowerSeries _) :=
      ⟨⟨hE.isWeaklyEisensteinAt, hm⟩, u.isUnit, hfactor.trans (mul_comm _ _)⟩
    let e : AdjoinRoot P ≃ₐ[w.adicCompletionIntegers H]
        (PowerSeries (w.adicCompletionIntegers H) ⧸
          Ideal.span {G.localDivisionFactor v w (j + 1)}) := hW.algEquivQuotient
    have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp hP)
    refine ⟨?_, e.symm.injective.isDomain e.symm, ?_,
      e.isIntegral_iff.mp (AdjoinRoot.isIntegral_of_monic hm)⟩
    · rw [hfactor]
      exact mul_ne_zero u.ne_zero (fun h =>
        hm.ne_zero (Polynomial.coe_injective _ (h.trans Polynomial.coe_zero.symm)))
    · rw [← e.toAlgHom.comp_algebraMap]
      exact e.injective.comp (AdjoinRoot.of.injective_of_monic_of_degree_pos hm
        (Polynomial.natDegree_pos_iff_degree_pos.mp hpos))

private def divisionDisc_quotientEquiv (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    let D := PowerSeries (w.adicCompletionIntegers H)
    let I : Ideal D := Ideal.span {G.localDivisionFactor v w j}
    let π : D := PowerSeries.C (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v)))
    let B := LocalDiscInv F H v w (𝓞 F)
    let J : Ideal B := Ideal.span {divisionFactorInv G v w (𝓞 F) j}
    let E := Localization.Away (Ideal.Quotient.mk I π)
    { q : (B ⧸ J) ≃+* E // ∀ x : D,
        q (Ideal.Quotient.mk J (algebraMap _ B (LocalDisc.fromBase F H w (𝓞 F) x))) =
          algebraMap (D ⧸ I) E (Ideal.Quotient.mk I x) } := by
  dsimp only
  let e := divisionDiscBaseEquiv (F := F) w
  let I := Ideal.span {G.localDivisionFactor v w j}
  let J := Ideal.span {familyDivisionFactor G v w (𝓞 F) j}
  have hJ : J = I.map e.toRingHom := by rw [Ideal.map_span, Set.image_singleton]; rfl
  let q := Ideal.quotientEquiv I J e hJ
  let B := LocalDiscInv F H v w (𝓞 F)
  let π := localDiscUniformizer F H v w (𝓞 F)
  let a := PowerSeries.C (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
    (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v)))
  have hmap : Ideal.span {divisionFactorInv G v w (𝓞 F) j} =
      J.map (algebraMap _ B) := by rw [Ideal.map_span, Set.image_singleton]; rfl
  let l := IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk J π))
    (B ⧸ J.map (algebraMap _ B)) (Localization.Away (Ideal.Quotient.mk J π))
  let m : Localization.Away (Ideal.Quotient.mk I a) ≃+*
      Localization.Away (Ideal.Quotient.mk J π) :=
    IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (Ideal.Quotient.mk I a))
      (T := Submonoid.powers (Ideal.Quotient.mk J π)) _ _ q (by
        rw [Submonoid.map_powers]
        rfl)
  refine ⟨(Ideal.quotEquivOfEq hmap).trans (l.toRingEquiv.trans m.symm), fun x => ?_⟩
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingEquiv.symm_apply_eq]
  have hx : m (algebraMap _ _ (Ideal.Quotient.mk I x)) =
      algebraMap _ _ (Ideal.Quotient.mk J (e x)) :=
    IsLocalization.ringEquivOfRingEquiv_eq _ _
  exact (l.commutes (Ideal.Quotient.mk J (e x))).trans hx.symm

private theorem divisionDisc_span_maximal_regular (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (Ideal.span {divisionFactorInv G v w (𝓞 F) j}).IsMaximal ∧
      IsRegular (divisionFactorInv G v w (𝓞 F) j) := by
  obtain ⟨hd, hdom, hinj, hint⟩ := divisionDisc_quotient_data G hw j
  let V := w.adicCompletionIntegers H
  let e := divisionDiscBaseEquiv (F := F) w
  let B := LocalDiscInv F H v w (𝓞 F)
  let a : V := algebraMap (𝓞 H) V (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))
  have ha : Irreducible a := divisionDisc_baseUniformizer_irreducible g hw
  have : IsDomain (LocalDisc F H w (𝓞 F)) := e.symm.injective.isDomain e.symm
  have hπ : localDiscUniformizer F H v w (𝓞 F) ≠ 0 := by
    intro h
    exact ha.ne_zero (PowerSeries.C_injective
      ((e.injective (h.trans (map_zero e).symm)).trans PowerSeries.C.map_zero.symm))
  have : IsDomain B := IsLocalization.Away.isDomain B hπ
  have hf : Function.Injective (algebraMap (LocalDisc F H w (𝓞 F)) B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hπ)
  refine ⟨Ideal.Quotient.maximal_of_isField _ ?_, IsRegular.of_ne_zero ?_⟩
  · exact (divisionDisc_quotientEquiv G v w j).1.isField (field_of_integral_away ha hinj)
  · intro h
    apply hd
    apply e.injective
    rw [map_zero]
    exact hf (h.trans (map_zero _).symm)

private theorem completion_span_isMaximal {A : Type*} [CommRing A] {p : A}
    [(Ideal.span {p}).IsMaximal] :
    (Ideal.span {algebraMap A (AdicCompletion (Ideal.span {p}) A) p}).IsMaximal := by
  simpa only [Ideal.map_span, Set.image_singleton] using
    AdicCompletion.isMaximal_map_of_le (Ideal.span {p}) (Ideal.span {p}) le_rfl
      (Submodule.fg_span_singleton p)

private theorem completion_span_isAdicComplete {A : Type*} [CommRing A] (p : A) :
    IsAdicComplete (Ideal.span {algebraMap A (AdicCompletion (Ideal.span {p}) A) p})
      (AdicCompletion (Ideal.span {p}) A) := by
  simpa only [Ideal.map_span, Set.image_singleton] using
    AdicCompletion.isAdicComplete_self (Ideal.span {p}) (Submodule.fg_span_singleton p)

-- Adapted from TauCeti/RingTheory/AdicCompletion/DiscreteValuationRing.lean
-- (Copyright 2026 The Tau Ceti contributors, Apache-2.0).
private theorem completion_exists_associated_pow {A : Type*} [CommRing A] {p : A}
    [(Ideal.span {p}).IsMaximal] {x : AdicCompletion (Ideal.span {p}) A} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated (algebraMap A (AdicCompletion (Ideal.span {p}) A) p ^ n) x := by
  let t := algebraMap A (AdicCompletion (Ideal.span {p}) A) p
  have := completion_span_isMaximal (p := p)
  have := completion_span_isAdicComplete p
  have := isLocalRing_of_isAdicComplete_maximal (Ideal.span {t})
  have hfin : FiniteMultiplicity t x := by
    apply FiniteMultiplicity.not_iff_forall.not_right.mpr
    intro h
    apply hx
    exact IsHausdorff.haus (I := Ideal.span {t}) inferInstance x fun n => by
      simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] using h n
  obtain ⟨u, hu, hnu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hunit : IsUnit u := by
    rw [← IsLocalRing.notMem_maximalIdeal,
      ← IsLocalRing.eq_maximalIdeal (completion_span_isMaximal (p := p)),
      Ideal.mem_span_singleton]
    exact hnu
  exact ⟨_, hu ▸ associated_mul_unit_right _ u hunit⟩

end DivisionDVRAux

/-- Paper: Complete IV.2.3.1, p. 416. Over `R = A = 𝓞 F`, for every finite place `w ∣ v` and
level `j : ℕ` (including `j = 0` at the origin), `P^+_{w,j,A}` is an integral domain. -/
theorem divisionDisc_isDomain (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IsDomain (DivisionDisc G v w (𝓞 F) j) := by
  obtain ⟨hm, hr⟩ := divisionDisc_span_maximal_regular G hw j
  let p := divisionFactorInv G v w (𝓞 F) j
  have : Nontrivial (AdicCompletion (Ideal.span {p}) (LocalDiscInv F H v w (𝓞 F))) :=
    (AdicCompletion.evalOneₐ (Ideal.span {p})).toRingHom.domain_nontrivial
  have : NoZeroDivisors (AdicCompletion (Ideal.span {p}) (LocalDiscInv F H v w (𝓞 F))) :=
    ⟨fun {x y} hxy => by
      by_contra! h
      obtain ⟨m, hx⟩ := completion_exists_associated_pow h.1
      obtain ⟨n, hy⟩ := completion_exists_associated_pow h.2
      apply (hr.adicCompletion.pow (m + n)).ne_zero
      rw [pow_add]
      exact (hx.mul_mul hy).eq_zero_iff.mpr hxy⟩
  exact NoZeroDivisors.to_isDomain (AdicCompletion (Ideal.span {p}) (LocalDiscInv F H v w (𝓞 F)))

/-- Paper: Complete IV.2.3.1, p. 416. Over `R = A = 𝓞 F`, `P^+_{w,j,A}` is a discrete valuation
ring for every `w ∣ v` and `j : ℕ` (including `j = 0`). -/
theorem divisionDisc_isDiscreteValuationRing (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw j
    IsDiscreteValuationRing (DivisionDisc G v w (𝓞 F) j) := by
  obtain ⟨hm, hr⟩ := divisionDisc_span_maximal_regular G hw j
  let p := divisionFactorInv G v w (𝓞 F) j
  have hD := divisionDisc_isDomain G hw j
  have : IsDomain (AdicCompletion (Ideal.span {p}) (LocalDiscInv F H v w (𝓞 F))) := hD
  have hp : Prime (divisionFactorDisc G v w (𝓞 F) j) := by
    exact (Ideal.span_singleton_prime hr.adicCompletion.ne_zero).mp
      (completion_span_isMaximal (p := p)).isPrime
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨_, hp.irreducible, fun hx => completion_exists_associated_pow hx⟩

/-- Paper: Complete IV.2.3.1, p. 416. Over `R = A = 𝓞 F`, `P^+_{w,j,A}` is a complete discrete
valuation ring (adically complete at its maximal ideal). -/
theorem divisionDisc_isAdicComplete (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    IsAdicComplete (IsLocalRing.maximalIdeal (DivisionDisc G v w (𝓞 F) j))
      (DivisionDisc G v w (𝓞 F) j) := by
  obtain ⟨hm, _⟩ := divisionDisc_span_maximal_regular G hw j
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  have hz : (Ideal.span {divisionFactorDisc G v w (𝓞 F) j}).IsMaximal :=
    completion_span_isMaximal
  rw [← IsLocalRing.eq_maximalIdeal hz]
  exact completion_span_isAdicComplete (divisionFactorInv G v w (𝓞 F) j)

/-- Paper: Complete IV.2.3.1, p. 416. The parameter `z_j = d_{v,j}` (with `z_0 = h`) is a
uniformizer (irreducible element) of the discrete valuation ring `P^+_{w,j,A}`. -/
theorem divisionFactorDisc_irreducible (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Irreducible (divisionFactorDisc G v w (𝓞 F) j) := by
  obtain ⟨hm, _⟩ := divisionDisc_span_maximal_regular G hw j
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  have hz : (Ideal.span {divisionFactorDisc G v w (𝓞 F) j}).IsMaximal :=
    completion_span_isMaximal
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
    (IsLocalRing.eq_maximalIdeal hz).symm

/-- Paper: Complete IV.2.3.1, p. 416. Inverting the uniformizer `z_j` of the DVR `P^+_{w,j,A}`
yields a field `P_{w,j,A}`. -/
theorem puncturedDivisionDisc_isField (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IsField (PuncturedDivisionDisc G v w (𝓞 F) j) := by
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  have : IsFractionRing (DivisionDisc G v w (𝓞 F) j)
      (PuncturedDivisionDisc G v w (𝓞 F) j) :=
    fractionRing_of_uniformizer (divisionFactorDisc_irreducible G hw j)
  let : Field (PuncturedDivisionDisc G v w (𝓞 F) j) :=
    IsFractionRing.toField (DivisionDisc G v w (𝓞 F) j)
  exact Field.toIsField _

/-- Paper: Complete IV.2.3.1, p. 416. The `Field` structure on `P_{w,j,A}` over `R = A = 𝓞 F`
for `w ∣ v`, whose underlying `CommRing` is definitionally `instCommRingPuncturedDivisionDisc`. -/
@[expose, instance_reducible] def puncturedDivisionDiscField (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Field (PuncturedDivisionDisc G v w (𝓞 F) j) :=
  (puncturedDivisionDisc_isField G hw j).toField

/-- Paper: Complete IV.2.3.1, p. 416. `P_{w,j,A} = P^+_{w,j,A}[1 / z_j]` is the fraction field
of the discrete valuation ring `P^+_{w,j,A}`. -/
theorem puncturedDivisionDisc_isFractionRing (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IsFractionRing (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j) := by
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  exact fractionRing_of_uniformizer (divisionFactorDisc_irreducible G hw j)

/-- Paper: Complete IV.2.3.1, p. 416. The residue field of the DVR `P^+_{w,j,A}` is isomorphic to
`E_{w,j} = (D_w / (d_{v,j}))[1 / ϖ]`. The isomorphism sends the reduction of `x : D_w` in the
DVR to the localized quotient class of `x`. For `j > 0` the factor `d_{v,j}` is associated to an
Eisenstein polynomial by III.4.1.1. -/
theorem divisionDisc_residueField_iso (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    let D := PowerSeries (w.adicCompletionIntegers H)
    let I : Ideal D := Ideal.span {G.localDivisionFactor v w j}
    let π : D := PowerSeries.C (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v)))
    let E := Localization.Away (Ideal.Quotient.mk I π)
    ∃ e : IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j) ≃+* E,
      ∀ x : D,
        e (IsLocalRing.residue _
          (toDivisionDisc G v w (𝓞 F) j (LocalDisc.fromBase F H w (𝓞 F) x))) =
          algebraMap (D ⧸ I) E (Ideal.Quotient.mk I x) := by
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  let B := LocalDiscInv F H v w (𝓞 F)
  let O := DivisionDisc G v w (𝓞 F) j
  let I : Ideal B := Ideal.span {divisionFactorInv G v w (𝓞 F) j}
  let f : O →+* B ⧸ I := (AdicCompletion.evalOneₐ I).toRingHom
  obtain ⟨hm, _⟩ := divisionDisc_span_maximal_regular G hw j
  have hker : RingHom.ker f = IsLocalRing.maximalIdeal O := by
    rw [show RingHom.ker f = I.map (algebraMap B O) from
      AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton _)]
    exact IsLocalRing.eq_maximalIdeal
      (AdicCompletion.isMaximal_map_of_le I I le_rfl (Submodule.fg_span_singleton _))
  let e := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective I))
  refine ⟨e.trans (divisionDisc_quotientEquiv G v w j).1, fun x => ?_⟩
  show (divisionDisc_quotientEquiv G v w j).1
    (e (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)
      (algebraMap B O (algebraMap _ B (LocalDisc.fromBase F H w (𝓞 F) x))))) = _
  rw [show e (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)
      (algebraMap B O (algebraMap _ B (LocalDisc.fromBase F H w (𝓞 F) x)))) =
      Ideal.Quotient.mk I (algebraMap _ B (LocalDisc.fromBase F H w (𝓞 F) x)) by
    simp only [e, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    exact AdicCompletion.evalOneₐ_of I _]
  exact (divisionDisc_quotientEquiv G v w j).2 x

/-- Paper: Complete IV.2.3.1, p. 416. At the origin (`j = 0`, `z_0 = h`), the residue field
`E_{w,0}` of `P^+_{w,0,A}` is isomorphic to the local completion field `H_w`. -/
theorem divisionDisc_residueField_zero_iso (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    letI := divisionDisc_isDomain G hw 0
    letI := divisionDisc_isDiscreteValuationRing G hw 0
    Nonempty (IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) 0) ≃+*
      w.adicCompletion H) := by
  have := divisionDisc_isDomain G hw 0
  have := divisionDisc_isDiscreteValuationRing G hw 0
  obtain ⟨e, _⟩ := divisionDisc_residueField_iso G hw 0
  let V := w.adicCompletionIntegers H
  let a : V := algebraMap (𝓞 H) V (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))
  let I := Ideal.span {G.localDivisionFactor v w 0}
  let q := divisionDisc_originQuotient G v w
  have : IsFractionRing V (Localization.Away a) :=
    fractionRing_of_uniformizer (divisionDisc_baseUniformizer_irreducible g hw)
  let l : Localization.Away (Ideal.Quotient.mk I (PowerSeries.C a)) ≃+*
      Localization.Away a :=
    IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (Ideal.Quotient.mk I (PowerSeries.C a)))
      (T := Submonoid.powers a) _ _ q (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (PowerSeries.constantCoeff_C a))
  exact ⟨e.trans (l.trans (IsLocalization.algEquiv (nonZeroDivisors V)
    (Localization.Away a) (w.adicCompletion H)).toRingEquiv)⟩

/-- Paper: Complete IV.2.3.1, p. 416. The transition map `f_{j+1}^* : P^+_j → P^+_{j+1}` has
ramification index `1` for the divisor valuations: `f_{j+1}^*(z_j)` is associated to the
uniformizer `z_{j+1}` (hence is itself a uniformizer of `P^+_{j+1}`), both for `j = 0`
(`h ↦ h · t_v` with `h` a unit in `P^+_1`) and for `j ≥ 1` (`d_{v,j} ↦ d_{v,j+1}`). -/
theorem divisionDiscFrob_uniformizer_associated (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Associated
      (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j
        (divisionFactorDisc G v w (𝓞 F) j))
      (divisionFactorDisc G v w (𝓞 F) (j + 1)) := by
  have he (i : ℕ) : divisionFactorDisc G v w (𝓞 F) i =
      toDivisionDisc G v w (𝓞 F) i (familyDivisionFactor G v w (𝓞 F) i) := rfl
  rw [he j, ← RingHom.comp_apply, divisionDiscFrob_comp_toDivisionDisc, RingHom.comp_apply]
  cases j with
  | zero =>
    rw [familyLocalFrobenius_divisionFactor_zero, map_mul]
    let u := (divisionDisc_isUnit_X_one G (𝓞 F) hw).unit
    apply Associated.symm
    refine ⟨u, ?_⟩
    rw [IsUnit.unit_spec, mul_comm]
    rfl
  | succ j =>
    rw [familyLocalFrobenius_divisionFactor_succ]
    exact Associated.refl _

/-- Paper: Complete IV.2.3.1, p. 416. Because `f_{j+1}^* : P^+_j → P^+_{j+1}` has ramification
index `1`, extending scalars along `f_{j+1}^*` preserves module length (directly from
`HN.length_baseChange_of_uniformizer`).

Generalization: `Module.length` takes values in `ℕ∞`, so this includes infinite-length modules. -/
theorem divisionDiscFrob_preserves_length (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (E : Type*) [AddCommGroup E] [Module (DivisionDisc G v w (𝓞 F) j) E] :
    Module.length (DivisionDisc G v w (𝓞 F) (j + 1))
        (PullbackModule (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j) E) =
      Module.length (DivisionDisc G v w (𝓞 F) j) E := by
  let s := canonicalLocalGround g hw
  have : IsDomain (DivisionDisc G v w (𝓞 F) j) := divisionDisc_isDomain G hw j
  have : IsDiscreteValuationRing (DivisionDisc G v w (𝓞 F) j) :=
    divisionDisc_isDiscreteValuationRing G hw j
  have : IsDomain (DivisionDisc G v w (𝓞 F) (j + 1)) := divisionDisc_isDomain G hw (j + 1)
  have : IsDiscreteValuationRing (DivisionDisc G v w (𝓞 F) (j + 1)) :=
    divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let : Algebra (DivisionDisc G v w (𝓞 F) j) (DivisionDisc G v w (𝓞 F) (j + 1)) :=
    (divisionDiscFrob G (𝓞 F) s j).toAlgebra
  have hz : Irreducible (divisionFactorDisc G v w (𝓞 F) j) :=
    divisionFactorDisc_irreducible G hw j
  have hf : Irreducible (algebraMap (DivisionDisc G v w (𝓞 F) j)
      (DivisionDisc G v w (𝓞 F) (j + 1)) (divisionFactorDisc G v w (𝓞 F) j)) :=
    (divisionDiscFrob_uniformizer_associated G hw j).symm.irreducible
      (divisionFactorDisc_irreducible G hw (j + 1))
  exact HN.length_baseChange_of_uniformizer (DivisionDisc G v w (𝓞 F) (j + 1)) hz hf E

end DivisionDVR

/-! ### Ambient lattices, Hodge type, and local degree and slope (IV.2.3.1.1) -/

section LocalDegrees

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Diamond-free action of `P^+_{w,j,R}` on any pullback module over `P_{w,j,R}`, obtained by
restricting scalars along `algebraMap : P^+_{w,j,R} → P_{w,j,R}`. -/
instance instModuleDivisionDiscPullback {A : Type*} [CommRing A]
    (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ)
    (f : A →+* PuncturedDivisionDisc G v w R j)
    (M : Type*) [AddCommGroup M] [Module A M] :
    Module (DivisionDisc G v w R j) (PullbackModule f M) :=
  Module.compHom _ (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j))

/-- Scalar-tower compatibility between `P^+_{w,j,R}`, `P_{w,j,R}`, and `PullbackModule f M`. -/
instance instIsScalarTowerDivisionDiscPullback {A : Type*} [CommRing A]
    (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ)
    (f : A →+* PuncturedDivisionDisc G v w R j)
    (M : Type*) [AddCommGroup M] [Module A M] :
    IsScalarTower (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j) (PullbackModule f M)
  where
  smul_assoc a b x := by
    rw [Algebra.smul_def, mul_smul]
    rfl

/-- Paper: Complete IV.2.3.1–IV.2.3.2, p. 416. The integral lattice `M^+_j` viewed as a
`P^+_{w,j,A}`-submodule inside the punctured fibre `M_j = PullbackModule (globalToPuncturedDisc ...) M`,
generated by the image of the global module `M`. -/
@[expose] def ambientLattice {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    Submodule (DivisionDisc G v w (𝓞 F) j)
      (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier) :=
  Submodule.span (DivisionDisc G v w (𝓞 F) j)
    (Set.range (PullbackModule.toBase (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier))

section AmbientLatticeAux

private theorem pullback_span {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] (f : A →+* B) :
    Submodule.span B (Set.range (PullbackModule.toBase f M)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    have h := Submodule.subset_span (R := B)
      (Set.mem_range_self m : PullbackModule.toBase f M m ∈ Set.range (PullbackModule.toBase f M))
    simpa only [PullbackModule.toBase_apply, PullbackModule.smul_tmul, mul_one] using
      Submodule.smul_mem _ b h
  | add x y hx hy => exact Submodule.add_mem _ (hx (Submodule.mem_top)) (hy (Submodule.mem_top))

private def integralPullbackMap {O K M V : Type*} [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup M] [Module O M] [AddCommGroup V] [Module O V]
    [Module K V] [IsScalarTower O K V]
    (e : PullbackModule (algebraMap O K) M ≃ₗ[K] V) : M →ₗ[O] V where
  toFun m := e (PullbackModule.tmul (algebraMap O K) 1 m)
  map_add' x y := by rw [PullbackModule.tmul_add, map_add]
  map_smul' a m := by
    rw [PullbackModule.tmul_smul, one_mul]
    have h := PullbackModule.smul_tmul (algebraMap O K) (algebraMap O K a) 1 m
    rw [mul_one] at h
    rw [← h, map_smul, algebraMap_smul, RingHom.id_apply]

private theorem integralPullbackMap_full {O K M V : Type*} [CommRing O] [IsDomain O]
    [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup M] [Module O M] [Module.Finite O M]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    (e : PullbackModule (algebraMap O K) M ≃ₗ[K] V) :
    (LinearMap.range (integralPullbackMap e)).IsFullLattice K where
  toIsLattice := Submodule.IsLattice.of_fg K (Submodule.fg_range _)
  span_eq_top := by
    have h : ((LinearMap.range (integralPullbackMap e) : Submodule O V) : Set V) =
        e.toLinearMap '' Set.range (PullbackModule.toBase (algebraMap O K) M) := by
      rw [LinearMap.coe_range, ← Set.range_comp]
      congr 1
      funext x
      simp only [Function.comp_apply, PullbackModule.toBase_apply, integralPullbackMap,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap]
    rw [h, ← Submodule.map_span e.toLinearMap, pullback_span, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]

private theorem ambientLattice_eq_range {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    ambientLattice X v w j = LinearMap.range
      (integralPullbackMap (divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier)) := by
  let f := globalToDivisionDisc G v w (𝓞 F) j
  let m := integralPullbackMap (divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier)
  have h : (fun x => m (PullbackModule.toBase f X.carrier x)) =
      PullbackModule.toBase (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier := by
    funext x
    simp only [m, integralPullbackMap, LinearMap.coe_mk, AddHom.coe_mk, PullbackModule.toBase_apply,
      divisionToPuncturedEquiv_tmul, map_one, one_mul, f]
  rw [ambientLattice, ← h, Set.range_comp', ← Submodule.map_span, pullback_span,
    Submodule.map_top]

end AmbientLatticeAux

/-- Paper: Complete IV.2.3.1, p. 416. The integral lattice `M^+_j` is a full `P^+_{w,j,A}`-lattice
in the punctured fibre `M_j`. -/
theorem ambientLattice_isFullLattice {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (ambientLattice X v w j).IsFullLattice (PuncturedDivisionDisc G v w (𝓞 F) j) := by
  have := divisionDisc_isDomain G hw j
  let := puncturedDivisionDiscField G hw j
  have := puncturedDivisionDisc_isFractionRing G hw j
  have : Module.Finite (DivisionDisc G v w (𝓞 F) j)
      (PullbackModule (globalToDivisionDisc G v w (𝓞 F) j) X.carrier) :=
    inferInstanceAs (Module.Finite (ScalarTarget (globalToDivisionDisc G v w (𝓞 F) j))
      (ScalarTarget (globalToDivisionDisc G v w (𝓞 F) j) ⊗[GlobalDisc F H (𝓞 F)] X.carrier))
  rw [ambientLattice_eq_range]
  exact integralPullbackMap_full _

section IntegralPullbackInjectivity

private theorem integralPullbackMap_injective {O K M V : Type*}
    [CommRing O] [CommRing K] [Algebra O K] [AddCommGroup M] [Module O M] [Module.Flat O M]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    (e : PullbackModule (algebraMap O K) M ≃ₗ[K] V)
    (hk : Function.Injective (algebraMap O K)) :
    Function.Injective (integralPullbackMap e) := by
  let k := algebraMap O K
  let f := Algebra.linearMap O (ScalarTarget k)
  have hf : Function.Injective f := hk
  apply e.injective.comp
  have hi := (Module.Flat.rTensor_preserves_injective_linearMap f hf).comp
    (TensorProduct.lid O M).symm.injective
  intro x y h
  apply hi
  simpa only [Function.comp_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    f, Algebra.linearMap_apply, map_one, PullbackModule, PullbackModule.tmul, ScalarTarget.ringEquiv,
    RingEquiv.symm_refl, RingEquiv.refl_apply] using h

end IntegralPullbackInjectivity

/-- Paper: Complete IV.2.3.1, p. 416. The restriction `P^+_{w,j,A} ⊗_S M` maps isomorphically
onto `ambientLattice X v w j ⊆ M_j`, carrying `a ⊗ m` to `a` times the image of `1 ⊗ m`. -/
theorem ambientLattice_equiv {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    ∃ e : PullbackModule (globalToDivisionDisc G v w (𝓞 F) j) X.carrier
        ≃ₗ[DivisionDisc G v w (𝓞 F) j] ambientLattice X v w j,
      ∀ (a : DivisionDisc G v w (𝓞 F) j) (m : X.carrier),
        (e (PullbackModule.tmul (globalToDivisionDisc G v w (𝓞 F) j) a m)).val =
          algebraMap (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j) a •
            PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 m := by
  have := divisionDisc_isDomain G hw j
  have := puncturedDivisionDisc_isFractionRing G hw j
  let f := globalToDivisionDisc G v w (𝓞 F) j
  have : Module.Projective (DivisionDisc G v w (𝓞 F) j) (PullbackModule f X.carrier) :=
    inferInstanceAs (Module.Projective (ScalarTarget f)
      (ScalarTarget f ⊗[GlobalDisc F H (𝓞 F)] X.carrier))
  let e := divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier
  let m := integralPullbackMap e
  let iso := LinearEquiv.ofInjective m
    (integralPullbackMap_injective e (IsFractionRing.injective _ _))
  refine ⟨iso.trans (LinearEquiv.ofEq _ _ (ambientLattice_eq_range X v w j).symm), fun a x => ?_⟩
  show m (PullbackModule.tmul f a x) = _
  simp only [m, e, integralPullbackMap, LinearMap.coe_mk, AddHom.coe_mk, f,
    divisionToPuncturedEquiv_tmul, one_mul, PullbackModule.smul_tmul, mul_one]

/-- Paper: Complete IV.2.3.1, p. 416. The source lattice `f_{j+1}^* M^+_j` viewed as a
`P^+_{w,j+1,A}`-submodule inside `f_{j+1}^* M_j` (corresponding to `HN.latticeBaseChange` of
`ambientLattice X v w j`). -/
@[expose] def frobAmbientLattice {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Submodule (DivisionDisc G v w (𝓞 F) (j + 1))
      (PullbackModule (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier)) :=
  Submodule.span (DivisionDisc G v w (𝓞 F) (j + 1))
    (Set.range fun x : ambientLattice X v w j =>
      PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j) 1 (x : _))

section FrobLatticeAux

private theorem mapped_latticeBaseChange {O S K L V P : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra O K] [IsFractionRing O K]
    [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra O S] [Algebra O L] [Algebra K L] [IsScalarTower O K L] [IsScalarTower O S L]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    [AddCommGroup P] [Module S P] [Module L P] [IsScalarTower S L P]
    (e : L ⊗[K] V ≃ₗ[L] P) (A : Submodule O V) :
    (HN.latticeBaseChange S K L A).map (e.toLinearMap.restrictScalars S) =
      Submodule.span S (Set.range fun x : A => e (1 ⊗ₜ[K] (x : V))) := by
  rw [HN.latticeBaseChange_eq, Set.image_eq_range, Submodule.map_span, ← Set.range_comp]
  rfl

end FrobLatticeAux

/-- Paper: Complete IV.2.3.1, p. 416. The Frobenius-pulled-back lattice `f_{j+1}^* M^+_j` is a
full `P^+_{w,j+1,A}`-lattice in `f_{j+1}^* M_j`. -/
theorem frobAmbientLattice_isFullLattice {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (frobAmbientLattice X hw j).IsFullLattice (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)) := by
  let s := canonicalLocalGround g hw
  let O := DivisionDisc G v w (𝓞 F) j
  let S := DivisionDisc G v w (𝓞 F) (j + 1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) j
  let L := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let d := divisionDiscFrob G (𝓞 F) s j
  let f := puncturedDiscFrob G (𝓞 F) s j
  have : IsDomain O := divisionDisc_isDomain G hw j
  have : IsDomain S := divisionDisc_isDomain G hw (j + 1)
  have : IsDiscreteValuationRing O := divisionDisc_isDiscreteValuationRing G hw j
  have : IsDiscreteValuationRing S := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let : Field K := puncturedDivisionDiscField G hw j
  let : Field L := puncturedDivisionDiscField G hw (j + 1)
  have : IsFractionRing O K := puncturedDivisionDisc_isFractionRing G hw j
  have : IsFractionRing S L := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let : Algebra O S := d.toAlgebra
  let : Algebra K L := f.toAlgebra
  let : Algebra O L := ((algebraMap S L).comp d).toAlgebra
  have : IsScalarTower O S L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq'
    (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j).symm
  have := ambientLattice_isFullLattice X hw j
  let V := PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier
  let e : L ⊗[K] V ≃ₗ[L] PullbackModule f V := LinearEquiv.refl L (L ⊗[K] V)
  have hl := HN.latticeBaseChange_full (S := S) (K := K) (F := L) (ambientLattice X v w j)
  let A := HN.latticeBaseChange S K L (ambientLattice X v w j)
  have : A.IsFullLattice L := hl
  have hA : A.map (e.toLinearMap.restrictScalars S) = frobAmbientLattice X hw j :=
    mapped_latticeBaseChange e (ambientLattice X v w j)
  rw [← hA]
  refine { toIsLattice := Submodule.IsLattice.of_fg L ((Submodule.IsLattice.fg L A).map _)
           span_eq_top := ?_ }
  rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span e.toLinearMap,
    Submodule.IsFullLattice.span_eq_top, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

section PullbackAdapter

/-- Bridge connecting `PullbackModule`-typed comparisons `f^* V ≃ₗ[F] W` directly to
`Masullo.PartIV.Shtukas.HN.divisorDegree` without introducing global `Algebra` diamonds. -/
@[expose] def pullbackDivisorDegree {O S K F V W : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra O K] [IsFractionRing O K]
    [Field F] [Algebra S F] [IsFractionRing S F]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    [AddCommGroup W] [Module S W] [Module F W] [IsScalarTower S F W]
    (fPlus : O →+* S) (fPunc : K →+* F)
    (hcomm : fPunc.comp (algebraMap O K) = (algebraMap S F).comp fPlus)
    (α : PullbackModule fPunc V ≃ₗ[F] W)
    (L : Submodule O V) (M : Submodule S W) (U : Submodule K V) (T : Submodule F W) : ℤ :=
  letI : Algebra O S := fPlus.toAlgebra
  letI : Algebra K F := fPunc.toAlgebra
  letI : Algebra O F := ((algebraMap S F).comp fPlus).toAlgebra
  letI : IsScalarTower O S F := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower O K F := IsScalarTower.of_algebraMap_eq' hcomm.symm
  let e : F ⊗[K] V ≃ₗ[F] PullbackModule fPunc V := LinearEquiv.refl F (F ⊗[K] V)
  HN.divisorDegree (O := O) (S := S) (K := K) (F := F) (e.trans α) L M U T

end PullbackAdapter

section HodgeTypeAux

open Module Submodule
open scoped Pointwise

section DiagonalColength

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] [Module R E]
  {ι : Type*} [Fintype ι]

private def diagonalSubmodule (b : Basis ι R E) (t : R) (m : ι → ℕ) : Submodule R E :=
  span R (Set.range fun i ↦ t ^ m i • b i)

private theorem diagonalSubmodule_const (b : Basis ι R E) (t : R) (k : ℕ) :
    diagonalSubmodule b t (fun _ ↦ k) = t ^ k • (⊤ : Submodule R E) := by
  rw [← b.span_eq, smul_span, ← Set.range_smul, diagonalSubmodule]

private theorem diagonalSubmodule_sup (b : Basis ι R E) (t : R) (m : ι → ℕ) (k : ℕ) :
    diagonalSubmodule b t m ⊔ diagonalSubmodule b t (fun _ ↦ k) =
      diagonalSubmodule b t (fun i ↦ min (m i) k) := by
  have hgen {j : ι} {a : ℕ} {S : Submodule R E} {d : ℕ} (had : a ≤ d)
      (ha : t ^ a • b j ∈ S) : t ^ d • b j ∈ S := by
    rw [← Nat.sub_add_cancel had, pow_add, mul_smul]
    exact S.smul_mem _ ha
  refine le_antisymm (sup_le (span_le.mpr ?_) (span_le.mpr ?_)) (span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact hgen (min_le_left _ _) (subset_span (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    exact hgen (min_le_right _ _) (subset_span (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rcases le_total (m i) k with h | h
    · rw [min_eq_left h]
      exact mem_sup_left (subset_span (Set.mem_range_self i))
    · rw [min_eq_right h]
      exact mem_sup_right (subset_span (Set.mem_range_self i))

/-- The colength of a diagonal submodule is the sum of its uniformizer exponents. -/
private theorem diagonalSubmodule_length [IsDomain R] [IsDiscreteValuationRing R]
    (b : Basis ι R E) {t : R} (ht : Irreducible t) (m : ι → ℕ) :
    length R (E ⧸ diagonalSubmodule b t m) = ∑ i, (m i : ℕ∞) := by
  classical
  let I (i : ι) : Ideal R := Ideal.span {t ^ m i}
  let P : Submodule R (ι → R) := Submodule.pi Set.univ I
  have hmap : (diagonalSubmodule b t m).map b.equivFun.toLinearMap = P := by
    refine le_antisymm (map_le_iff_le_comap.mpr (span_le.mpr ?_)) ?_
    · rintro _ ⟨i, rfl⟩
      apply Submodule.mem_pi.mpr
      intro j _
      rw [LinearEquiv.coe_toLinearMap, map_smul, Pi.smul_apply,
        Basis.equivFun_apply, Basis.repr_self]
      by_cases hij : i = j
      · subst j
        rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
        exact Ideal.subset_span (Set.mem_singleton _)
      · rw [Finsupp.single_eq_of_ne (Ne.symm hij), smul_zero]
        exact (I j).zero_mem
    · intro x hx
      have hdiv (i : ι) : ∃ a : R, a * t ^ m i = x i :=
        Ideal.mem_span_singleton'.1 ((Submodule.mem_pi.1 hx) i (Set.mem_univ i))
      choose a ha using hdiv
      refine ⟨b.equivFun.symm x, ?_, b.equivFun.apply_symm_apply x⟩
      rw [Basis.equivFun_symm_apply]
      refine sum_mem fun i _ ↦ ?_
      rw [← ha i, mul_smul]
      exact (diagonalSubmodule b t m).smul_mem _ (subset_span (Set.mem_range_self i))
  let e := (Submodule.Quotient.equiv _ P b.equivFun hmap).trans (Submodule.quotientPi I)
  rw [e.length_eq, Module.length_pi_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  show length R (R ⧸ Ideal.span {t ^ m i}) = _
  rw [← Ideal.span_singleton_pow, ← ht.maximalIdeal_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- Consecutive truncated sums recover the number of exponents above each threshold. -/
private theorem monotone_eq_of_sum_min_eq {n : ℕ} {m m' : Fin n → ℕ}
    (hm : Monotone m) (hm' : Monotone m')
    (h : ∀ k : ℕ, ∑ i, min (m i) k = ∑ i, min (m' i) k) : m = m' := by
  have sum_succ (f : Fin n → ℕ) (k : ℕ) :
      ∑ i, min (f i) (k + 1) =
        (∑ i, min (f i) k) + (Finset.univ.filter fun i ↦ k < f i).card := by
    suffices ∑ i, min (f i) (k + 1) =
        (∑ i, min (f i) k) + ∑ i, (if k < f i then 1 else 0) by
      simpa only [Finset.sum_boole, Nat.cast_id] using this
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  have hcard (k : ℕ) : (Finset.univ.filter fun i ↦ k < m i).card =
      (Finset.univ.filter fun i ↦ k < m' i).card := by
    have hk := h (k + 1)
    rw [sum_succ m, sum_succ m', h k] at hk
    exact Nat.add_left_cancel hk
  have hp (k : ℕ) : (Finset.univ.filter fun i ↦ m i ≤ k).card =
      (Finset.univ.filter fun i ↦ m' i ≤ k).card := by
    have hs (f : Fin n → ℕ) :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i ↦ f i ≤ k)
    have h₁ := hs m
    have h₂ := hs m'
    simp only [not_le] at h₁ h₂
    rw [hcard k] at h₁
    omega
  funext j
  have hle (k : ℕ) : m j ≤ k ↔ m' j ≤ k := by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone hm,
      ← Tuple.lt_card_le_iff_apply_le_of_monotone hm', hp]
  exact le_antisymm ((hle _).2 le_rfl) ((hle _).1 le_rfl)

end DiagonalColength

section OrderedBases

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  (L M : Submodule R V)

private theorem uniformizer_pow_smul_le [L.IsFullLattice K] {ι : Type*} [Fintype ι]
    (c : Basis ι R M) {t : R} (ht : Irreducible t) :
    ∃ N : ℕ, t ^ N • M ≤ L := by
  classical
  have h (i : ι) : ∃ n : ℕ, t ^ n • (c i : V) ∈ L := by
    have hspan : (c i : V) ∈ span K (L : Set V) := by
      rw [IsFullLattice.span_eq_top]
      exact mem_top
    obtain ⟨r, hr⟩ := multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors R) K (L : Set V) (c i : V) hspan
    rw [Submodule.span_eq] at hr
    obtain ⟨n, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.coe_ne_zero r) ht
    refine ⟨n, ?_⟩
    have hu' := L.smul_mem (↑u⁻¹ : R) hr
    rwa [Submonoid.smul_def, hu, ← mul_smul, ← mul_assoc, Units.inv_mul, one_mul] at hu'
  choose n hn using h
  let N := Finset.univ.sup n
  refine ⟨N, fun _ hx ↦ ?_⟩
  obtain ⟨x, hxM, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hx
  obtain ⟨a, rfl⟩ := c.mem_submodule_iff'.1 hxM
  rw [Finset.smul_sum]
  refine sum_mem fun i _ ↦ ?_
  have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  rw [smul_comm (t ^ N) (a i), ← Nat.sub_add_cancel hi, pow_add, mul_smul]
  exact L.smul_mem _ (L.smul_mem _ (hn i))

private theorem uniformizer_smul_eq_iff {t : R} (ht : Irreducible t)
    {N m : ℕ} {a : ℤ} (hm : (m : ℤ) = a + N) (x y : V) :
    t ^ N • y = t ^ m • x ↔ y = algebraMap R K t ^ a • x := by
  have htK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  have hmul : algebraMap R K t ^ N * algebraMap R K t ^ a = algebraMap R K t ^ m := by
    rw [mul_comm, ← zpow_natCast _ N, ← zpow_add₀ htK, ← hm, zpow_natCast]
  have hunit : IsUnit (algebraMap R K t ^ N) := (pow_ne_zero N htK).isUnit
  rw [← algebraMap_smul K (t ^ N), ← algebraMap_smul K (t ^ m), map_pow, map_pow,
    ← hmul, mul_smul, hunit.smul_bijective.injective.eq_iff]

private def scaledLatticeEquiv [IsTorsionFree R V] {t : R} (ht : Irreducible t) {N : ℕ}
    (h : t ^ N • M ≤ L) : M ≃ₗ[R] ((t ^ N • M).comap L.subtype) :=
  let s := DistribSMul.toLinearMap R V (t ^ N)
  have hs : Function.Injective s := smul_right_injective V (pow_ne_zero N ht.ne_zero)
  (equivMapOfInjective s hs M).trans (comapSubtypeEquivOfLe h).symm

private theorem scaledLatticeEquiv_apply [IsTorsionFree R V] {t : R} (ht : Irreducible t) {N : ℕ}
    (h : t ^ N • M ≤ L) (x : M) :
    (((scaledLatticeEquiv L M ht h x : _) : L) : V) = t ^ N • (x : V) :=
  rfl

variable [L.IsFullLattice K] [M.IsFullLattice K]

private theorem latticeTransition_exists_monotone {t : R} (ht : Irreducible t) :
    ∃ a : Fin (finrank K V) → ℤ, Monotone a ∧
      ∃ (b : Basis _ R L) (c : Basis _ R M),
        ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V) := by
  let latticeBasis (P : Submodule R V) [P.IsFullLattice K] : Basis (Fin (finrank K V)) R P :=
    have := IsLattice.free K P
    have := IsLattice.finite K P
    finBasisOfFinrankEq R P (IsFullLattice.finrank_eq K P)
  obtain ⟨N, hN⟩ := uniformizer_pow_smul_le (K := K) L M (latticeBasis M) ht
  have : IsTorsionFree R V := Module.IsTorsionFree.trans_faithfulSMul R K V
  let e := scaledLatticeEquiv L M ht hN
  have hrank : finrank R ((t ^ N • M).comap L.subtype) = finrank R L := by
    rw [← e.finrank_eq, IsFullLattice.finrank_eq K M, IsFullLattice.finrank_eq K L]
  obtain ⟨b, d, c, hc⟩ := exists_smith_normal_form_of_rank_eq (latticeBasis L) hrank
  have hd (i : Fin (finrank K V)) : d i ≠ 0 := by
    intro hi
    apply c.ne_zero i
    have hc0 : (c i : L) = 0 := by rw [hc, hi, zero_smul]
    exact Subtype.coe_injective hc0
  choose m u hu using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hd i) ht
  let b' := b.unitsSMul u
  let c' := c.map e.symm
  have hdiag (i : Fin (finrank K V)) : (c' i : V) =
      algebraMap R K t ^ ((m i : ℤ) - N) • (b' i : V) := by
    apply (uniformizer_smul_eq_iff (K := K) ht
      (Int.sub_add_cancel (m i : ℤ) N).symm _ _).1
    have he : e (c' i) = c i := by
      rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    calc
      t ^ N • (c' i : V) = ((c i : L) : V) := by
        rw [← he]
        exact (scaledLatticeEquiv_apply L M ht hN (c' i)).symm
      _ = t ^ m i • (b' i : V) := by
        simp only [hc, b', Basis.unitsSMul_apply, Units.smul_def, hu, mul_smul,
          Submodule.coe_smul_of_tower]
        exact smul_comm (↑(u i) : R) (t ^ m i) (b i : V)
  let σ := Tuple.sort m
  refine ⟨fun i ↦ (m (σ i) : ℤ) - N, fun i j hij ↦ ?_,
    b'.reindex σ.symm, c'.reindex σ.symm, fun i ↦ ?_⟩
  · exact sub_le_sub_right (Int.ofNat_le.2 (Tuple.monotone_sort m hij)) _
  · simpa only [Basis.reindex_apply, Equiv.symm_symm] using hdiag (σ i)

private theorem latticeTransition_truncated_length [IsTorsionFree R V] {t : R} (ht : Irreducible t)
    {N : ℕ} (hN : t ^ N • M ≤ L) {ι : Type*} [Fintype ι]
    (b : Basis ι R L) (c : Basis ι R M) (m : ι → ℕ)
    (h : ∀ i, t ^ N • (c i : V) = t ^ m i • (b i : V)) (k : ℕ) :
    length R (L ⧸ ((t ^ N • M).comap L.subtype ⊔ t ^ k • (⊤ : Submodule R L))) =
      ∑ i, ((min (m i) k : ℕ) : ℕ∞) := by
  let U := (t ^ N • M).comap L.subtype
  let d := c.map (scaledLatticeEquiv L M ht hN)
  have hd (i : ι) : (d i : L) = t ^ m i • b i := by
    refine Subtype.coe_injective ?_
    simpa only [d, Basis.map_apply, scaledLatticeEquiv_apply, Submodule.coe_smul_of_tower] using h i
  have hU : U = diagonalSubmodule b t m := by
    rw [← U.range_subtype, ← Submodule.map_top, ← d.span_eq, Submodule.map_span,
      ← Set.range_comp, diagonalSubmodule]
    congr 2
    exact funext hd
  change length R (L ⧸ (U ⊔ t ^ k • (⊤ : Submodule R L))) = _
  rw [hU, ← diagonalSubmodule_const b, diagonalSubmodule_sup]
  exact diagonalSubmodule_length b ht _

private theorem latticeTransition_monotone_unique {t : R} (ht : Irreducible t)
    {a a' : Fin (finrank K V) → ℤ} (ha : Monotone a) (ha' : Monotone a')
    (b : Basis _ R L) (c : Basis _ R M) (b' : Basis _ R L) (c' : Basis _ R M)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V))
    (h' : ∀ i, (c' i : V) = algebraMap R K t ^ a' i • (b' i : V)) :
    a = a' := by
  let N := Finset.univ.sup fun i ↦ max (-a i).toNat (-a' i).toNat
  let m (i : Fin (finrank K V)) := (a i + N).toNat
  let m' (i : Fin (finrank K V)) := (a' i + N).toNat
  have hbound (i : Fin (finrank K V)) : max (-a i).toNat (-a' i).toNat ≤ N :=
    Finset.le_sup (f := fun j ↦ max (-a j).toNat (-a' j).toNat) (Finset.mem_univ i)
  have hm (i : Fin (finrank K V)) : (m i : ℤ) = a i + N := by
    have hi := (le_max_left (-a i).toNat (-a' i).toNat).trans (hbound i)
    exact Int.toNat_of_nonneg (by omega)
  have hm' (i : Fin (finrank K V)) : (m' i : ℤ) = a' i + N := by
    have hi := (le_max_right (-a i).toNat (-a' i).toNat).trans (hbound i)
    exact Int.toNat_of_nonneg (by omega)
  have hc (i : Fin (finrank K V)) := (uniformizer_smul_eq_iff (K := K) ht (hm i) _ _).2 (h i)
  have hc' (i : Fin (finrank K V)) := (uniformizer_smul_eq_iff (K := K) ht (hm' i) _ _).2 (h' i)
  have hN : t ^ N • M ≤ L := by
    suffices ∀ i, t ^ N • (c i : V) ∈ L by
      rw [← M.range_subtype, ← Submodule.map_top, ← c.span_eq, map_span, smul_span, ← Set.range_comp,
        ← Set.range_smul]
      exact span_le.mpr (Set.range_subset_iff.mpr this)
    intro i
    rw [hc i]
    exact L.smul_mem _ (b i).property
  have : IsTorsionFree R V := Module.IsTorsionFree.trans_faithfulSMul R K V
  -- These truncated quotients depend only on the lattices and the common shift.
  have hcount (k : ℕ) : ∑ i, min (m i) k = ∑ i, min (m' i) k := by
    have hlen := (latticeTransition_truncated_length L M ht hN b c m hc k).symm.trans
      (latticeTransition_truncated_length L M ht hN b' c' m' hc' k)
    exact ENat.natCast_inj.mp (by simpa only [Nat.cast_sum] using hlen)
  have heq := monotone_eq_of_sum_min_eq (m := m) (m' := m')
    (fun i j hij ↦ Int.toNat_le_toNat (add_le_add (ha hij) le_rfl))
    (fun i j hij ↦ Int.toNat_le_toNat (add_le_add (ha' hij) le_rfl)) hcount
  funext i
  exact add_right_cancel ((hm i).symm.trans ((congrArg Nat.cast (congrFun heq i)).trans (hm' i)))

/-- For a fixed uniformizer, there is exactly one nondecreasing exponent vector relating
a basis of the first full lattice to a basis of the second. -/
private theorem latticeTransition_existsUnique_monotone {t : R} (ht : Irreducible t) :
    ∃! a : Fin (finrank K V) → ℤ, Monotone a ∧
      ∃ (b : Basis _ R L) (c : Basis _ R M),
        ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V) := by
  obtain ⟨a, ha, b, c, h⟩ := latticeTransition_exists_monotone (K := K) L M ht
  refine ⟨a, ⟨ha, b, c, h⟩, ?_⟩
  rintro a' ⟨ha', b', c', h'⟩
  exact latticeTransition_monotone_unique (K := K) L M ht ha' ha b' c' b c h' h

end OrderedBases

private theorem pullback_finrank {R K M : Type*} [CommRing R] [Field K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (f : R →+* K) (r : ℕ) (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) :
    Module.finrank K (PullbackModule f M) = r := by
  let : Algebra R K := f.toAlgebra
  let e : K ⊗[R] M ≃ₗ[K] PullbackModule f M := LinearEquiv.refl K (K ⊗[R] M)
  let p : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  have h := Module.rankAtStalk_baseChange (R := R) (M := M) p
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  exact e.finrank_eq.symm.trans (h.trans (hr _))

end HodgeTypeAux

/-- Paper: Complete IV.2.3.1, p. 416. Existence and uniqueness of the Hodge type
`λ_{x,1} ≥ ⋯ ≥ λ_{x,r}` at `x = (w, j + 1)`: there is a unique antitone tuple `lam : Fin r → ℤ`
such that in suitable `P^+_{j+1}`-bases of `f_{j+1}^* M^+_j` and `M^+_{j+1}`, the matrix of
`α_{w, j+1}` is `diag(z_{j+1}^{λ_1}, ..., z_{j+1}^{λ_r})`. -/
theorem existsUnique_hodgeType {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    ∃! lam : Fin r → ℤ, Antitone lam ∧
      ∃ (a : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j + 1)) (frobAmbientLattice X hw j))
        (b : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j + 1))
          (ambientLattice X v w (j + 1))),
        let z : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
          (IsLocalization.Away.algebraMap_isUnit
            (S := PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
            (divisionFactorDisc G v w (𝓞 F) (j + 1))).unit
        ∀ i : Fin r, X.edge v w hw j (a i : _) = ((z ^ lam i : _) : _) • (b i : _) := by
  let O := DivisionDisc G v w (𝓞 F) (j + 1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  have : IsDomain O := divisionDisc_isDomain G hw (j + 1)
  have : IsDiscreteValuationRing O := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let : Field K := puncturedDivisionDiscField G hw (j + 1)
  have : IsFractionRing O K := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let A := frobAmbientLattice X hw j
  let B := ambientLattice X v w (j + 1)
  have : A.IsFullLattice K := frobAmbientLattice_isFullLattice X hw j
  have : B.IsFullLattice K := ambientLattice_isFullLattice X hw (j + 1)
  let W := PullbackModule (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) X.carrier
  let α := X.edge v w hw j
  let C := A.map (α.toLinearMap.restrictScalars O)
  have : C.IsFullLattice K := Submodule.IsFullLattice.map A α
  let e := Submodule.equivMapOfInjective (α.toLinearMap.restrictScalars O) α.injective A
  have he (x : A) : (e x : _) = α (x : _) :=
    Submodule.coe_equivMapOfInjective_apply _ _ _ _
  let z := divisionFactorDisc G v w (𝓞 F) (j + 1)
  have hz : Irreducible z := divisionFactorDisc_irreducible G hw (j + 1)
  have hfin : Module.finrank K (PullbackModule
      (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) X.carrier) = r :=
    pullback_finrank _ r X.rank_eq
  have hsnf := latticeTransition_existsUnique_monotone (K := K) B C hz
  rw [hfin] at hsnf
  obtain ⟨lam, ⟨hm, b, a, hab⟩, hu⟩ := hsnf
  let σ : Equiv.Perm (Fin r) := Fin.revPerm
  let q : Kˣ := (IsLocalization.Away.algebraMap_isUnit (S := K) z).unit
  have hq (n : ℤ) : (q ^ n : Kˣ).val = (algebraMap O K z) ^ n := by
    rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
  refine ⟨lam ∘ Fin.rev, ⟨fun i k hik => hm (Fin.rev_le_rev.mpr hik), ?_⟩, ?_⟩
  · refine ⟨(a.map e.symm).reindex σ, b.reindex σ, fun i => ?_⟩
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, σ, Fin.revPerm_symm,
      Fin.revPerm_apply, Function.comp_apply, Units.smul_def]
    rw [show α ((e.symm (a (Fin.rev i)) : A) : _) = (a (Fin.rev i) : _) by
      rw [← he, LinearEquiv.apply_symm_apply]]
    exact (hab (Fin.rev i)).trans (congrArg (fun s : K => s • (b (Fin.rev i) : W))
      (hq (lam (Fin.rev i)))).symm
  · rintro mu ⟨hmu, a', b', hab'⟩
    have hEq : mu ∘ Fin.rev = lam := hu _ ⟨fun i k hik => hmu (Fin.rev_le_rev.mpr hik),
      b'.reindex σ, (a'.map e).reindex σ, fun i => by
        simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, σ, Fin.revPerm_symm,
          Fin.revPerm_apply, Function.comp_apply, he]
        have hh := hab' (Fin.rev i)
        rw [Units.smul_def] at hh
        exact hh.trans (congrArg (fun s : K => s • (b' (Fin.rev i) : W))
          (hq (mu (Fin.rev i))))⟩
    funext i
    simpa only [Function.comp_apply, Fin.rev_rev] using congrFun hEq (Fin.rev i)

/-- Paper: Complete IV.2.3.1, p. 416. The Hodge type `λ_{x,1} ≥ ⋯ ≥ λ_{x,r}` of a shtuka `X`
at `x = (w, j + 1)`. -/
def hodgeType {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) : Fin r → ℤ :=
  (existsUnique_hodgeType X hw j).choose

/-- Paper: Complete IV.2.3.1, p. 416. Characterizing property of `hodgeType`: it is antitone
(`λ_{x,1} ≥ ⋯ ≥ λ_{x,r}`) and gives the diagonal elementary-divisor normal form of `α_{w, j+1}`
in suitable integral bases of `f_{j+1}^* M^+_j` and `M^+_{j+1}`. -/
theorem hodgeType_spec {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Antitone (hodgeType X hw j) ∧
      ∃ (a : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j + 1)) (frobAmbientLattice X hw j))
        (b : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j + 1))
          (ambientLattice X v w (j + 1))),
        let z : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
          (IsLocalization.Away.algebraMap_isUnit
            (S := PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
            (divisionFactorDisc G v w (𝓞 F) (j + 1))).unit
        ∀ i : Fin r,
          X.edge v w hw j (a i : _) = ((z ^ hodgeType X hw j i : _) : _) • (b i : _) :=
  (existsUnique_hodgeType X hw j).choose_spec.1

/-- Paper: Complete IV.2.3.1, (IV.2.3.1.1) (`sht:degree`), p. 416. The local degree `δ_{w,j+1}(M)`
of a shtuka `X` at `(w, j + 1)`, defined directly via `HN.divisorDegree` (with the sign convention
that poles contribute positively). -/
@[expose] def localDegreeAt {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) : ℤ :=
  let s := canonicalLocalGround g hw
  letI := divisionDisc_isDomain G hw j
  letI := divisionDisc_isDiscreteValuationRing G hw j
  letI := divisionDisc_isDomain G hw (j + 1)
  letI := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  letI := puncturedDivisionDiscField G hw j
  letI := puncturedDivisionDiscField G hw (j + 1)
  letI := puncturedDivisionDisc_isFractionRing G hw j
  letI := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  pullbackDivisorDegree
    (divisionDiscFrob G (𝓞 F) s j) (puncturedDiscFrob G (𝓞 F) s j)
    (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j)
    (X.edge v w hw j) (ambientLattice X v w j) (ambientLattice X v w (j + 1)) ⊤ ⊤

section DegreeAux

private theorem localDegreeAt_eq_latticeDegree {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw (j + 1)
    letI := divisionDisc_isDiscreteValuationRing G hw (j + 1)
    letI := puncturedDivisionDiscField G hw (j + 1)
    letI := puncturedDivisionDisc_isFractionRing G hw (j + 1)
    localDegreeAt X hw j =
      HN.localDegree (X.edge v w hw j) (frobAmbientLattice X hw j) (ambientLattice X v w (j + 1)) := by
  let s := canonicalLocalGround g hw
  let O := DivisionDisc G v w (𝓞 F) j
  let S := DivisionDisc G v w (𝓞 F) (j + 1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) j
  let L := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let d := divisionDiscFrob G (𝓞 F) s j
  let f := puncturedDiscFrob G (𝓞 F) s j
  have : IsDomain O := divisionDisc_isDomain G hw j
  have : IsDomain S := divisionDisc_isDomain G hw (j + 1)
  have : IsDiscreteValuationRing O := divisionDisc_isDiscreteValuationRing G hw j
  have : IsDiscreteValuationRing S := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let : Field K := puncturedDivisionDiscField G hw j
  let : Field L := puncturedDivisionDiscField G hw (j + 1)
  have : IsFractionRing O K := puncturedDivisionDisc_isFractionRing G hw j
  have : IsFractionRing S L := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let : Algebra O S := d.toAlgebra
  let : Algebra K L := f.toAlgebra
  let : Algebra O L := ((algebraMap S L).comp d).toAlgebra
  have : IsScalarTower O S L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq'
    (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j).symm
  let V := PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier
  let e : L ⊗[K] V ≃ₗ[L] PullbackModule f V := LinearEquiv.refl L (L ⊗[K] V)
  let α := X.edge v w hw j
  let A := ambientLattice X v w j
  let B := ambientLattice X v w (j + 1)
  have hf : Irreducible (algebraMap O S (divisionFactorDisc G v w (𝓞 F) j)) :=
    (divisionDiscFrob_uniformizer_associated G hw j).symm.irreducible
      (divisionFactorDisc_irreducible G hw (j + 1))
  have : Module.Flat O S :=
    HN.flat_of_uniformizer (divisionFactorDisc_irreducible G hw j) hf
  have hd := HN.divisorDegree_eq (O := O) (S := S) (K := K) (F := L)
    (e.trans α) A B ⊤ ⊤
  rw [Submodule.baseChange_top, HN.saturated_eq, HN.saturated_eq,
    Submodule.restrictScalars_top, Submodule.restrictScalars_top, inf_top_eq, inf_top_eq] at hd
  have hA : (HN.latticeBaseChange S K L A).map (e.toLinearMap.restrictScalars S) =
      frobAmbientLattice X hw j := mapped_latticeBaseChange e A
  calc
    localDegreeAt X hw j = _ := rfl
    _ = _ := hd
    _ = _ := by
      rw [HN.localDegree_eq, HN.localDegree_eq, ← hA, ← Submodule.map_comp]
      rfl

end DegreeAux

/-- Paper: Complete IV.2.3.1, (IV.2.3.1.1) (`sht:degree`), p. 416. Determinant valuation formula
`δ_{w,j+1}(M) = -ord_{z_{j+1}} det(α_{w,j+1})` in any integral bases of `f_{j+1}^* M^+_j` and
`M^+_{j+1}` (connecting directly to `HN.localDegree_eq_neg_ord_det`). -/
theorem localDegreeAt_eq_neg_ord_det {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Module.Basis ι (DivisionDisc G v w (𝓞 F) (j + 1)) (frobAmbientLattice X hw j))
    (b : Module.Basis ι (DivisionDisc G v w (𝓞 F) (j + 1)) (ambientLattice X v w (j + 1))) :
    letI := divisionDisc_isDomain G hw (j + 1)
    letI := divisionDisc_isDiscreteValuationRing G hw (j + 1)
    letI := puncturedDivisionDiscField G hw (j + 1)
    letI := puncturedDivisionDisc_isFractionRing G hw (j + 1)
    letI := frobAmbientLattice_isFullLattice X hw j
    letI := ambientLattice_isFullLattice X hw (j + 1)
    localDegreeAt X hw j =
      -WithZero.log (Ring.ordFrac (DivisionDisc G v w (𝓞 F) (j + 1))
        (LinearMap.toMatrix
          (a.extendOfIsFullLattice (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)))
          (b.extendOfIsFullLattice (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)))
          (X.edge v w hw j).toLinearMap).det) := by
  have := divisionDisc_isDomain G hw (j + 1)
  have := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  have := frobAmbientLattice_isFullLattice X hw j
  have := ambientLattice_isFullLattice X hw (j + 1)
  exact (localDegreeAt_eq_latticeDegree X hw j).trans
    (HN.localDegree_eq_neg_ord_det (X.edge v w hw j) a b)

/-- Paper: Complete IV.2.3.1, (IV.2.3.1.1) (`sht:degree`), p. 416. Elementary-divisor formula:
`δ_{w,j+1}(M) = -∑_i λ_{x,i}`, so a pole (`λ_{x,i} < 0`) contributes positively. -/
theorem localDegreeAt_eq_neg_sum_hodgeType {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    localDegreeAt X hw j = -∑ i : Fin r, hodgeType X hw j i := by
  have := divisionDisc_isDomain G hw (j + 1)
  have := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  have := frobAmbientLattice_isFullLattice X hw j
  have := ambientLattice_isFullLattice X hw (j + 1)
  obtain ⟨_, a, b, hab⟩ := hodgeType_spec X hw j
  let O := DivisionDisc G v w (𝓞 F) (j + 1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let z : Kˣ := (IsLocalization.Away.algebraMap_isUnit (S := K)
    (divisionFactorDisc G v w (𝓞 F) (j + 1))).unit
  let lam := hodgeType X hw j
  have hdiag (i : Fin r) :
      X.edge v w hw j (a i : _) = (z ^ lam i) •
        (b i : PullbackModule (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) X.carrier) := hab i
  show localDegreeAt X hw j = -∑ i : Fin r, lam i
  have hm : LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K)
      (X.edge v w hw j).toLinearMap =
      Matrix.diagonal (fun i : Fin r => (z ^ lam i : Kˣ).val) := by
    ext i k
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, Module.Basis.extendOfIsFullLattice_apply,
      hdiag k, Units.smul_def, ← Module.Basis.extendOfIsFullLattice_apply K b k, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h : i = k
    · subst i
      simp only [Finsupp.single_eq_same, Matrix.diagonal_apply_eq]
    · simp only [Finsupp.single_eq_of_ne h, Matrix.diagonal_apply_ne _ h]
  rw [localDegreeAt_eq_neg_ord_det X hw j a b, hm, Matrix.det_diagonal, map_prod]
  have hz : Ring.ordFrac O z.val = WithZero.exp 1 := by
    rw [show (z : K) = algebraMap O K (divisionFactorDisc G v w (𝓞 F) (j + 1)) from
      IsUnit.unit_spec _]
    exact Ring.ordFrac_irreducible (divisionFactorDisc_irreducible G hw (j + 1))
  have hp (i : Fin r) : Ring.ordFrac O (z ^ lam i : Kˣ).val =
      WithZero.exp (lam i) := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hz, ← WithZero.exp_zsmul, Int.zsmul_eq_mul, mul_one]
  have hprod (t : Finset (Fin r)) :
      (∏ i ∈ t, WithZero.exp (lam i)) =
        WithZero.exp (∑ i ∈ t, lam i) := by
    classical
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, WithZero.exp_zero]
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, WithZero.exp_add, ih]
  change -(WithZero.log (∏ i : Fin r, Ring.ordFrac O
    (z ^ lam i : Kˣ).val)) = _
  simp only [hp, hprod, WithZero.log_exp]

section FrobIntegralAux

private theorem frobAmbientLattice_eq_range {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    frobAmbientLattice X hw j = LinearMap.range
      (integralPullbackMap
        (frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) (𝓞 F) j X.carrier)) := by
  let s := canonicalLocalGround g hw
  let d := divisionDiscFrob G (𝓞 F) s j
  let f := puncturedDiscFrob G (𝓞 F) s j
  let f₀ := globalToDivisionDisc G v w (𝓞 F) j
  let f₁ := globalToPuncturedDisc G v w (𝓞 F) j
  let k := algebraMap (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j)
  let k' := algebraMap (DivisionDisc G v w (𝓞 F) (j + 1))
    (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
  let u := integralPullbackMap (divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier)
  let t := integralPullbackMap (frobDivisionToPuncturedEquiv G s (𝓞 F) j X.carrier)
  have hc (m : PullbackModule f₀ X.carrier) :
      t (PullbackModule.toBase d _ m) = PullbackModule.tmul f 1 (u m) := by
    induction m using PullbackModule.inductionOn with
    | tmul b x =>
      simp only [t, u, integralPullbackMap, LinearMap.coe_mk, AddHom.coe_mk,
        PullbackModule.toBase_apply, s, d, f, f₀, frobDivisionToPuncturedEquiv_tmul,
        divisionToPuncturedEquiv_tmul, map_one, one_mul]
      have hs : PullbackModule.tmul f₁ (k b) x = (k b) • PullbackModule.tmul f₁ 1 x := by
        rw [PullbackModule.smul_tmul, mul_one]
      rw [hs, PullbackModule.tmul_smul, one_mul]
      exact congrArg (fun a => PullbackModule.tmul f a (PullbackModule.tmul f₁ 1 x))
        (RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j) b).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, PullbackModule.tmul_add]
  have hg : Set.range (fun x : ambientLattice X v w j => PullbackModule.tmul f 1
      (x : PullbackModule f₁ X.carrier)) =
      Set.range (fun m => t (PullbackModule.toBase d _ m)) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [ambientLattice_eq_range] at hx
      obtain ⟨m, rfl⟩ := hx
      exact ⟨m, hc m⟩
    · rintro ⟨m, rfl⟩
      have hm : u m ∈ ambientLattice X v w j := by
        rw [ambientLattice_eq_range]
        exact ⟨m, rfl⟩
      exact ⟨⟨u m, hm⟩, (hc m).symm⟩
  rw [frobAmbientLattice, hg, Set.range_comp', ← Submodule.map_span, pullback_span,
    Submodule.map_top]

end FrobIntegralAux

/-- Paper: Complete IV.2.3.1, p. 416. If the comparison `α_{w,j+1}` identifies the two ambient
lattices `f_{j+1}^* M^+_j` and `M^+_{j+1}`, then `δ_{w,j+1}(M) = 0`. -/
theorem localDegreeAt_eq_zero_of_identifiesLattices {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (hid : IdentifiesLattices X v w hw j) :
    localDegreeAt X hw j = 0 := by
  have := divisionDisc_isDomain G hw (j + 1)
  have := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  rw [localDegreeAt_eq_latticeDegree X hw j]
  apply HN.localDegree_of_map_eq
  obtain ⟨e, he⟩ := (identifiesLattices_iff X v w hw j).mp hid
  let s := canonicalLocalGround g hw
  let O := DivisionDisc G v w (𝓞 F) (j + 1)
  let f := frobDivisionToPuncturedEquiv G s (𝓞 F) j X.carrier
  let i := divisionToPuncturedEquiv G v w (𝓞 F) (j + 1) X.carrier
  let α := X.edge v w hw j
  have h : (α.toLinearMap.restrictScalars O).comp (integralPullbackMap f) =
      (integralPullbackMap i).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun he (integralPullbackMap f x)
    simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
      integralPullbackMap, LinearMap.coe_mk, AddHom.coe_mk, f, i, s, α, LinearEquiv.symm_apply_apply,
      PullbackModule.map_tmul] using hx.symm
  rw [frobAmbientLattice_eq_range, ambientLattice_eq_range, ← LinearMap.range_comp, h,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)]

/-- Paper: Complete IV.2.3.1, (IV.2.3.1.1) (`sht:degree`), p. 416. The local slope
`μ_{w,j+1}(M) = δ_{w,j+1}(M) / r` for a shtuka of positive rank. -/
@[expose] def localSlopeAt {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (_hr : 0 < r) : ℝ :=
  (localDegreeAt X hw j : ℝ) / (r : ℝ)

end LocalDegrees

/-! ### Global degree, slope, weights, and finite support (Definition IV.2.3.1.1) -/

section GlobalDegree

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete Definition IV.2.3.1.1 (`sht:finite`), p. 416. The finite-support hypothesis
for a shtuka `X` over `A = 𝓞 F`: the comparison `α_{w,j+1}` identifies the two ambient lattices
outside a finite set of pairs `(w, j)` (where `j : ℕ` indexes paper level `j + 1 ≥ 1`). -/
@[expose] def HasFiniteSupport {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) : Prop :=
  Set.Finite { p : HeightOneSpectrum (𝓞 H) × ℕ |
    ¬ IdentifiesLattices X (placeBelow F H p.1) p.1 (liesOver_placeBelow F H p.1) p.2 }

/-- Paper: Complete Definition IV.2.3.1.1, p. 416. The finite-support condition is preserved by
isomorphisms of shtukas. -/
theorem HasFiniteSupport.of_equiv {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y)
    (hX : HasFiniteSupport X) :
    HasFiniteSupport Y :=
  hX.subset fun p hY hX' => hY (IdentifiesLattices.of_equiv e (liesOver_placeBelow F H p.1) p.2 hX')

section TrivialSupportAux

private theorem trivialShtuka_identifies_at
    {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (r j : ℕ) :
    IdentifiesLattices (trivialShtuka G (𝓞 F) r) v w hw j := by
  let s := canonicalLocalGround g hw
  let f := globalToDivisionDisc G v w (𝓞 F) j
  let f' := globalToDivisionDisc G v w (𝓞 F) (j + 1)
  let k := algebraMap (DivisionDisc G v w (𝓞 F) (j + 1)) (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
  let d := divisionDiscFrob G (𝓞 F) s j
  let p := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
  let M := Fin r → GlobalDisc F H (𝓞 F)
  let e := ((PullbackModule.compEquiv f d M).trans (PullbackModule.piEquiv (d.comp f) r)).trans
    (PullbackModule.piEquiv f' r).symm
  have hlift : (divisionToPuncturedEquiv G v w (𝓞 F) (j + 1) M).toLinearMap.comp
      ((PullbackModule.map k e.toLinearMap).comp
        (frobDivisionToPuncturedEquiv G s (𝓞 F) j M).symm.toLinearMap) =
      (trivialRankEdge G (𝓞 F) s r j).toLinearMap := by
    apply PullbackModule.semilinear_ext (g := RingHom.id (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)))
    intro z
    induction z using PullbackModule.inductionOn with
    | add x y hx hy =>
      simp only [PullbackModule.tmul_add, map_add, hx, hy]
    | tmul q m =>
      apply (PullbackModule.piEquiv p r).injective
      funext i
      have h : ∀ (a : PuncturedDivisionDisc G v w (𝓞 F) (j + 1)) (x : PullbackModule f' M),
          PullbackModule.piEquiv p r
            (divisionToPuncturedEquiv G v w (𝓞 F) (j + 1) M (PullbackModule.tmul k a x)) i =
            a * k (PullbackModule.piEquiv f' r x i) :=
        by
          intro a x
          induction x using PullbackModule.inductionOn with
          | tmul b m =>
            rw [divisionToPuncturedEquiv_tmul]
            rw [PullbackModule.piEquiv_tmul, PullbackModule.piEquiv_tmul]
            dsimp only
            rw [map_mul, mul_assoc]
            rfl
          | add x y hx hy =>
            simp only [PullbackModule.tmul_add, map_add, Pi.add_apply, mul_add, hx, hy]
      dsimp only [s, k, p] at h ⊢
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        frobDivisionToPuncturedEquiv_symm_tmul, PullbackModule.map_tmul, h, e,
        trivialRankEdge, LinearEquiv.trans_apply]
      dsimp only [f, f', d, s]
      simp only [LinearEquiv.apply_symm_apply, PullbackModule.compEquiv_tmul,
        PullbackModule.piEquiv_tmul, RingHom.comp_apply, map_one, mul_one, one_mul]
      rw [PullbackModule.piEquiv_tmul]
      simp only [one_mul, RingHom.comp_apply]
      have hm := RingHom.congr_fun
        (frobDivisionToPunctured_ringHom_eq G (canonicalLocalGround g hw) (𝓞 F) j) (m i)
      simpa only [RingHom.comp_apply] using
        congrArg ((puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j q) * ·) hm
  rw [identifiesLattices_iff]
  exact ⟨e, hlift⟩

end TrivialSupportAux

/-- The trivial rank-`r` shtuka identifies the ambient lattices at every pair, so it has finite
support in the sense of Complete Definition IV.2.3.1.1, p. 416. -/
theorem trivialShtuka_hasFiniteSupport (G : IntegralModel c) (r : ℕ) :
    HasFiniteSupport (trivialShtuka G (𝓞 F) r) := by
  exact Set.finite_empty.subset fun p hp =>
    (hp (trivialShtuka_identifies_at G (liesOver_placeBelow F H p.1) r p.2)).elim

/-- Paper: Complete Definition IV.2.3.1.1, (IV.2.3.1.2) (`sht:globaldegree`), p. 416. The canonical
positive weight `log |B / w|` at a finite place `w` of `H`, used uniformly across all division
levels above `w`. -/
@[expose] def canonicalWeight (w : HeightOneSpectrum (𝓞 H)) : ℝ :=
  Real.log (w.asIdeal.absNorm : ℝ)

/-- Paper: Complete IV.2.3.1, p. 416. The canonical weight `log |B / w|` is strictly positive at
every finite place `w` of `H` (since `|B / w| ≥ 2`). -/
theorem canonicalWeight_pos (w : HeightOneSpectrum (𝓞 H)) :
    0 < canonicalWeight w := by
  have hne0 : w.asIdeal.absNorm ≠ 0 := fun h0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
  have hne1 : w.asIdeal.absNorm ≠ 1 := fun h1 => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hgt : 1 < w.asIdeal.absNorm := by omega
  exact Real.log_pos (by exact_mod_cast hgt)

/-- Paper: Complete Definition IV.2.3.1.1, (IV.2.3.1.2) (`sht:globaldegree`), p. 416. The numerical
finite-sum expression for the weighted degree. It computes the degree with finite support, or
with finitely many nonzero weights and finitely many modifications at each retained place. -/
@[expose] def rawGlobalDegreeWith {G : IntegralModel c} {r : ℕ}
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (X : Shtuka G (𝓞 F) r) : ℝ :=
  ∑ᶠ w : HeightOneSpectrum (𝓞 H),
    wt w * ((∑ᶠ j : ℕ, localDegreeAt X (liesOver_placeBelow F H w) j : ℤ) : ℝ)

/-- Paper: Complete Definition IV.2.3.1.1, (IV.2.3.1.2) (`sht:globaldegree`), p. 416. The weighted
global degree of a shtuka with finite support. The canonical weights give the printed degree. -/
@[expose] def globalDegreeWith {G : IntegralModel c} {r : ℕ}
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (X : Shtuka G (𝓞 F) r) (_hf : HasFiniteSupport X) : ℝ :=
  rawGlobalDegreeWith wt X

/-- Paper: Complete Definition IV.2.3.1.1, (IV.2.3.1.2) (`sht:globaldegree`), p. 416. The global
slope `μ(M) = deg(M) / rk(M)` of a shtuka with finite support and positive rank. -/
@[expose] def globalSlopeWith {G : IntegralModel c} {r : ℕ}
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (X : Shtuka G (𝓞 F) r)
    (hf : HasFiniteSupport X) (_hr : 0 < r) : ℝ :=
  globalDegreeWith wt X hf / (r : ℝ)

/-- Paper: Complete IV.2.3.1, p. 416 (remark after Definition IV.2.3.1.1). The rank-1 shtuka on
the trivial line `S` whose comparison is multiplication by `t_v = d_{v,1}` at every first division
divisor (`j = 0`) and the identity at every higher level (`j ≥ 1`). -/
@[expose] def allFirstFactorTwistLine (G : IntegralModel c) : Shtuka G (𝓞 F) 1 where
  carrier := GlobalDisc F H (𝓞 F)
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_self_rankAtStalk (𝓞 F)
  edge v w hw j :=
    let u : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
      if j = 0 then
        (IsLocalization.Away.algebraMap_isUnit
          (S := PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
          (divisionFactorDisc G v w (𝓞 F) (j + 1))).unit
      else 1
    trivialLineEdge G (𝓞 F) (canonicalLocalGround g hw) j u

section FirstTwistAux

private theorem firstTwist_isUnit_apply_one {A : Type*} [CommRing A] (e : A ≃ₗ[A] A) :
    IsUnit (e 1) := by
  apply IsUnit.of_mul_eq_one (e.symm 1)
  have h := e.map_smul (e.symm 1) (1 : A)
  simpa only [smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply, mul_comm, one_mul] using h.symm

private theorem firstTwist_divisionToPunctured_scalar {F H : Type*}
    [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    (z : PullbackModule (globalToDivisionDisc G v w (𝓞 F) j) (GlobalDisc F H (𝓞 F))) :
    let k := algebraMap (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j)
    PullbackModule.selfEquiv (globalToPuncturedDisc G v w (𝓞 F) j)
      (divisionToPuncturedEquiv G v w (𝓞 F) j (GlobalDisc F H (𝓞 F))
        (PullbackModule.tmul k 1 z)) =
      k (PullbackModule.selfEquiv (globalToDivisionDisc G v w (𝓞 F) j) z) := by
  dsimp only
  induction z using PullbackModule.inductionOn with
  | tmul a m =>
    have h : globalToPuncturedDisc G v w (𝓞 F) j m =
        algebraMap (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j)
          (globalToDivisionDisc G v w (𝓞 F) j m) := rfl
    simp only [divisionToPuncturedEquiv_tmul, PullbackModule.selfEquiv_tmul, map_mul, one_mul, h]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem trivialLineEdge_at_one (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (j : ℕ) (u : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ) :
    PullbackModule.selfEquiv (globalToPuncturedDisc G v w (𝓞 F) (j + 1))
      ((trivialLineEdge G (𝓞 F) s j u).toLinearMap
        (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) s j) 1
          (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 (1 : GlobalDisc F H (𝓞 F))))) =
      u.val := by
  simp only [LinearEquiv.coe_toLinearMap, trivialLineEdge, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, PullbackModule.compEquiv_tmul, PullbackModule.selfEquiv_tmul,
    LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def, smul_eq_mul,
    map_one, mul_one]

private theorem allFirstFactorTwistLine_lattice_failure {F H : Type*}
    [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) :
    ¬ IdentifiesLattices (allFirstFactorTwistLine G) v w hw 0 := by
  rw [identifiesLattices_iff]
  rintro ⟨e, he⟩
  let s := canonicalLocalGround g hw
  let f := globalToDivisionDisc G v w (𝓞 F) 0
  let f' := globalToDivisionDisc G v w (𝓞 F) 1
  let d := divisionDiscFrob G (𝓞 F) s 0
  let p := globalToPuncturedDisc G v w (𝓞 F) 0
  let p' := globalToPuncturedDisc G v w (𝓞 F) 1
  let k := algebraMap (DivisionDisc G v w (𝓞 F) 1) (PuncturedDivisionDisc G v w (𝓞 F) 1)
  let M := GlobalDisc F H (𝓞 F)
  let e' : PullbackModule d (PullbackModule f M) ≃ₗ[DivisionDisc G v w (𝓞 F) 1]
      PullbackModule f' M := e
  let x : PullbackModule d (PullbackModule f M) := PullbackModule.tmul d 1 (PullbackModule.tmul f 1 (1 : GlobalDisc F H (𝓞 F)))
  let y := PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) s 0) 1
    (PullbackModule.tmul p 1 (1 : GlobalDisc F H (𝓞 F)))
  let b := PullbackModule.selfEquiv f' (e' x)
  have hb : IsUnit b := by
    let η := (((PullbackModule.selfEquiv (d.comp f)).symm.trans
      (PullbackModule.compEquiv f d (GlobalDisc F H (𝓞 F))).symm).trans e').trans
      (PullbackModule.selfEquiv f')
    have hη : η 1 = b := by
      simp only [η, b, x, LinearEquiv.trans_apply, PullbackModule.selfEquiv_symm_apply,
        PullbackModule.compEquiv_symm_tmul]
    exact hη ▸ firstTwist_isUnit_apply_one η
  have h : (divisionToPuncturedEquiv G v w (𝓞 F) 1 M)
      (PullbackModule.map k e'.toLinearMap ((frobDivisionToPuncturedEquiv G s (𝓞 F) 0 M).symm y)) =
      (allFirstFactorTwistLine G).edge v w hw 0 y :=
    LinearMap.congr_fun he y
  have h' := congrArg (PullbackModule.selfEquiv p') h
  have hscalar : PullbackModule.selfEquiv p' ((allFirstFactorTwistLine G).edge v w hw 0 y) =
      k (divisionFactorDisc G v w (𝓞 F) 1) := by
    let u := (IsLocalization.Away.algebraMap_isUnit
      (S := PuncturedDivisionDisc G v w (𝓞 F) 1) (divisionFactorDisc G v w (𝓞 F) 1)).unit
    have h0 : (allFirstFactorTwistLine G).edge v w hw 0 = trivialLineEdge G (𝓞 F) s 0 u := rfl
    rw [h0]
    exact (trivialLineEdge_at_one G s 0 u).trans (IsUnit.unit_spec _)
  have hz : k b = k (divisionFactorDisc G v w (𝓞 F) 1) := by
    calc
      k b = PullbackModule.selfEquiv p'
          (divisionToPuncturedEquiv G v w (𝓞 F) 1 (GlobalDisc F H (𝓞 F))
            (PullbackModule.tmul k 1 (e' x))) :=
        (firstTwist_divisionToPunctured_scalar G v w 1 (e' x)).symm
      _ = k (divisionFactorDisc G v w (𝓞 F) 1) := by
        dsimp only [y, s, p, p', k, M] at h'
        simp only [frobDivisionToPuncturedEquiv_symm_tmul, map_one, mul_one,
          PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap] at h'
        exact h'.trans hscalar
  have := divisionDisc_isDomain G hw 1
  have := puncturedDivisionDisc_isFractionRing G hw 1
  exact (divisionFactorDisc_irreducible G hw 1).not_isUnit
    (IsFractionRing.injective _ _ hz ▸ hb)

end FirstTwistAux

/-- Paper: Complete IV.2.3.1, p. 416. The line with comparison `t_v` at every first division
divisor does not have finite support (illustrating why Definition IV.2.3.1.1 cannot assign a scalar
degree to all objects directly without choosing a reference line). -/
theorem allFirstFactorTwistLine_not_hasFiniteSupport (G : IntegralModel c) :
    ¬ HasFiniteSupport (allFirstFactorTwistLine G) := by
  have hsurj : Function.Surjective (placeBelow ℚ H) := by
    intro v
    obtain ⟨⟨I, hp, ho⟩⟩ :
        Nonempty (Ideal.primesOver v.asIdeal (𝓞 H)) := inferInstance
    have hI : I ≠ ⊥ := by
      intro h
      apply v.ne_bot
      rw [ho.over, h, Ideal.under, ← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective _ _)
    exact ⟨⟨I, hp, hI⟩, placeBelow_eq_of_liesOver ℚ H ho⟩
  have hinf := Infinite.of_surjective _ hsurj
  intro h
  have h₀ : Set.Infinite (Set.range fun w : HeightOneSpectrum (𝓞 H) => (w, (0 : ℕ))) :=
    Set.infinite_range_of_injective fun _ _ e => congrArg Prod.fst e
  apply h₀
  exact h.subset (by
    rintro _ ⟨w, rfl⟩
    exact allFirstFactorTwistLine_lattice_failure G (placeBelow F H w) w (liesOver_placeBelow F H w))

end GlobalDegree

end Masullo.PartIV.Shtukas
