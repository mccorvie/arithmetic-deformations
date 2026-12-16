module

public import Masullo.PartIV.Chapter2.Comparisons
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-! Complete, Part IV, Chapter 2, §§IV.2.1.1–IV.2.1.2 ("The two restrictions" and
"The image of a division divisor"), pp. 410–412.

This module and its public imports formalize shtukas associated to the global
relative formal `A`-module `G` of Theorem III.1.2.3.2 over a general `A = 𝓞 F`-algebra `R`:
* Equation (IV.2.1.1.2) (`sht:base`): the coefficient rings `S_R = (B ⊗_A R)⟦h⟧`,
  `V_{w,R} = lim_m ((V_w / ϖ^m) ⊗_A R)` (arithmetic completion after change of coefficients),
  and `D_{w,R} = V_{w,R}⟦h⟧` with the local Frobenius `φ_w` fixing `R` and the natural map
  `i_w : S_R → D_{w,R}`.
* Equation (IV.2.1.1.3) (`sht:legs`): the scalar extensions `M^{(a)}_{w,P} = P ⊗_{S_R, φ_w^a i_w} M`
  over any `D_{w,R}`-algebra `P`, preserving both legs `i_w` and `φ_w ∘ i_w`.
* Equations (IV.2.1.1.4)–(IV.2.1.1.5) (`sht:adic`, `sht:germ`): the two localizations/completions
  in the exact printed order: `U_{w,R} = D_{w,R}[1/t_v]`, `P^+_{w,j,R} = (D_{w,R}[1/ϖ])^∧_{(d_{v,j})}`
  (inverting `ϖ` before completing at `(d_{v,j})`, including `j = 0` with `d_{v,0} = h`), and
  `P_{w,j,R} = P^+_{w,j,R}[1/d_{v,j}]` (puncturing after completing).
* Equation (IV.2.1.2.1) (`sht:discs`): the transition maps `f_{j+1}^* : P^+_j → P^+_{j+1}` and
  `f_{j+1}^* : P_j → P_{j+1}` (`j : ℕ`, corresponding to paper index `j + 1 ≥ 1`, matching
  `DivisionSeries.lean`) induced by `φ_w`, handling both `j = 0` (paper level `1`: `h ↦ h t_v`
  with `h` a unit along `t_v = 0` after inverting `ϖ`) and `j ≥ 1` (paper level `j + 1 > 1`:
  `d_{v,j} ↦ d_{v,j+1}`).
* Definition IV.2.1.2.1 (`sht:definition`, `sht:edge`): shtukas of constant rank `r` for `G`
  over `R`, their morphisms and isomorphisms, iterated composites, and lattice identification.
* Definition IV.2.1.2.2 (`sht:adversion`, `sht:alpha`): adic extensions at `w` and `Sht^{ad}`.
* Proposition IV.2.1.2.3 (`sht:restriction`): separated into its three independent conclusions:
  (a) invertibility of `t_v` in `P_{j+1}` for all `j : ℕ` (and in `P^+_{j+2}` for all `j : ℕ`),
      yielding the restriction maps `U_{w,R} → P_{j+1}` and the functor `Sht^{ad} → Sht`;
  (b) lattice identification `f_{j+2}^* M^+_{j+1} ≃ M^+_{j+2}` for all `j : ℕ` (paper `j > 1`);
  (c) non-essential-surjectivity even for `R = A`, rank `r = 1`, and zero orders along every
      division divisor (explicit uniformizer-twist witness at a level-1 puncture).

Standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `G : IntegralModel c`,
`hw : w.asIdeal.LiesOver v.asIdeal`, `s : LocalGround g v w`, `hϖ : Irreducible ϖ`) are passed
explicitly rather than via proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

/-! ### Adic extensions (`sht:adversion`) and Proposition IV.2.1.2.3 (`sht:restriction`) -/

section AdicExtensions

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

section RestrictionMaps
variable (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

section DivisionFactorHelpers

private theorem localUniformizer_eq (s : LocalGround g v w) :
    s.intMap (canonicalLocalUniformizer v) = algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v)) := by
  rw [canonicalLocalUniformizer_eq, s.intMap_extends]

private theorem canonicalUniformizer_irreducible (v : HeightOneSpectrum (𝓞 F)) :
    Irreducible (canonicalLocalUniformizer v) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  apply Valuation.IsUniformizer.is_generator
    (v := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))))
  apply TauCeti.isUniformizer_adicCompletion_iff.mpr
  rw [canonicalLocalUniformizer_eq, HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
    v.valuedAdicCompletion_eq_valuation', v.valuation_of_algebraMap]
  exact canonicalGlobalUniformizer_intValuation v

private theorem localDivisionFactor_succ_eq (s : LocalGround g v w) (j : ℕ) :
    ∃ b : PowerSeries (w.adicCompletionIntegers H),
      G.localDivisionFactor v w (j + 2) =
        PowerSeries.C (s.tauInt (G.localDivisionFactor v w (j + 1)).constantCoeff) +
          PowerSeries.X * G.localDivisionFactor v w 1 * b := by
  let d := G.localDivisionFactor v w (j + 1)
  obtain ⟨a, ha⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hX : G.localFrobenius s PowerSeries.X =
      PowerSeries.X * G.localDivisionFactor v w 1 := by
    rw [← G.localFrobenius_divisionFactor_zero s]
    exact congrArg (G.localFrobenius s) (PowerSeries.map_X _).symm
  refine ⟨G.localFrobenius s a, ?_⟩
  rw [← G.localFrobenius_divisionFactor_succ s, ← hX, ← G.localFrobenius_C s,
    ← map_mul, ← map_add]
  congr 1
  rw [← ha, add_sub_cancel]

private theorem localDivisionFactor_constantCoeff_irreducible
    (s : LocalGround g v w) (j : ℕ) :
    Irreducible (G.localDivisionFactor v w (j + 1)).constantCoeff := by
  induction j with
  | zero =>
    have hϖ := canonicalUniformizer_irreducible v
    exact (Ideal.span_singleton_eq_span_singleton.mp
      (G.localDivisionFactor_one_constantCoeff_span s _ hϖ)).irreducible_iff.mpr
        (localUniformizer_irreducible s _ hϖ)
  | succ j ih =>
    obtain ⟨b, hb⟩ := localDivisionFactor_succ_eq G s j
    rw [hb, map_add, map_mul, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_mul, zero_mul, add_zero]
    exact (MulEquiv.irreducible_iff s.tauInt.toMulEquiv).mpr ih

private theorem isUnit_in_principal_completion {A : Type*} [CommRing A]
    {x t : A} (h : IsCoprime x t) :
    IsUnit (algebraMap A (AdicCompletion (Ideal.span {t}) A) x) := by
  let I : Ideal A := Ideal.span {t}
  let C := AdicCompletion I A
  let f : A →+* C := algebraMap A C
  let : IsAdicComplete (I.map f) C :=
    (IsAdicComplete.map_algebraMap_iff I C).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton t))
  have ht : f t ∈ Ring.jacobson C :=
    IsAdicComplete.le_jacobson (I.map f) (Ideal.mem_map_of_mem f (Ideal.mem_span_singleton_self t))
  obtain ⟨a, b, hab⟩ := h
  apply isUnit_of_mul_isUnit_left (y := f a)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  have heq : f x * f a - 1 = -(f b * f t) := by
    have heq := congrArg f hab
    simp only [map_add, map_mul, map_one] at heq
    rw [mul_comm (f x), ← heq]
    abel
  rw [heq]
  exact (Ring.jacobson C).neg_mem ((Ring.jacobson C).mul_mem_left _ ht)

end DivisionFactorHelpers

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (a), p. 412.
For `j + 2 > 1`, the Eisenstein polynomials associated to `t_v = d_{v,1}` and `d_{v, j+2}` have
different degrees and are relatively prime over `H_w`, so `t_v` is already a unit in `P^+_{j+2}`. -/
theorem firstDivisionFactor_isUnit_divisionDisc (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IsUnit (toDivisionDisc G v w R (j + 2) (familyDivisionFactor G v w R 1)) := by
  let s := canonicalLocalGround g hw
  let f := (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)).comp
    (LocalDisc.fromBase F H w R)
  let π := s.intMap (canonicalLocalUniformizer v)
  let a := s.tauInt (G.localDivisionFactor v w (j + 1)).constantCoeff
  have hπ := localUniformizer_irreducible s _ (canonicalUniformizer_irreducible v)
  have ha : Irreducible a :=
    (MulEquiv.irreducible_iff s.tauInt.toMulEquiv).mpr
      (localDivisionFactor_constantCoeff_irreducible G s j)
  have hadvd : a ∣ π := (IsDiscreteValuationRing.associated_of_irreducible _ ha hπ).dvd
  have hπunit : IsUnit (f (PowerSeries.C π)) := by
    rw [show π = _ from localUniformizer_eq s]
    exact IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w R)
  have haunit : IsUnit (f (PowerSeries.C a)) := by
    obtain ⟨b, hb⟩ := hadvd
    rw [hb, map_mul, map_mul] at hπunit
    exact isUnit_of_mul_isUnit_left hπunit
  obtain ⟨b, hb⟩ := localDivisionFactor_succ_eq G s j
  apply isUnit_in_principal_completion
  have heq := congrArg f hb
  simp only [map_add, map_mul] at heq
  obtain ⟨u, hu⟩ := haunit
  refine ⟨-(↑u⁻¹ * f (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) * f b),
    ↑u⁻¹, ?_⟩
  change _ * f (G.localDivisionFactor v w 1) + _ * f (G.localDivisionFactor v w (j + 2)) = 1
  rw [heq, ← hu, mul_add, Units.inv_mul]
  ring

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (a), p. 412.
For every `j + 1 ≥ 1`, `t_v` is invertible in `P_{j+1}` (already a unit in `P^+_{j+1}` for
`j ≥ 1`, and inverted directly in `P_1 = P^+_1[1/t_v]` for `j = 0`), so the restriction
`U_{w,R} → P_{j+1}` is defined for all `j : ℕ`. -/
theorem firstDivisionFactor_isUnit_puncturedDivisionDisc (hw : w.asIdeal.LiesOver v.asIdeal)
    (j : ℕ) :
    IsUnit (toPuncturedDisc G v w R (j + 1) (familyDivisionFactor G v w R 1)) := by
  cases j with
  | zero => exact IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w R 1)
  | succ j =>
    exact (firstDivisionFactor_isUnit_divisionDisc G R hw j).map
      (algebraMap (DivisionDisc G v w R (j + 2)) (PuncturedDivisionDisc G v w R (j + 2)))

/-- Paper: Complete Proposition IV.2.1.2.3, p. 412. For `j + 2 > 1`, the ordinary restriction map
`U_{w,R} = D_{w,R}[1 / t_v] →+* P^+_{w, j+2, R}` factoring `U_{w,R} → P_{w, j+2, R}` through the
unpunctured neighbourhood `P^+_{w, j+2, R}`. -/
def adicToDivisionDisc (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    AdicLocalRing G v w R →+* DivisionDisc G v w R (j + 2) :=
  IsLocalization.Away.lift (familyDivisionFactor G v w R 1)
    (g := toDivisionDisc G v w R (j + 2))
    (firstDivisionFactor_isUnit_divisionDisc G R hw j)

/-- Characterizing equation for `adicToDivisionDisc` on the image of `D_{w,R}`. -/
@[simp] theorem adicToDivisionDisc_comp_algebraMap (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (adicToDivisionDisc G R hw j).comp (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) =
      toDivisionDisc G v w R (j + 2) := by
  exact IsLocalization.Away.lift_comp (familyDivisionFactor G v w R 1) _

/-- Paper: Complete Definition IV.2.1.2.2 (`sht:adversion`) and Proposition IV.2.1.2.3
(`sht:restriction`), part (a), p. 412. For every `j + 1 ≥ 1`, the ordinary restriction map
`U_{w,R} = D_{w,R}[1 / t_v] →+* P_{w, j+1, R}`. -/
def adicToPuncturedDisc (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    AdicLocalRing G v w R →+* PuncturedDivisionDisc G v w R (j + 1) :=
  IsLocalization.Away.lift (familyDivisionFactor G v w R 1)
    (g := toPuncturedDisc G v w R (j + 1))
    (firstDivisionFactor_isUnit_puncturedDivisionDisc G R hw j)

/-- Characterizing equation for `adicToPuncturedDisc` on the image of `D_{w,R}`. -/
@[simp] theorem adicToPuncturedDisc_comp_algebraMap (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (adicToPuncturedDisc G R hw j).comp (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) =
      toPuncturedDisc G v w R (j + 1) := by
  exact IsLocalization.Away.lift_comp (familyDivisionFactor G v w R 1) _

/-- Paper: Complete Proposition IV.2.1.2.3, p. 412. For `j + 2 > 1`, the restriction
`U_{w,R} → P_{j+2}` factors through `adicToDivisionDisc : U_{w,R} → P^+_{j+2}`. -/
theorem adicToPuncturedDisc_eq_comp_adicToDivisionDisc (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    adicToPuncturedDisc G R hw (j + 1) =
      (algebraMap (DivisionDisc G v w R (j + 2)) (PuncturedDivisionDisc G v w R (j + 2))).comp
        (adicToDivisionDisc G R hw j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (familyDivisionFactor G v w R 1))
  rw [adicToPuncturedDisc_comp_algebraMap, RingHom.comp_assoc,
    adicToDivisionDisc_comp_algebraMap]
  rfl

theorem adicToPuncturedDisc_comp_legMap_zero (s : LocalGround g v w) (j : ℕ) :
    (adicToPuncturedDisc G R s.liesOver j).comp
        (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) =
      globalToPuncturedDisc G v w R (j + 1) := by
  rw [legMap, pow_zero, RingHom.one_def, RingHom.id_comp, ← RingHom.comp_assoc,
    adicToPuncturedDisc_comp_algebraMap]
  rfl

theorem adicToPuncturedDisc_comp_legMap_one (s : LocalGround g v w) (j : ℕ) :
    (puncturedDiscFrob G R s j).comp (globalToPuncturedDisc G v w R j) =
      (adicToPuncturedDisc G R s.liesOver j).comp
        (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) := by
  rw [legMap, pow_one, ← RingHom.comp_assoc, adicToPuncturedDisc_comp_algebraMap]
  have h : globalToPuncturedDisc G v w R j =
      (toPuncturedDisc G v w R j).comp (localFamilyDiscMap F H w R) := rfl
  rw [h, ← RingHom.comp_assoc, puncturedDiscFrob_comp_toPuncturedDisc, RingHom.comp_assoc]

/-- Paper: Complete Definition IV.2.1.2.2 (`sht:adversion`), p. 412. Restriction of an adic
comparison `α_w : M^{(1)}_{w, U_{w,R}} ≃ M^{(0)}_{w, U_{w,R}}` along `U_{w,R} → P_{j+1}` to a
local edge comparison `f_{j+1}^* M_j ≃ₗ[P_{j+1}] M_{j+1}` at level `j + 1 ≥ 1`. -/
@[expose] def restrictAdicComparison (s : LocalGround g v w) (M : Type*) [AddCommGroup M]
    [Module (GlobalDisc F H R) M]
    (α : PullbackModule (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) M
        ≃ₗ[AdicLocalRing G v w R]
        PullbackModule (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) M)
    (j : ℕ) :
    PullbackModule (puncturedDiscFrob G R s j)
      (PullbackModule (globalToPuncturedDisc G v w R j) M)
      ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
      PullbackModule (globalToPuncturedDisc G v w R (j + 1)) M :=
  let rj := adicToPuncturedDisc G R s.liesOver j
  let eSrc :=
    (PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
      (puncturedDiscFrob G R s j) M).trans
    ((PullbackModule.congr (adicToPuncturedDisc_comp_legMap_one G R s j) M).trans
      (PullbackModule.compEquiv
        (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) rj M).symm)
  let eMid := PullbackModule.mapEquiv rj α
  let eTgt :=
    (PullbackModule.compEquiv
      (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) rj M).trans
    (PullbackModule.congr (adicToPuncturedDisc_comp_legMap_zero G R s j) M)
  (eSrc.trans eMid).trans eTgt

/-- Evaluation of `restrictAdicComparison` on a pure tensor. -/
@[simp]
theorem restrictAdicComparison_tmul (s : LocalGround g v w) {M : Type*} [AddCommGroup M]
    [Module (GlobalDisc F H R) M]
    (α : PullbackModule (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) M
        ≃ₗ[AdicLocalRing G v w R]
        PullbackModule (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) M)
    (j : ℕ) (p : PuncturedDivisionDisc G v w R (j + 1)) (q : PuncturedDivisionDisc G v w R j)
    (m : M) :
    restrictAdicComparison G R s M α j
        (PullbackModule.tmul (puncturedDiscFrob G R s j) p
          (PullbackModule.tmul (globalToPuncturedDisc G v w R j) q m)) =
      PullbackModule.congr (adicToPuncturedDisc_comp_legMap_zero G R s j) M
        (PullbackModule.compEquiv
          (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0)
          (adicToPuncturedDisc G R s.liesOver j) M
          (PullbackModule.tmul (adicToPuncturedDisc G R s.liesOver j)
            (p * puncturedDiscFrob G R s j q)
            (α (PullbackModule.tmul
              (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) 1 m)))) := by
  simp only [restrictAdicComparison, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul]
end RestrictionMaps

section BaseRestrictionHelpers

private def localDiscBaseEquiv (w : HeightOneSpectrum (𝓞 H)) :
    PowerSeries (w.adicCompletionIntegers H) ≃+* LocalDisc F H w (𝓞 F) :=
  RingEquiv.ofBijective (LocalDisc.fromBase F H w (𝓞 F))
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H w).injective,
     PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective⟩

private theorem firstDivisionFactor_does_not_dvd_constant (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) {a : w.adicCompletionIntegers H} (ha : a ≠ 0) :
    ¬ G.localDivisionFactor v w 1 ∣ PowerSeries.C a := by
  obtain ⟨P, u, hP, hE, hdeg, hfactor⟩ := G.localDivisionFactor_exists_eisenstein hw 0
  have hPpos : 0 < P.natDegree := by
    have hnorm : 0 < v.asIdeal.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    have hne : v.asIdeal.absNorm ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    simp only [hdeg, pow_zero, one_mul]
    omega
  let hW : (G.localDivisionFactor v w 1).IsWeierstrassFactorization P (u : PowerSeries _) :=
    ⟨⟨hE.isWeaklyEisensteinAt, hP⟩, u.isUnit, hfactor.trans (mul_comm _ _)⟩
  let e : AdjoinRoot P ≃ₐ[w.adicCompletionIntegers H]
      (PowerSeries (w.adicCompletionIntegers H) ⧸ Ideal.span {G.localDivisionFactor v w 1}) :=
    hW.algEquivQuotient
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos hP
    (Polynomial.natDegree_pos_iff_degree_pos.mp hPpos)
  intro h
  have hz : algebraMap (w.adicCompletionIntegers H)
      (PowerSeries (w.adicCompletionIntegers H) ⧸ Ideal.span {G.localDivisionFactor v w 1}) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  apply ha
  apply hinj
  apply e.injective
  exact (e.commutes a).trans (hz.trans ((e.commutes 0).trans (map_zero _)).symm)

private theorem firstDivisionDisc_restriction_properties (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    Function.Injective (toDivisionDisc G v w (𝓞 F) 1) ∧
      Function.Injective (algebraMap (DivisionDisc G v w (𝓞 F) 1)
        (PuncturedDivisionDisc G v w (𝓞 F) 1)) ∧
      ¬ IsUnit (divisionFactorDisc G v w (𝓞 F) 1) := by
  let e := localDiscBaseEquiv (F := F) w
  let D := LocalDisc F H w (𝓞 F)
  let B := LocalDiscInv F H v w (𝓞 F)
  let t := familyDivisionFactor G v w (𝓞 F) 1
  let π := localDiscUniformizer F H v w (𝓞 F)
  let f : D →+* B := algebraMap D B
  let I := Ideal.span {f t}
  let : IsDomain D := e.symm.injective.isDomain e.symm
  let : IsNoetherianRing D := isNoetherianRing_of_ringEquiv _ e
  let a := (canonicalLocalGround g hw).intMap (canonicalLocalUniformizer v)
  have ha := (localUniformizer_irreducible (canonicalLocalGround g hw) _
    (canonicalUniformizer_irreducible v)).ne_zero
  have hπ : π = e (PowerSeries.C a) := by
    rw [show a = _ from localUniformizer_eq (canonicalLocalGround g hw)]
    rfl
  have hπne : π ≠ 0 := by
    rw [hπ, ne_eq, ← e.map_zero, e.injective.eq_iff]
    exact fun h => ha (PowerSeries.C_injective (h.trans PowerSeries.C.map_zero.symm))
  have ht : t ≠ 0 := by
    intro h
    have hz : G.localDivisionFactor v w 1 = 0 := e.injective (h.trans e.map_zero.symm)
    exact (localDivisionFactor_constantCoeff_irreducible G
      (canonicalLocalGround g hw) 0).ne_zero (by simp only [hz, map_zero])
  have hf : Function.Injective f := IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hπne)
  let : IsDomain B := IsLocalization.Away.isDomain B hπne
  let : IsNoetherianRing B :=
    IsLocalization.isNoetherianRing (Submonoid.powers π) B inferInstance
  have hI : I ≠ ⊤ := by
    intro h
    have hu : IsUnit (f t) := Ideal.span_singleton_eq_top.mp h
    obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := B) π).mp hu
    have hd : G.localDivisionFactor v w 1 ∣ PowerSeries.C (a ^ n) := by
      apply (map_dvd_iff e).mp
      have he : e (G.localDivisionFactor v w 1) = t := rfl
      simpa only [he, map_pow, ← hπ] using hn
    exact firstDivisionFactor_does_not_dvd_constant G hw (pow_ne_zero n ha) hd
  have hinj : Function.Injective (algebraMap B (DivisionDisc G v w (𝓞 F) 1)) :=
    AdicCompletion.of_injective_iff.mpr (IsHausdorff.of_isDomain I hI)
  have hft : f t ≠ 0 := fun h => ht (hf (h.trans f.map_zero.symm))
  let C := DivisionDisc G v w (𝓞 F) 1
  let x := divisionFactorDisc G v w (𝓞 F) 1
  let : Module.Flat B C := AdicCompletion.flat_of_isNoetherian I
  have hreg : IsSMulRegular C (f t) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hft)
  have hx : x ∈ nonZeroDivisors C := by
    rw [mem_nonZeroDivisors_iff_left]
    intro y hy
    apply hreg
    have hm : f t • y = x * y := Algebra.smul_def (f t) y
    exact hm.trans (hy.trans (smul_zero _).symm)
  refine ⟨hinj.comp hf, IsLocalization.injective _
    (Submonoid.powers_le.mpr hx), ?_⟩
  let : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let ev := AdicCompletion.evalOneₐ I
  have he : ev x = 0 := (AdicCompletion.evalOneₐ_of I (f t)).trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  intro hu
  exact not_isUnit_zero (he ▸ hu.map ev)

private theorem toPuncturedDisc_injective_base (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    Function.Injective (toPuncturedDisc G v w (𝓞 F) 1) :=
  (firstDivisionDisc_restriction_properties G hw).2.1.comp
    (firstDivisionDisc_restriction_properties G hw).1

end BaseRestrictionHelpers

/-- Paper: Complete Proposition IV.2.1.2.3, proof, p. 412. Over `R = A = 𝓞 F`, the restriction
map `U_{w,A} → P_{w,1,A}` is injective (because `D_w[1/ϖ]` is separated at the prime `(t_v)`). -/
theorem adicToPuncturedDisc_injective_base (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    Function.Injective (adicToPuncturedDisc G (𝓞 F) hw 0) := by
  apply IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers (familyDivisionFactor G v w (𝓞 F) 1))
  intro x hx
  have hzero : toPuncturedDisc G v w (𝓞 F) 1 x = 0 := by
    simpa only [← RingHom.comp_apply, adicToPuncturedDisc_comp_algebraMap] using hx
  rw [(injective_iff_map_eq_zero _).mp (toPuncturedDisc_injective_base G hw) x hzero, map_zero]

/-- Paper: Complete Definition IV.2.1.2.2 (`sht:adversion`, `sht:alpha`), p. 412. An adic
extension at a single place `w ∣ v` of a shtuka `X`: a single `U_{w,R}`-linear isomorphism
`α_w : M^{(1)}_{w, U_{w,R}} ≃ M^{(0)}_{w, U_{w,R}}` restricting to `X.edge v w hw j` for every
`j : ℕ` (every level `j + 1 ≥ 1`). -/
structure AdicExtensionAt {G : IntegralModel c} {R : Type*} [CommRing R] [Algebra (𝓞 F) R]
    {r : ℕ} (X : Shtuka G R r) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) where
  adicComp :
    PullbackModule
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) X.carrier
      ≃ₗ[AdicLocalRing G v w R]
      PullbackModule
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) X.carrier
  restrict_eq (j : ℕ) :
    restrictAdicComparison G R (canonicalLocalGround g hw) X.carrier adicComp j = X.edge v w hw j

/-- Paper: Complete Definition IV.2.1.2.2 (`sht:adversion`, `sht:alpha`), p. 412. An object of
`Sht^{ad}` of constant rank `r` for `G` over `R`: a finite projective `S_R`-module `M` of
constant rank `r` together with an adic comparison
`α_w : M^{(1)}_{w, U_{w,R}} ≃ M^{(0)}_{w, U_{w,R}}` at every finite place `w ∣ v`. -/
structure AdicShtuka (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module (GlobalDisc F H R) carrier]
  [finite : Module.Finite (GlobalDisc F H R) carrier]
  [projective : Module.Projective (GlobalDisc F H R) carrier]
  rank_eq (p : PrimeSpectrum (GlobalDisc F H R)) :
    Module.rankAtStalk (R := GlobalDisc F H R) carrier p = r
  adicComp (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    PullbackModule
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) carrier
      ≃ₗ[AdicLocalRing G v w R]
      PullbackModule
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) carrier

attribute [instance] AdicShtuka.addCommGroup AdicShtuka.module AdicShtuka.finite
  AdicShtuka.projective

section AdicMorphisms
variable {G : IntegralModel c} {R : Type*} [CommRing R] [Algebra (𝓞 F) R] {r₁ r₂ : ℕ}

/-- Auxiliary to Complete Definition IV.2.1.2.2, p. 412. A general linear morphism in `Sht^{ad}`
intertwines the adic comparisons at every place. -/
structure AdicShtukaHom (X : AdicShtuka G R r₁) (Y : AdicShtuka G R r₂) where
  toLinearMap : X.carrier →ₗ[GlobalDisc F H R] Y.carrier
  comm (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (Y.adicComp v w hw).toLinearMap.comp
        (PullbackModule.map
          (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) toLinearMap) =
      (PullbackModule.map
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) toLinearMap).comp
        (X.adicComp v w hw).toLinearMap

/-- Paper: Complete Definition IV.2.1.2.2, p. 412. Isomorphism in `Sht^{ad}`. -/
structure AdicShtukaEquiv (X : AdicShtuka G R r₁) (Y : AdicShtuka G R r₂) where
  toLinearEquiv : X.carrier ≃ₗ[GlobalDisc F H R] Y.carrier
  comm (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (Y.adicComp v w hw).toLinearMap.comp
        (PullbackModule.map
          (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1)
          toLinearEquiv.toLinearMap) =
      (PullbackModule.map
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0)
        toLinearEquiv.toLinearMap).comp
        (X.adicComp v w hw).toLinearMap

/-- Paper: Complete Definition IV.2.1.2.2 and Proposition IV.2.1.2.3 (`sht:restriction`),
part (a), p. 412. The restriction functor `Sht^{ad} → Sht` on objects, sending `(M, (α_w))` to
`(M, (α_w|_{P_{j+1}}))`. -/
@[expose] def AdicShtuka.toShtuka (Y : AdicShtuka G R r₁) : Shtuka G R r₁ where
  carrier := Y.carrier
  addCommGroup := Y.addCommGroup
  module := Y.module
  finite := Y.finite
  projective := Y.projective
  rank_eq := Y.rank_eq
  edge v w hw j :=
    restrictAdicComparison G R (canonicalLocalGround g hw) Y.carrier (Y.adicComp v w hw) j

section RestrictionNaturality

private theorem restrictAdicComparison_natural {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    {M N : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    [AddCommGroup N] [Module (GlobalDisc F H R) N]
    (φ : M →ₗ[GlobalDisc F H R] N)
    (α : PullbackModule
      (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) M
        ≃ₗ[AdicLocalRing G v w R]
      PullbackModule (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) M)
    (β : PullbackModule
      (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) N
        ≃ₗ[AdicLocalRing G v w R]
      PullbackModule (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) N)
    (hcomm : β.toLinearMap.comp
        (PullbackModule.map
          (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) φ) =
      (PullbackModule.map
        (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) φ).comp
        α.toLinearMap) :
    (restrictAdicComparison G R s N β j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R s j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j) φ)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1)) φ).comp
        (restrictAdicComparison G R s M α j).toLinearMap := by
  apply PullbackModule.semilinear_ext (g := RingHom.id (PuncturedDivisionDisc G v w R (j + 1)))
  intro z
  induction z using PullbackModule.inductionOn with
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul q m =>
    simp only [LinearMap.comp_apply, PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap,
      restrictAdicComparison_tmul]
    have h := LinearMap.congr_fun hcomm (PullbackModule.tmul
      (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) 1 m)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul] at h
    rw [h]
    generalize α (PullbackModule.tmul
      (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) 1 m) = x
    induction x using PullbackModule.inductionOn with
    | tmul a n =>
      simp only [PullbackModule.map_tmul, PullbackModule.compEquiv_tmul,
        PullbackModule.congr_tmul]
    | add x y hx hy =>
      simp only [map_add, PullbackModule.tmul_add, hx, hy]

end RestrictionNaturality

theorem restrictAdicComparison_comm {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    (φ : X.carrier →ₗ[GlobalDisc F H R] Y.carrier) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hcomm : (Y.adicComp v w hw).toLinearMap.comp
        (PullbackModule.map
          (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) φ) =
      (PullbackModule.map
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) φ).comp
        (X.adicComp v w hw).toLinearMap)
    (j : ℕ) :
    (Y.toShtuka.edge v w hw j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j) φ)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1)) φ).comp
        (X.toShtuka.edge v w hw j).toLinearMap :=
  restrictAdicComparison_natural (canonicalLocalGround g hw) j φ
    (X.adicComp v w hw) (Y.adicComp v w hw) hcomm

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (a), p. 412. Action of the
restriction functor `Sht^{ad} → Sht` on morphisms. -/
@[expose] def AdicShtukaHom.toShtukaHom {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    (f : AdicShtukaHom X Y) : ShtukaHom X.toShtuka Y.toShtuka where
  toLinearMap := f.toLinearMap
  comm v w hw j := restrictAdicComparison_comm f.toLinearMap v w hw (f.comm v w hw) j

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (a), p. 412. Action of the
restriction functor `Sht^{ad} → Sht` on isomorphisms. -/
@[expose] def AdicShtukaEquiv.toShtukaEquiv {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    (e : AdicShtukaEquiv X Y) : ShtukaEquiv X.toShtuka Y.toShtuka where
  toLinearEquiv := e.toLinearEquiv
  comm v w hw j :=
    restrictAdicComparison_comm e.toLinearEquiv.toLinearMap v w hw (e.comm v w hw) j
end AdicMorphisms

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (b), p. 412.
If a shtuka `X` admits an adic extension at `w ∣ v`, then for every level `j + 2 > 1` (Lean index
`j + 1`), the edge isomorphism `α_{w, j+2}` identifies the lattices `f_{j+2}^* M^+_{j+1}` and
`M^+_{j+2}`. -/
theorem adicExtensionAt_identifiesLattices {G : IntegralModel c} {R : Type*} [CommRing R]
    [Algebra (𝓞 F) R] {r : ℕ} {X : Shtuka G R r} {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} {hw : w.asIdeal.LiesOver v.asIdeal}
    (_ext : AdicExtensionAt X v w hw) (j : ℕ) :
    IdentifiesLattices X v w hw (j + 1) := by
  let s := canonicalLocalGround g hw
  let rD := adicToDivisionDisc G R hw j
  let d := divisionDiscFrob G R s (j + 1)
  let i := localFamilyDiscMap F H w R
  let f := globalToDivisionDisc G v w R (j + 1)
  let f' := globalToDivisionDisc G v w R (j + 2)
  let ρ := algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)
  let a₀ := legMap G s R ρ 0
  let a₁ := legMap G s R ρ 1
  have hρ : rD.comp ρ = toDivisionDisc G v w R (j + 2) :=
    adicToDivisionDisc_comp_algebraMap G R hw j
  have h₀ : rD.comp a₀ = f' := by
    dsimp only [a₀, f']
    rw [legMap, pow_zero, RingHom.one_def, RingHom.id_comp, ← RingHom.comp_assoc, hρ]
    rfl
  have h₁ : d.comp f = rD.comp a₁ := by
    dsimp only [d, f, a₁]
    rw [legMap, pow_one, ← RingHom.comp_assoc, hρ]
    have hf : globalToDivisionDisc G v w R (j + 1) = (toDivisionDisc G v w R (j + 1)).comp i := rfl
    rw [hf, ← RingHom.comp_assoc, divisionDiscFrob_comp_toDivisionDisc, RingHom.comp_assoc]
  let e :=
    ((PullbackModule.compEquiv f d X.carrier).trans
      ((PullbackModule.congr h₁ X.carrier).trans
        (PullbackModule.compEquiv a₁ rD X.carrier).symm)).trans
      ((PullbackModule.mapEquiv rD _ext.adicComp).trans
        ((PullbackModule.compEquiv a₀ rD X.carrier).trans
          (PullbackModule.congr h₀ X.carrier)))
  refine ⟨e, ?_⟩
  rw [← _ext.restrict_eq]
  apply PullbackModule.semilinear_ext (g := RingHom.id (PuncturedDivisionDisc G v w R (j + 2)))
  intro z
  induction z using PullbackModule.inductionOn with
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul q m =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      frobDivisionToPuncturedEquiv_symm_tmul, PullbackModule.map_tmul, e,
      LinearEquiv.trans_apply, restrictAdicComparison_tmul]
    dsimp only [d, f, f', s, a₁, a₀, ρ]
    simp only [PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul, map_one, mul_one, one_mul]
    generalize _ext.adicComp (PullbackModule.tmul
      (legMap G (canonicalLocalGround g hw) R
        (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) 1 m) = x
    induction x using PullbackModule.inductionOn with
    | tmul a n =>
      have ha := RingHom.congr_fun (adicToPuncturedDisc_eq_comp_adicToDivisionDisc G R hw j) a
      simp only [RingHom.comp_apply] at ha
      simp only [PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
        divisionToPuncturedEquiv_tmul, one_mul, rD, ← ha]
    | add x y hx hy =>
      simp only [map_add, PullbackModule.tmul_add, hx, hy]

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (b), p. 412.
For every adic shtuka `Y`, every `v`, `w ∣ v`, and every level `j + 2 > 1` (Lean index `j + 1`),
the restricted edge comparison of `Y.toShtuka` identifies the lattices `f_{j+2}^* M^+_{j+1}` and
`M^+_{j+2}`. -/
theorem adicShtuka_toShtuka_identifiesLattices {G : IntegralModel c} {R : Type*} [CommRing R]
    [Algebra (𝓞 F) R] {r : ℕ} (Y : AdicShtuka G R r) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IdentifiesLattices Y.toShtuka v w hw (j + 1) := by
  let ext : AdicExtensionAt Y.toShtuka v w hw :=
    { adicComp := Y.adicComp v w hw
      restrict_eq := fun _ => rfl }
  exact adicExtensionAt_identifiesLattices ext j

end AdicExtensions

/-! ### Trivial shtukas, uniformizer-twist counterexample, and non-essential-surjectivity -/

section CounterexampleAndWitness

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

theorem globalDisc_pi_rankAtStalk (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)
    (p : PrimeSpectrum (GlobalDisc F H R)) :
    Module.rankAtStalk (R := GlobalDisc F H R) (Fin r → GlobalDisc F H R) p = r := by
  let : Nontrivial (GlobalDisc F H R) := p.nontrivial
  exact (congrFun (Module.rankAtStalk_eq_finrank_of_free
    (R := GlobalDisc F H R) (M := Fin r → GlobalDisc F H R)) p).trans
    (Module.finrank_fin_fun (GlobalDisc F H R))

theorem globalDisc_self_rankAtStalk (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (p : PrimeSpectrum (GlobalDisc F H R)) :
    Module.rankAtStalk (R := GlobalDisc F H R) (GlobalDisc F H R) p = 1 := by
  let : Nontrivial (GlobalDisc F H R) := p.nontrivial
  exact congrFun (Module.rankAtStalk_self (R := GlobalDisc F H R)) p

variable {g : Ground F H} {c : CoherentGenerators g}

section TrivialModels
variable (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Edge isomorphism on the trivial rank-`r` free module `Fin r → S_R` given by the identity in
the standard basis. -/
@[expose] def trivialRankEdge {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (r : ℕ) (j : ℕ) :
    PullbackModule (puncturedDiscFrob G R s j)
      (PullbackModule (globalToPuncturedDisc G v w R j) (Fin r → GlobalDisc F H R))
      ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
      PullbackModule (globalToPuncturedDisc G v w R (j + 1)) (Fin r → GlobalDisc F H R) :=
  ((PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
      (puncturedDiscFrob G R s j) (Fin r → GlobalDisc F H R)).trans
    (PullbackModule.piEquiv
      ((puncturedDiscFrob G R s j).comp (globalToPuncturedDisc G v w R j)) r)).trans
    (PullbackModule.piEquiv (globalToPuncturedDisc G v w R (j + 1)) r).symm

/-- Paper: Complete Definition IV.2.1.2.1, p. 411. The trivial shtuka of rank `r` over `R`:
free module `S_R^r` with identity comparison at every place and level. -/
@[expose] def trivialShtuka (r : ℕ) : Shtuka G R r where
  carrier := Fin r → GlobalDisc F H R
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_pi_rankAtStalk R r
  edge _ _ hw j := trivialRankEdge G R (canonicalLocalGround g hw) r j

/-- Paper: Complete Definition IV.2.1.2.2, p. 412. The trivial adic shtuka of rank `r` over `R`:
free module `S_R^r` with identity adic comparison at every place `w ∣ v`. -/
@[expose] def trivialAdicShtuka (r : ℕ) : AdicShtuka G R r where
  carrier := Fin r → GlobalDisc F H R
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_pi_rankAtStalk R r
  adicComp v w hw :=
    (PullbackModule.piEquiv
      (legMap G (canonicalLocalGround g hw) R
        (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) r).trans
    (PullbackModule.piEquiv
      (legMap G (canonicalLocalGround g hw) R
        (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) r).symm

section FreeComparisonHelpers

private theorem piEquiv_congr_compEquiv_tmul {A B C : Type*}
    [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {k : B →+* C} {l : A →+* C}
    (h : k.comp f = l) (r : ℕ) (p : C) (z : PullbackModule f (Fin r → A)) (i : Fin r) :
    PullbackModule.piEquiv l r
        (PullbackModule.congr h (Fin r → A)
          (PullbackModule.compEquiv f k _ (PullbackModule.tmul k p z))) i =
      p * k (PullbackModule.piEquiv f r z i) := by
  induction z using PullbackModule.inductionOn with
  | tmul q m =>
    have hi := RingHom.congr_fun h (m i)
    simp only [RingHom.comp_apply] at hi
    simp only [PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
      PullbackModule.piEquiv_tmul, map_mul, hi, mul_assoc]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, Pi.add_apply, hx, hy, mul_add]

private theorem restrictTrivialRankEdge {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (r j : ℕ) :
    restrictAdicComparison G R s (Fin r → GlobalDisc F H R)
      ((PullbackModule.piEquiv
          (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) r).trans
        (PullbackModule.piEquiv
          (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) r).symm) j =
      trivialRankEdge G R s r j := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext (g := RingHom.id (PuncturedDivisionDisc G v w R (j + 1)))
  intro z
  induction z using PullbackModule.inductionOn with
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul q m =>
    apply (PullbackModule.piEquiv (globalToPuncturedDisc G v w R (j + 1)) r).injective
    funext i
    simp only [LinearEquiv.coe_toLinearMap, restrictAdicComparison_tmul,
      piEquiv_congr_compEquiv_tmul, trivialRankEdge, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, PullbackModule.compEquiv_tmul, PullbackModule.piEquiv_tmul,
      one_mul]
    have hi := RingHom.congr_fun (adicToPuncturedDisc_comp_legMap_one G R s j) (m i)
    simpa only [RingHom.comp_apply] using congrArg ((puncturedDiscFrob G R s j q) * ·) hi.symm

end FreeComparisonHelpers

/-- Restricting `trivialAdicShtuka G R r` recovers `trivialShtuka G R r` up to isomorphism. -/
theorem trivialAdicShtuka_toShtuka_equiv (r : ℕ) :
    Nonempty (ShtukaEquiv (trivialAdicShtuka G R r).toShtuka (trivialShtuka G R r)) := by
  refine ⟨{ toLinearEquiv := LinearEquiv.refl (GlobalDisc F H R) (Fin r → GlobalDisc F H R)
            comm := ?_ }⟩
  intro v w hw j
  dsimp only [trivialShtuka, trivialAdicShtuka, AdicShtuka.toShtuka]
  rw [restrictTrivialRankEdge]
  exact (ShtukaEquiv.refl (trivialShtuka G R r)).comm v w hw j

/-- Edge isomorphism on the trivial rank-1 module `S_R` given by multiplication by a unit `u` of
`P_{w, j+1, R}` in the canonical basis. -/
@[expose] def trivialLineEdge {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (j : ℕ) (u : (PuncturedDivisionDisc G v w R (j + 1))ˣ) :
    PullbackModule (puncturedDiscFrob G R s j)
      (PullbackModule (globalToPuncturedDisc G v w R j) (GlobalDisc F H R))
      ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
      PullbackModule (globalToPuncturedDisc G v w R (j + 1)) (GlobalDisc F H R) :=
  let e1 :=
    (PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
      (puncturedDiscFrob G R s j) (GlobalDisc F H R)).trans
    (PullbackModule.selfEquiv
      ((puncturedDiscFrob G R s j).comp (globalToPuncturedDisc G v w R j)))
  (e1.trans (LinearEquiv.smulOfUnit u)).trans
    (PullbackModule.selfEquiv (globalToPuncturedDisc G v w R (j + 1))).symm

/-- Rank-1 adic shtuka on the trivial line `S_R` whose adic comparison is multiplication by `t_{v₀}`
at `(v₀, w₀)` (a unit in `U_{w₀, R} = D_{w₀, R}[1 / t_{v₀}]`) and the identity at every other
place. Over `R = A`, its restriction satisfies `IdentifiesLattices` for all levels `j + 2 > 1`
while failing `IdentifiesLattices` at level `1` (`j = 0`) at `(v₀, w₀)`. -/
@[expose] def firstFactorTwistAdicLine (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (_hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) : AdicShtuka G R 1 where
  carrier := GlobalDisc F H R
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_self_rankAtStalk R
  adicComp v w hw :=
    letI := Classical.decEq (HeightOneSpectrum (𝓞 F))
    letI := Classical.decEq (HeightOneSpectrum (𝓞 H))
    let u : (AdicLocalRing G v w R)ˣ :=
      if v = v₀ ∧ w = w₀ then
        (IsLocalization.Away.algebraMap_isUnit (S := AdicLocalRing G v w R)
          (familyDivisionFactor G v w R 1)).unit
      else 1
    let e1 := PullbackModule.selfEquiv
      (legMap G (canonicalLocalGround g hw) R
        (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1)
    let e2 := (PullbackModule.selfEquiv
      (legMap G (canonicalLocalGround g hw) R
        (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0)).symm
    (e1.trans (LinearEquiv.smulOfUnit u)).trans e2
end TrivialModels

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), proof, p. 412.
The explicit rank-1 counterexample over `R = A = 𝓞 F`: take the trivial line `S_A` and use
multiplication by the uniformizer `ϖ` at one level-1 puncture (`(v₀, w₀)`, Lean index `j = 0`)
and the identity in the given basis at every other `(v, w, j)`. -/
@[expose] def uniformizerTwistLine (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (_hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) : Shtuka G (𝓞 F) 1 where
  carrier := GlobalDisc F H (𝓞 F)
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_self_rankAtStalk (𝓞 F)
  edge v w hw j :=
    letI := Classical.decEq (HeightOneSpectrum (𝓞 F))
    letI := Classical.decEq (HeightOneSpectrum (𝓞 H))
    let toP : LocalDiscInv F H v w (𝓞 F) →+* PuncturedDivisionDisc G v w (𝓞 F) (j + 1) :=
      (algebraMap (DivisionDisc G v w (𝓞 F) (j + 1))
        (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))).comp
        (algebraMap (LocalDiscInv F H v w (𝓞 F)) (DivisionDisc G v w (𝓞 F) (j + 1)))
    let u : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
      if v = v₀ ∧ w = w₀ ∧ j = 0 then
        Units.map toP.toMonoidHom
          (IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv F H v w (𝓞 F))
            (localDiscUniformizer F H v w (𝓞 F))).unit
      else 1
    trivialLineEdge G (𝓞 F) (canonicalLocalGround g hw) j u

section LineLatticeHelpers

private def unpuncturedLineEdge (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    (u : (DivisionDisc G v w (𝓞 F) (j + 1))ˣ) :
    PullbackModule (divisionDiscFrob G (𝓞 F) s j)
      (PullbackModule (globalToDivisionDisc G v w (𝓞 F) j) (GlobalDisc F H (𝓞 F)))
      ≃ₗ[DivisionDisc G v w (𝓞 F) (j + 1)]
      PullbackModule (globalToDivisionDisc G v w (𝓞 F) (j + 1)) (GlobalDisc F H (𝓞 F)) :=
  ((PullbackModule.compEquiv _ _ _).trans
      (PullbackModule.selfEquiv
        ((divisionDiscFrob G (𝓞 F) s j).comp (globalToDivisionDisc G v w (𝓞 F) j)))).trans
    ((LinearEquiv.smulOfUnit u).trans (PullbackModule.selfEquiv _).symm)

private theorem unpuncturedLineEdge_baseChange (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    (u : (DivisionDisc G v w (𝓞 F) (j + 1))ˣ) :
    let k := algebraMap (DivisionDisc G v w (𝓞 F) (j + 1)) (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
    let M := GlobalDisc F H (𝓞 F)
    (divisionToPuncturedEquiv G v w (𝓞 F) (j + 1) M).toLinearMap.comp
      ((PullbackModule.map k (unpuncturedLineEdge G s j u).toLinearMap).comp
        (frobDivisionToPuncturedEquiv G s (𝓞 F) j M).symm.toLinearMap) =
      (trivialLineEdge G (𝓞 F) s j (Units.map k.toMonoidHom u)).toLinearMap := by
  dsimp only
  apply PullbackModule.semilinear_ext (g := RingHom.id (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)))
  intro z
  induction z using PullbackModule.inductionOn with
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul q m =>
    have hm := RingHom.congr_fun (frobDivisionToPunctured_ringHom_eq G s (𝓞 F) j) m
    simp only [RingHom.comp_apply] at hm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      frobDivisionToPuncturedEquiv_symm_tmul, divisionToPuncturedEquiv_tmul, PullbackModule.map_tmul,
      unpuncturedLineEdge, trivialLineEdge, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
      PullbackModule.selfEquiv_tmul, PullbackModule.selfEquiv_symm_apply, LinearEquiv.smulOfUnit,
      DistribMulAction.toLinearEquiv_apply, Units.smul_def, smul_eq_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_one, map_mul, one_mul, mul_one,
      RingHom.comp_apply, hm]
    rw [mul_left_comm]

end LineLatticeHelpers

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (c), p. 412.
The uniformizer-twist line has zero orders along every division divisor: its edge isomorphism
identifies the lattices `f_{j+1}^* M^+_j` and `M^+_{j+1}` at every `v`, `w ∣ v`, and `j : ℕ`
(including level `1`, i.e. `j = 0`, since `ϖ` is a unit in `P^+_1`). -/
theorem uniformizerTwistLine_identifiesLattices (G : IntegralModel c)
    (v₀ : HeightOneSpectrum (𝓞 F)) (w₀ : HeightOneSpectrum (𝓞 H))
    (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IdentifiesLattices (uniformizerTwistLine G v₀ w₀ hw₀) v w hw j := by
  classical
  let k := algebraMap (DivisionDisc G v w (𝓞 F) (j + 1)) (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
  let g₀ := algebraMap (LocalDiscInv F H v w (𝓞 F)) (DivisionDisc G v w (𝓞 F) (j + 1))
  let u₀ := (IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv F H v w (𝓞 F))
    (localDiscUniformizer F H v w (𝓞 F))).unit
  let u : (DivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
    if v = v₀ ∧ w = w₀ ∧ j = 0 then Units.map g₀.toMonoidHom u₀ else 1
  rw [identifiesLattices_iff]
  refine ⟨unpuncturedLineEdge G (canonicalLocalGround g hw) j u, ?_⟩
  refine (unpuncturedLineEdge_baseChange G (canonicalLocalGround g hw) j u).trans ?_
  dsimp only [uniformizerTwistLine]
  by_cases h : v = v₀ ∧ w = w₀ ∧ j = 0
  · simp only [u, ite_eq_left h]
    rfl
  · simp only [u, ite_eq_right h, map_one]

section AdicLineObstructionHelpers

private theorem adicUniformizer_not_isUnit (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    ¬ IsUnit (algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))
      (localDiscUniformizer F H v w (𝓞 F))) := by
  let s := canonicalLocalGround g hw
  let a := s.intMap (canonicalLocalUniformizer v)
  let I := Ideal.span {a}
  have hϖ := canonicalUniformizer_irreducible v
  let hI : I.IsMaximal := by
    rw [show I = _ from localUniformizer_span_eq_maximalIdeal s _ hϖ]
    infer_instance
  let : I.IsPrime := hI.isPrime
  let f := PowerSeries.map (Ideal.Quotient.mk I)
  let e := localDiscBaseEquiv (F := F) w
  have hπ : e (PowerSeries.C a) = localDiscUniformizer F H v w (𝓞 F) := by
    rw [show a = _ from localUniformizer_eq s]
    rfl
  have ht : e (G.localDivisionFactor v w 1) = familyDivisionFactor G v w (𝓞 F) 1 := rfl
  intro hu
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff
    (S := AdicLocalRing G v w (𝓞 F)) (familyDivisionFactor G v w (𝓞 F) 1)).mp hu
  have hd : PowerSeries.C a ∣ G.localDivisionFactor v w 1 ^ n :=
    (map_dvd_iff e).mp (by simpa only [map_pow, hπ, ht] using hn)
  have hzero : f (PowerSeries.C a) = 0 := by
    dsimp only [f]
    rw [PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a), map_zero]
  have hred : f (G.localDivisionFactor v w 1) ≠ 0 := by
    rw [show f (G.localDivisionFactor v w 1) = _ from G.localDivisionFactor_mod_uniformizer s _ hϖ 0]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  have hk := map_dvd f hd
  rw [hzero, map_pow, zero_dvd_iff] at hk
  exact (pow_ne_zero n hred) hk

private theorem isUnit_linearEquiv_apply_one {A : Type*} [CommRing A] (e : A ≃ₗ[A] A) :
    IsUnit (e 1) := by
  apply IsUnit.of_mul_eq_one (e.symm 1)
  have h := e.map_smul (e.symm 1) (1 : A)
  simpa only [smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply, mul_comm, one_mul] using h.symm

private theorem restrictAdicComparison_scalar (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
    {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H (𝓞 F)) M]
    (α : PullbackModule
        (legMap G s (𝓞 F) (algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))) 1) M
      ≃ₗ[AdicLocalRing G v w (𝓞 F)]
        PullbackModule
          (legMap G s (𝓞 F) (algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))) 0) M)
    (φ : M →ₗ[GlobalDisc F H (𝓞 F)] GlobalDisc F H (𝓞 F)) (j : ℕ) (m : M) :
    let f := globalToPuncturedDisc G v w (𝓞 F) j
    let f' := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
    let ρ := algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))
    let a₀ := legMap G s (𝓞 F) ρ 0
    let a₁ := legMap G s (𝓞 F) ρ 1
    PullbackModule.selfEquiv f'
      (PullbackModule.map f' φ
        (restrictAdicComparison G (𝓞 F) s M α j
          (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) s j) 1 (PullbackModule.tmul f 1 m)))) =
      adicToPuncturedDisc G (𝓞 F) s.liesOver j
        (PullbackModule.selfEquiv a₀ (PullbackModule.map a₀ φ (α (PullbackModule.tmul a₁ 1 m)))) := by
  dsimp only
  simp only [restrictAdicComparison_tmul, map_one, mul_one]
  generalize α (PullbackModule.tmul
    (legMap G s (𝓞 F) (algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))) 1) 1 m) = x
  induction x using PullbackModule.inductionOn with
  | tmul a n =>
    have h := RingHom.congr_fun (adicToPuncturedDisc_comp_legMap_zero G (𝓞 F) s j) (φ n)
    simp only [RingHom.comp_apply] at h
    simp only [PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul, PullbackModule.map_tmul,
      PullbackModule.selfEquiv_tmul, map_mul, one_mul, h]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]

end AdicLineObstructionHelpers

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (c), p. 412.
The uniformizer-twist line is not in the essential image of `Sht^{ad} → Sht`: no adic shtuka of
rank 1 over `A` (in any carrier universe) restricts to a shtuka isomorphic to
`uniformizerTwistLine G v₀ w₀ hw₀`. -/
theorem uniformizerTwistLine_not_in_essentialImage (G : IntegralModel c)
    (v₀ : HeightOneSpectrum (𝓞 F)) (w₀ : HeightOneSpectrum (𝓞 H))
    (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (Y : AdicShtuka G (𝓞 F) 1) :
    IsEmpty (ShtukaEquiv Y.toShtuka (uniformizerTwistLine G v₀ w₀ hw₀)) := by
  refine ⟨fun E => ?_⟩
  let s := canonicalLocalGround g hw₀
  let ρ := algebraMap (LocalDisc F H w₀ (𝓞 F)) (AdicLocalRing G v₀ w₀ (𝓞 F))
  let a₀ := legMap G s (𝓞 F) ρ 0
  let a₁ := legMap G s (𝓞 F) ρ 1
  let f := globalToPuncturedDisc G v₀ w₀ (𝓞 F) 0
  let f' := globalToPuncturedDisc G v₀ w₀ (𝓞 F) 1
  let π := localDiscUniformizer F H v₀ w₀ (𝓞 F)
  let e : Y.carrier ≃ₗ[GlobalDisc F H (𝓞 F)] GlobalDisc F H (𝓞 F) := E.toLinearEquiv
  let m := e.symm 1
  let α := Y.adicComp v₀ w₀ hw₀
  let b := PullbackModule.selfEquiv a₀
    (PullbackModule.map a₀ e.toLinearMap (α (PullbackModule.tmul a₁ 1 m)))
  have hb : IsUnit b := by
    let η := ((PullbackModule.selfEquiv a₁).symm.trans
      (PullbackModule.mapEquiv a₁ e.symm)).trans
      (α.trans ((PullbackModule.mapEquiv a₀ e).trans (PullbackModule.selfEquiv a₀)))
    have hη : η 1 = b := by
      simp only [η, b, LinearEquiv.trans_apply, PullbackModule.selfEquiv_symm_apply,
        PullbackModule.mapEquiv_tmul, ← PullbackModule.mapEquiv_toLinearMap,
        LinearEquiv.coe_toLinearMap, m]
    exact hη ▸ isUnit_linearEquiv_apply_one η
  let k := algebraMap (DivisionDisc G v₀ w₀ (𝓞 F) 1) (PuncturedDivisionDisc G v₀ w₀ (𝓞 F) 1)
  let u := Units.map (k.comp
    (algebraMap (LocalDiscInv F H v₀ w₀ (𝓞 F)) (DivisionDisc G v₀ w₀ (𝓞 F) 1))).toMonoidHom
    (IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv F H v₀ w₀ (𝓞 F)) π).unit
  have hedge : (uniformizerTwistLine G v₀ w₀ hw₀).edge v₀ w₀ hw₀ 0 =
      trivialLineEdge G (𝓞 F) s 0 u := by
    dsimp only [uniformizerTwistLine]
    rw [ite_eq_left (show v₀ = v₀ ∧ w₀ = w₀ ∧ (0 : ℕ) = 0 from ⟨rfl, rfl, rfl⟩)]
  have hcomm := E.comm v₀ w₀ hw₀ 0
  rw [hedge] at hcomm
  have hcomm' : (trivialLineEdge G (𝓞 F) s 0 u).toLinearMap.comp
      (PullbackModule.map (puncturedDiscFrob G (𝓞 F) s 0) (PullbackModule.map f e.toLinearMap)) =
      (PullbackModule.map f' e.toLinearMap).comp
        (restrictAdicComparison G (𝓞 F) s Y.carrier α 0).toLinearMap := hcomm
  have h := LinearMap.congr_fun hcomm'
    (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) s 0) 1 (PullbackModule.tmul f 1 m))
  have h' := congrArg (PullbackModule.selfEquiv f') h
  have hscalar := restrictAdicComparison_scalar G s α e.toLinearMap 0 m
  have he : e m = 1 := e.apply_symm_apply 1
  have hu : (u : PuncturedDivisionDisc G v₀ w₀ (𝓞 F) 1) = toPuncturedDisc G v₀ w₀ (𝓞 F) 1 π := by
    simp only [u, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec]
    rfl
  have hEq : adicToPuncturedDisc G (𝓞 F) hw₀ 0 (ρ π) =
      adicToPuncturedDisc G (𝓞 F) hw₀ 0 b := by
    rw [show adicToPuncturedDisc G (𝓞 F) hw₀ 0 (ρ π) = toPuncturedDisc G v₀ w₀ (𝓞 F) 1 π by
      exact RingHom.congr_fun (adicToPuncturedDisc_comp_algebraMap G (𝓞 F) hw₀ 0) π]
    rw [← hscalar]
    dsimp only [f, f'] at h'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
      trivialLineEdge, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
      PullbackModule.selfEquiv_tmul, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
      Units.smul_def, smul_eq_mul, LinearEquiv.apply_symm_apply,
      he, map_one, mul_one, hu] at h'
    exact h'
  exact adicUniformizer_not_isUnit G hw₀ ((adicToPuncturedDisc_injective_base G hw₀ hEq).symm ▸ hb)

/-- Paper: Complete Proposition IV.2.1.2.3 (`sht:restriction`), part (c), p. 412.
The restriction functor `Sht^{ad} → Sht` is not essentially surjective, even over `R = A` for
rank-1 shtukas (lines) whose comparisons identify the lattices (have zero orders) along every
division divisor. -/
theorem adicShtuka_toShtuka_not_essentiallySurjective.{uF, uH, uY}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c) :
    ∃ X : Shtuka.{uF, uH, uF, max uF uH} G (𝓞 F) 1,
      (∀ v w hw j, IdentifiesLattices X v w hw j) ∧
      ∀ Y : AdicShtuka.{uF, uH, uF, uY} G (𝓞 F) 1, IsEmpty (ShtukaEquiv Y.toShtuka X) := by
  obtain ⟨p, hp₀, hp⟩ := Ring.exists_maximal_of_not_isField (RingOfIntegers.not_isField F)
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp₀⟩
  let : v.asIdeal.IsMaximal := hp
  obtain ⟨q, hq, hw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) v.asIdeal
  let w : HeightOneSpectrum (𝓞 H) :=
    ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField H)⟩
  have hw' : w.asIdeal.LiesOver v.asIdeal := hw
  exact ⟨uniformizerTwistLine G v w hw', uniformizerTwistLine_identifiesLattices G v w hw',
    uniformizerTwistLine_not_in_essentialImage G v w hw'⟩

end CounterexampleAndWitness

/-! ### Mandatory joint-hypothesis non-vacuity witness -/

section NonVacuityWitness

section TrivialLatticeWitness

private theorem trivialRankEdge_has_lattice
    {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (r j : ℕ) :
    IdentifiesLattices (trivialAdicShtuka G (𝓞 F) r).toShtuka v w hw j := by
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
          have hc : PullbackModule.congr (rfl : k.comp f' = k.comp f') M =
              LinearEquiv.refl _ (PullbackModule (k.comp f') M) := by
            apply LinearEquiv.toLinearMap_injective
            apply PullbackModule.semilinear_ext (g := RingHom.id (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)))
            intro m
            exact PullbackModule.congr_tmul (rfl : k.comp f' = k.comp f') 1 m
          have hh := piEquiv_congr_compEquiv_tmul (rfl : k.comp f' = k.comp f') r a x i
          rw [hc, LinearEquiv.refl_apply] at hh
          exact hh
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
  refine ⟨e, hlift.trans ?_⟩
  exact congrArg LinearEquiv.toLinearMap (restrictTrivialRankEdge G (𝓞 F) s r j).symm

end TrivialLatticeWitness

section FirstFactorTwistWitness

private theorem divisionToPuncturedEquiv_scalar {F H : Type*}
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

private theorem firstFactorTwistAdicLine_scalar {F H : Type*}
    [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    let X := (firstFactorTwistAdicLine G (𝓞 F) v w hw).toShtuka
    let p := globalToPuncturedDisc G v w (𝓞 F) 0
    let p' := globalToPuncturedDisc G v w (𝓞 F) 1
    PullbackModule.selfEquiv p'
      (X.edge v w hw 0 (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) 0)
        1 (PullbackModule.tmul p 1 (1 : GlobalDisc F H (𝓞 F))))) =
      algebraMap (DivisionDisc G v w (𝓞 F) 1) (PuncturedDivisionDisc G v w (𝓞 F) 1)
        (divisionFactorDisc G v w (𝓞 F) 1) := by
  dsimp only
  let s := canonicalLocalGround g hw
  let ρ := algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))
  let α : PullbackModule (legMap G s (𝓞 F) ρ 1) (GlobalDisc F H (𝓞 F))
      ≃ₗ[AdicLocalRing G v w (𝓞 F)]
      PullbackModule (legMap G s (𝓞 F) ρ 0) (GlobalDisc F H (𝓞 F)) :=
    (firstFactorTwistAdicLine G (𝓞 F) v w hw).adicComp v w hw
  have h := restrictAdicComparison_scalar G s α
    (LinearMap.id : GlobalDisc F H (𝓞 F) →ₗ[GlobalDisc F H (𝓞 F)] GlobalDisc F H (𝓞 F)) 0 1
  dsimp only at h
  simp only [PullbackModule.map_id, LinearMap.id_apply] at h
  refine h.trans ?_
  dsimp only [α, firstFactorTwistAdicLine]
  rw [ite_eq_left (show v = v ∧ w = w from ⟨rfl, rfl⟩)]
  dsimp only [s]
  simp only [LinearEquiv.trans_apply, PullbackModule.selfEquiv_tmul, LinearEquiv.apply_symm_apply,
    map_one, mul_one, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
    Units.smul_def, smul_eq_mul, IsUnit.unit_spec]
  exact RingHom.congr_fun (adicToPuncturedDisc_comp_algebraMap G (𝓞 F) hw 0)
    (familyDivisionFactor G v w (𝓞 F) 1)

private theorem firstFactorTwistAdicLine_lattice_failure {F H : Type*}
    [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) :
    ¬ IdentifiesLattices (firstFactorTwistAdicLine G (𝓞 F) v w hw).toShtuka v w hw 0 := by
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
    exact hη ▸ isUnit_linearEquiv_apply_one η
  have h : (divisionToPuncturedEquiv G v w (𝓞 F) 1 M)
      (PullbackModule.map k e'.toLinearMap ((frobDivisionToPuncturedEquiv G s (𝓞 F) 0 M).symm y)) =
      (firstFactorTwistAdicLine G (𝓞 F) v w hw).toShtuka.edge v w hw 0 y :=
    LinearMap.congr_fun he y
  have h' := congrArg (PullbackModule.selfEquiv p') h
  have hscalar := firstFactorTwistAdicLine_scalar G v w hw
  dsimp only at hscalar
  have hz : k b = k (divisionFactorDisc G v w (𝓞 F) 1) := by
    calc
      k b = PullbackModule.selfEquiv p'
          (divisionToPuncturedEquiv G v w (𝓞 F) 1 (GlobalDisc F H (𝓞 F))
            (PullbackModule.tmul k 1 (e' x))) :=
        (divisionToPuncturedEquiv_scalar G v w 1 (e' x)).symm
      _ = k (divisionFactorDisc G v w (𝓞 F) 1) := by
        dsimp only [y, s, p, p', k, M] at h'
        simp only [frobDivisionToPuncturedEquiv_symm_tmul, map_one, mul_one,
          PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap] at h'
        exact h'.trans hscalar
  exact (firstDivisionDisc_restriction_properties G hw).2.2
    ((firstDivisionDisc_restriction_properties G hw).2.1 hz ▸ hb)

end FirstFactorTwistWitness

section BaseChangeWitness

private theorem globalDisc_baseChange_id (F H : Type*)
    [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R) = RingHom.id _ := by
  have ht : (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H))
      (AlgHom.id (𝓞 F) R)).toRingHom = RingHom.id _ := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [GlobalDisc.baseChange, ht]
  apply RingHom.ext
  exact congrFun PowerSeries.map_id

end BaseChangeWitness

/-- Joint-hypothesis non-vacuity witness for §§IV.2.1.1–IV.2.1.2: over `F = H = ℚ` and `R = 𝓞 ℚ`,
for every rational prime `p` and rank `r`, the ground data `(g, c, v, s, G)` exist, all five
coefficient rings `S_A`, `V_{v,A}`, `U_{v,A}`, `P^+_{v,1,A}`, `P_{v,1,A}` are nontrivial, the
trivial adic shtuka of rank `r` restricts to the trivial shtuka and identifies all lattices, the
uniformizer-twist line has zero orders everywhere yet lies outside the essential image of
`Sht^{ad} → Sht`, the `t_v`-twisted rank-1 adic shtuka (`firstFactorTwistAdicLine`) fails
`IdentifiesLattices` at level `1` (`j = 0`) while satisfying it at every level `j + 2 > 1`
(witnessing `IdentifiesLattices` both true and false), and over `R = ℚ` (where `p` is a unit)
`V_{v,ℚ}` collapses to the zero ring. -/
theorem shtukas_nonvacuity_witness.{uZ} (p : ℕ) (hp : Nat.Prime p) (r : ℕ) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (s : LocalGround g v v) (G : IntegralModel c)
      (Y : AdicShtuka.{0, 0, 0, 0} G (𝓞 ℚ) r) (X : Shtuka.{0, 0, 0, 0} G (𝓞 ℚ) 1),
      residueChar v = p ∧
      Nontrivial (GlobalDisc ℚ ℚ (𝓞 ℚ)) ∧
      Nontrivial (LocalCoeffRing ℚ ℚ v (𝓞 ℚ)) ∧
      Nontrivial (AdicLocalRing G v v (𝓞 ℚ)) ∧
      Nontrivial (DivisionDisc G v v (𝓞 ℚ) 1) ∧
      Nontrivial (PuncturedDivisionDisc G v v (𝓞 ℚ) 1) ∧
      Nonempty (AdicExtensionAt Y.toShtuka v v s.liesOver) ∧
      Nonempty (AdicShtukaEquiv Y Y) ∧ Nonempty (AdicShtukaHom Y Y) ∧
      Nonempty (ShtukaHom Y.toShtuka Y.toShtuka) ∧
      GlobalDisc.baseChange ℚ ℚ (AlgHom.id (𝓞 ℚ) (𝓞 ℚ)) = RingHom.id _ ∧
      v.asIdeal.map (algebraMap (𝓞 ℚ) ℚ) = ⊤ ∧
      Nonempty (ShtukaEquiv Y.toShtuka (trivialShtuka G (𝓞 ℚ) r)) ∧
      (∀ u w hw j, IdentifiesLattices Y.toShtuka u w hw j) ∧
      (∀ u w hw j, IdentifiesLattices X u w hw j) ∧
      (∀ Z : AdicShtuka.{0, 0, 0, uZ} G (𝓞 ℚ) 1, IsEmpty (ShtukaEquiv Z.toShtuka X)) ∧
      ¬ IdentifiesLattices (firstFactorTwistAdicLine G (𝓞 ℚ) v v s.liesOver).toShtuka v v
          s.liesOver 0 ∧
      (∀ u w hw j,
        IdentifiesLattices (firstFactorTwistAdicLine G (𝓞 ℚ) v v s.liesOver).toShtuka u w hw
          (j + 1)) ∧
      Subsingleton (LocalCoeffRing ℚ ℚ v ℚ) := by
  obtain ⟨g, c, v, s, G, ϖ, _, _, hc, _⟩ := multiplicativeGroup_divisionSeries_witness p hp
  let Y := trivialAdicShtuka G (𝓞 ℚ) r
  let X := uniformizerTwistLine G v v s.liesOver
  have hS : Nontrivial (GlobalDisc ℚ ℚ (𝓞 ℚ)) :=
    (GlobalDisc.fromBase_bijective ℚ ℚ).injective.nontrivial
  have hV : Nontrivial (LocalCoeffRing ℚ ℚ v (𝓞 ℚ)) :=
    (LocalCoeffRing.fromInt_bijective ℚ ℚ v).injective.nontrivial
  let : Nontrivial (LocalDisc ℚ ℚ v (𝓞 ℚ)) := (localDiscBaseEquiv (F := ℚ) v).injective.nontrivial
  let hP : Nontrivial (PuncturedDivisionDisc G v v (𝓞 ℚ) 1) :=
    (toPuncturedDisc_injective_base G s.liesOver).nontrivial
  have hD : Nontrivial (DivisionDisc G v v (𝓞 ℚ) 1) :=
    (firstDivisionDisc_restriction_properties G s.liesOver).1.nontrivial
  have hU : Nontrivial (AdicLocalRing G v v (𝓞 ℚ)) :=
    (adicToPuncturedDisc G (𝓞 ℚ) s.liesOver 0).domain_nontrivial
  let ext : AdicExtensionAt Y.toShtuka v v s.liesOver :=
    { adicComp := Y.adicComp v v s.liesOver
      restrict_eq := fun _ => rfl }
  let e : AdicShtukaEquiv Y Y :=
    { toLinearEquiv := LinearEquiv.refl _ _
      comm := by
        intro u w hw
        rw [LinearEquiv.refl_toLinearMap, PullbackModule.map_id, PullbackModule.map_id,
          LinearMap.comp_id, LinearMap.id_comp] }
  let f : AdicShtukaHom Y Y := ⟨e.toLinearEquiv.toLinearMap, e.comm⟩
  have htop : v.asIdeal.map (algebraMap (𝓞 ℚ) ℚ) = ⊤ :=
    (Ideal.eq_bot_or_top _).resolve_left (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
  exact ⟨g, c, v, s, G, Y, X, hc, hS, hV, hU, hD, hP, ⟨ext⟩, ⟨e⟩, ⟨f⟩, ⟨f.toShtukaHom⟩, globalDisc_baseChange_id ℚ ℚ (𝓞 ℚ), htop,
    trivialAdicShtuka_toShtuka_equiv G (𝓞 ℚ) r,
    fun _ _ hw j => trivialRankEdge_has_lattice G hw r j,
    uniformizerTwistLine_identifiesLattices G v v s.liesOver,
    uniformizerTwistLine_not_in_essentialImage G v v s.liesOver,
    firstFactorTwistAdicLine_lattice_failure G v v s.liesOver,
    adicShtuka_toShtuka_identifiesLattices (firstFactorTwistAdicLine G (𝓞 ℚ) v v s.liesOver),
    LocalCoeffRing.subsingleton_of_ideal_map_top s.liesOver ℚ htop⟩

end NonVacuityWitness

end Masullo.PartIV.Shtukas
