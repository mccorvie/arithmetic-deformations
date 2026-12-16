module

public import Masullo.PartIV.Chapter2.FamilyFrobenius
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.PowerSeries.Adic.Complete

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

section CompletionUnitHelper

/-- If `a * b = d - u` with `u` a unit, then `a` becomes a unit in the `(d)`-adic completion,
because `d` lies in the Jacobson radical there. -/
private theorem isUnit_algebraMap_adicCompletion_of_mul_eq_sub {E : Type*} [CommRing E]
    {a b d u : E} (hu : IsUnit u) (h : a * b = d - u) :
    IsUnit (algebraMap E (AdicCompletion (Ideal.span {d}) E) a) := by
  let ι := algebraMap E (AdicCompletion (Ideal.span {d}) E)
  have hc : IsAdicComplete ((Ideal.span {d}).map ι) (AdicCompletion (Ideal.span {d}) E) :=
    AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton d)
  have hd : ι d ∈ Ring.jacobson (AdicCompletion (Ideal.span {d}) E) :=
    IsAdicComplete.le_jacobson _ (Ideal.mem_map_of_mem ι (Ideal.mem_span_singleton_self d))
  obtain ⟨u', hu'⟩ := hu.map ι
  have h1 : IsUnit (ι d * (-(↑u'⁻¹ : AdicCompletion (Ideal.span {d}) E)) + 1) :=
    Ring.mem_jacobson_iff.mp hd _
  have h2 : ι a * ι b = -(u' : AdicCompletion (Ideal.span {d}) E) *
      (ι d * (-(↑u'⁻¹ : AdicCompletion (Ideal.span {d}) E)) + 1) := by
    rw [← map_mul, h, map_sub, ← hu']
    linear_combination (-ι d) * u'.mul_inv
  exact isUnit_of_mul_isUnit_left (h2 ▸ u'.isUnit.neg.mul h1)

end CompletionUnitHelper

/-! ### The two localizations and completions (`sht:adic`, `sht:germ`) -/

section LocalRings

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section AdicRing
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.4) (`sht:adic`), p. 411. The adic local ring
`U_{w,R} = D_{w,R}[1 / t_v]`, obtained by inverting the first division factor `t_v = d_{v,1}`
in the completed local formal disc `D_{w,R}`. -/
@[expose] def AdicLocalRing : Type _ :=
  Localization.Away (familyDivisionFactor G v w R 1)

instance instCommRingAdicLocalRing : CommRing (AdicLocalRing G v w R) :=
  inferInstanceAs (CommRing (Localization.Away (familyDivisionFactor G v w R 1)))

instance instAlgebraAdicLocalRing : Algebra (LocalDisc F H w R) (AdicLocalRing G v w R) :=
  inferInstanceAs (Algebra (LocalDisc F H w R) (Localization.Away (familyDivisionFactor G v w R 1)))

instance instIsLocalizationAdicLocalRing :
    IsLocalization.Away (familyDivisionFactor G v w R 1) (AdicLocalRing G v w R) :=
  inferInstanceAs (IsLocalization.Away (familyDivisionFactor G v w R 1)
    (Localization.Away (familyDivisionFactor G v w R 1)))
end AdicRing

section InvUniformizer
variable (F H) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- The image of `canonicalGlobalUniformizer v` in `D_{w,R}` (a constant series generating the
ideal of `ϖ` in `D_{w,R}`). -/
@[expose] def localDiscUniformizer : LocalDisc F H w R :=
  LocalDisc.fromBase F H w R
    (PowerSeries.C (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))))

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.5) (`sht:germ`), p. 411. The intermediate ring
`D_{w,R}[1 / ϖ]` obtained by inverting a uniformizer `ϖ` of `F_v` *before* completing at
`(d_{v,j})`. -/
@[expose] def LocalDiscInv : Type _ :=
  Localization.Away (localDiscUniformizer F H v w R)

instance instCommRingLocalDiscInv : CommRing (LocalDiscInv F H v w R) :=
  inferInstanceAs (CommRing (Localization.Away (localDiscUniformizer F H v w R)))

instance instAlgebraLocalDiscInv : Algebra (LocalDisc F H w R) (LocalDiscInv F H v w R) :=
  inferInstanceAs (Algebra (LocalDisc F H w R) (Localization.Away (localDiscUniformizer F H v w R)))

instance instIsLocalizationLocalDiscInv :
    IsLocalization.Away (localDiscUniformizer F H v w R) (LocalDiscInv F H v w R) :=
  inferInstanceAs (IsLocalization.Away (localDiscUniformizer F H v w R)
    (Localization.Away (localDiscUniformizer F H v w R)))
end InvUniformizer

section UniformizerHelpers

/-- The image of any uniformizer of `F_v` in `D_{w,R}` is associated to `localDiscUniformizer`. -/
private theorem localDiscUniformizer_associated {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] {a : w.adicCompletionIntegers H}
    (ha : Ideal.span {a} = IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) :
    Associated (localDiscUniformizer F H v w R)
      (LocalDisc.fromBase F H w R (PowerSeries.C a)) := by
  have h : Associated (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))) a := by
    rw [← Ideal.span_singleton_eq_span_singleton, ha, ← s.intMap_extends]
    exact localUniformizer_span_eq_maximalIdeal s (canonicalLocalUniformizer v)
      (canonicalLocalUniformizer_irreducible v)
  exact h.map ((LocalDisc.fromBase F H w R).comp PowerSeries.C)

end UniformizerHelpers

section DivisionRings
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.5), p. 411. Independence of uniformizer: for every
uniformizer `ϖ` of `F_v`, `LocalDiscInv F H v w R` is the localization of `D_{w,R}` away from
the image of `s.intMap ϖ`. -/
theorem localDiscInv_isLocalization_any_uniformizer {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ) :
    IsLocalization.Away (LocalDisc.fromBase F H w R (PowerSeries.C (s.intMap ϖ)))
      (LocalDiscInv F H v w R) :=
  IsLocalization.Away.of_associated (localDiscUniformizer_associated s R
    (localUniformizer_span_eq_maximalIdeal s ϖ hϖ))

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.1), p. 411. The local Frobenius `φ_w` on `D_{w,R}` fixes
the uniformizer `localDiscUniformizer F H v w R` (since `σ_v` fixes `F`). -/
theorem familyLocalFrobenius_uniformizer (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] :
    familyLocalFrobenius G s R (localDiscUniformizer F H v w R) =
      localDiscUniformizer F H v w R := by
  have hC (b : w.adicCompletionIntegers H) : LocalDisc.fromBase F H w R (PowerSeries.C b) =
      PowerSeries.C (LocalCoeffRing.fromInt F H w R b) := PowerSeries.map_C _ b
  rw [localDiscUniformizer, hC, familyLocalFrobenius_C, LocalCoeffRing.frob_fromInt,
    ← s.intMap_extends, s.tauInt_intMap]

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.5); IV.2.1.2, p. 411. The induced Frobenius endomorphism
`D_{w,R}[1 / ϖ] →+* D_{w,R}[1 / ϖ]`. -/
def localDiscInvFrobenius (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] : LocalDiscInv F H v w R →+* LocalDiscInv F H v w R :=
  IsLocalization.Away.lift (localDiscUniformizer F H v w R)
    (g := (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)).comp
      (familyLocalFrobenius G s R))
    (by
      rw [RingHom.comp_apply, familyLocalFrobenius_uniformizer]
      exact IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w R))

/-- Characterizing equation for `localDiscInvFrobenius` on the image of `D_{w,R}`. -/
@[simp] theorem localDiscInvFrobenius_algebraMap (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x : LocalDisc F H w R) :
    localDiscInvFrobenius G s R (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) x) =
      algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) (familyLocalFrobenius G s R x) := by
  exact IsLocalization.Away.lift_eq (localDiscUniformizer F H v w R) _ x

variable (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ)

/-- The image of the `j`-th division factor `d_{v,j}` in `D_{w,R}[1 / ϖ]` (with `d_{v,0} = h`). -/
@[expose] def divisionFactorInv : LocalDiscInv F H v w R :=
  algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) (familyDivisionFactor G v w R j)

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.5) (`sht:germ`); IV.2.1.2, p. 411. The formal
neighbourhood `P^+_{w,j,R} = (D_{w,R}[1 / ϖ])^∧_{(d_{v,j})}` of the `j`-th division divisor in
characteristic zero (inverting `ϖ` first, then completing at `(d_{v,j})`), defined for all
`j : ℕ` including `j = 0` (`d_{v,0} = h`). -/
@[expose] def DivisionDisc : Type _ :=
  AdicCompletion (Ideal.span {divisionFactorInv G v w R j}) (LocalDiscInv F H v w R)

instance instCommRingDivisionDisc : CommRing (DivisionDisc G v w R j) :=
  inferInstanceAs (CommRing (AdicCompletion
    (Ideal.span {divisionFactorInv G v w R j}) (LocalDiscInv F H v w R)))

instance instAlgebraDivisionDisc : Algebra (LocalDiscInv F H v w R) (DivisionDisc G v w R j) :=
  inferInstanceAs (Algebra (LocalDiscInv F H v w R) (AdicCompletion
    (Ideal.span {divisionFactorInv G v w R j}) (LocalDiscInv F H v w R)))

/-- The canonical ring homomorphism `D_{w,R} →+* P^+_{w,j,R}`. -/
@[expose] def toDivisionDisc : LocalDisc F H w R →+* DivisionDisc G v w R j :=
  (algebraMap (LocalDiscInv F H v w R) (DivisionDisc G v w R j)).comp
    (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R))

/-- The canonical ring homomorphism `S_R →+* P^+_{w,j,R}` via `i_w`. The restriction `M^+_j` of
an `S_R`-module `M` to `P^+_{w,j,R}` is `PullbackModule (globalToDivisionDisc G v w R j) M`. -/
@[expose] def globalToDivisionDisc : GlobalDisc F H R →+* DivisionDisc G v w R j :=
  (toDivisionDisc G v w R j).comp (localFamilyDiscMap F H w R)

/-- The image of the `j`-th division factor `d_{v,j}` in `P^+_{w,j,R}`. -/
@[expose] def divisionFactorDisc : DivisionDisc G v w R j :=
  algebraMap (LocalDiscInv F H v w R) (DivisionDisc G v w R j) (divisionFactorInv G v w R j)

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.5) (`sht:germ`); IV.2.1.2, p. 411. The punctured formal
neighbourhood `P_{w,j,R} = P^+_{w,j,R}[1 / d_{v,j}]` of the `j`-th division divisor in
characteristic zero (inverting `d_{v,j}` *after* completing at `(d_{v,j})`), defined for all
`j : ℕ` including `j = 0`. -/
@[expose] def PuncturedDivisionDisc : Type _ :=
  Localization.Away (divisionFactorDisc G v w R j)

instance instCommRingPuncturedDivisionDisc : CommRing (PuncturedDivisionDisc G v w R j) :=
  inferInstanceAs (CommRing (Localization.Away (divisionFactorDisc G v w R j)))

instance instAlgebraPuncturedDivisionDisc :
    Algebra (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j) :=
  inferInstanceAs (Algebra (DivisionDisc G v w R j)
    (Localization.Away (divisionFactorDisc G v w R j)))

instance instIsLocalizationPuncturedDivisionDisc :
    IsLocalization.Away (divisionFactorDisc G v w R j) (PuncturedDivisionDisc G v w R j) :=
  inferInstanceAs (IsLocalization.Away (divisionFactorDisc G v w R j)
    (Localization.Away (divisionFactorDisc G v w R j)))

/-- The canonical ring homomorphism `D_{w,R} →+* P_{w,j,R}`. -/
@[expose] def toPuncturedDisc : LocalDisc F H w R →+* PuncturedDivisionDisc G v w R j :=
  (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)).comp
    (toDivisionDisc G v w R j)

/-- The canonical ring homomorphism `S_R →+* P_{w,j,R}` via `i_w`. The restriction `M_j` of an
`S_R`-module `M` to `P_{w,j,R}` is `PullbackModule (globalToPuncturedDisc G v w R j) M`. -/
@[expose] def globalToPuncturedDisc : GlobalDisc F H R →+* PuncturedDivisionDisc G v w R j :=
  (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)).comp
    (globalToDivisionDisc G v w R j)
end DivisionRings

section MaximalIdealHelpers

/-- Every division factor `d_{v,j}` is a nonunit of the local ring `D_w = V_w⟦h⟧`. -/
private theorem localDivisionFactor_mem_maximalIdeal {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    G.localDivisionFactor v w j ∈
      IsLocalRing.maximalIdeal (PowerSeries (w.adicCompletionIntegers H)) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  cases j with
  | zero =>
    have h0 : G.localDivisionFactor v w 0 = PowerSeries.X := PowerSeries.map_X _
    rw [h0]
    exact PowerSeries.prime_X.not_isUnit
  | succ j =>
    intro hu
    let s := canonicalLocalGround g hw
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
    have h := hu.map (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {s.intMap ϖ})))
    rw [G.localDivisionFactor_mod_uniformizer s ϖ hϖ j] at h
    have hq : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    have hn : v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
    have h1 := h.map PowerSeries.constantCoeff
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hn, isUnit_zero_iff] at h1
    have h2 := (Ideal.Quotient.zero_eq_one_iff).mp h1
    rw [localUniformizer_span_eq_maximalIdeal s ϖ hϖ] at h2
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top h2

end MaximalIdealHelpers

/-- Paper: Complete IV.2.1.1, p. 411. Order-of-operations remark: already for `R = A`, the
completed local disc `D_w = V_w⟦h⟧` is `(d_{v,j})`-adically complete for every `j : ℕ`, so
completing `D_w` at `t_v` before inverting `ϖ` would return `D_w` (and inverting `t_v` would
recover `U_{w,A}` rather than `P_{w,1,A}`). -/
theorem localDisc_isAdicComplete_divisionFactor {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IsAdicComplete (Ideal.span {G.localDivisionFactor v w j})
      (PowerSeries (w.adicCompletionIntegers H)) :=
  IsAdicComplete.span_singleton_of_mem (I := IsLocalRing.maximalIdeal _)
    (localDivisionFactor_mem_maximalIdeal G hw j)

end LocalRings

/-! ### Transition maps between division discs (`sht:discs`) -/

section DiscTransitions

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

section FrobeniusHelpers

/-- The Frobenius of `D_{w,R}[1 / ϖ]` sends `h` to `h · t_v`. -/
private theorem localDiscInvFrobenius_divisionFactorInv_zero (s : LocalGround g v w) :
    localDiscInvFrobenius G s R (divisionFactorInv G v w R 0) =
      divisionFactorInv G v w R 0 * divisionFactorInv G v w R 1 := by
  rw [divisionFactorInv, localDiscInvFrobenius_algebraMap,
    familyLocalFrobenius_divisionFactor_zero, map_mul]
  rfl

/-- The Frobenius of `D_{w,R}[1 / ϖ]` sends `d_{v,j+1}` to `d_{v,j+2}`. -/
private theorem localDiscInvFrobenius_divisionFactorInv_succ (s : LocalGround g v w) (j : ℕ) :
    localDiscInvFrobenius G s R (divisionFactorInv G v w R (j + 1)) =
      divisionFactorInv G v w R (j + 2) := by
  rw [divisionFactorInv, localDiscInvFrobenius_algebraMap,
    familyLocalFrobenius_divisionFactor_succ]
  rfl

end FrobeniusHelpers

/-- Paper: Complete IV.2.1.2, (IV.2.1.2.1) (`sht:discs`), p. 411. For every `j : ℕ` (representing
the transition from level `j` to level `j + 1 ≥ 1`), the local Frobenius on `D_{w,R}[1 / ϖ]`
sends `(d_{v,j})` into `(d_{v,j+1})`: for `j = 0` (paper level `1`), `h ↦ h · t_v`, and for
`j ≥ 1` (paper level `j + 1 > 1`), `d_{v,j} ↦ d_{v,j+1}`. -/
theorem localDiscInvFrobenius_divisionFactor_mem_span (s : LocalGround g v w) (j : ℕ) :
    Ideal.span {divisionFactorInv G v w R j} ≤
      (Ideal.span {divisionFactorInv G v w R (j + 1)}).comap (localDiscInvFrobenius G s R) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  cases j with
  | zero =>
    rw [localDiscInvFrobenius_divisionFactorInv_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  | succ j =>
    rw [localDiscInvFrobenius_divisionFactorInv_succ]
    exact Ideal.mem_span_singleton_self _

/-- Paper: Complete IV.2.1.2, (IV.2.1.2.1) (`sht:discs`), p. 411. The Frobenius transition map
`f_{j+1}^* : P^+_j →+* P^+_{j+1}` (`j : ℕ`, corresponding to paper index `j + 1 ≥ 1`) between
formal neighbourhoods of consecutive division divisors. -/
def divisionDiscFrob (s : LocalGround g v w) (j : ℕ) :
    DivisionDisc G v w R j →+* DivisionDisc G v w R (j + 1) :=
  (AdicCompletion.mapₐ (localDiscInvFrobenius G s R).toIntAlgHom
    (localDiscInvFrobenius_divisionFactor_mem_span G R s j)).toRingHom

/-- Characterizing equation for `divisionDiscFrob` on the image of `D_{w,R}[1 / ϖ]`. -/
@[simp] theorem divisionDiscFrob_algebraMap (s : LocalGround g v w) (j : ℕ)
    (x : LocalDiscInv F H v w R) :
    divisionDiscFrob G R s j (algebraMap (LocalDiscInv F H v w R) (DivisionDisc G v w R j) x) =
      algebraMap (LocalDiscInv F H v w R) (DivisionDisc G v w R (j + 1))
        (localDiscInvFrobenius G s R x) := by
  exact AdicCompletion.mapₐ_of (localDiscInvFrobenius G s R).toIntAlgHom
    (localDiscInvFrobenius_divisionFactor_mem_span G R s j) x

/-- Paper: Complete IV.2.1.2, p. 411. Exceptional `j = 1` unit property: the parameter
`d_{v,0} = h` is a unit in `P^+_{w,1,R}` ("along `t_v = 0` after inverting `ϖ`"). -/
theorem divisionDisc_isUnit_X_one (hw : w.asIdeal.LiesOver v.asIdeal) :
    IsUnit (toDivisionDisc G v w R 1 (familyDivisionFactor G v w R 0)) := by
  let s := canonicalLocalGround g hw
  let t := G.localDivisionFactor v w 1
  let β := (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)).comp
    (LocalDisc.fromBase F H w R)
  have hspan : Ideal.span {t.constantCoeff} =
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) :=
    (G.localDivisionFactor_one_constantCoeff_span s _
      (canonicalLocalUniformizer_irreducible v)).trans
      (localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v))
  have hu : IsUnit (β (PowerSeries.C t.constantCoeff)) :=
    ((localDiscUniformizer_associated s R hspan).map
      (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R))).isUnit
      (IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w R))
  have hX : G.localDivisionFactor v w 0 = PowerSeries.X := PowerSeries.map_X _
  obtain ⟨t', ht'⟩ : (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ∣
      t - PowerSeries.C t.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hmul : divisionFactorInv G v w R 0 * β t' =
      divisionFactorInv G v w R 1 - β (PowerSeries.C t.constantCoeff) := by
    change β (G.localDivisionFactor v w 0) * β t' = β t - β (PowerSeries.C t.constantCoeff)
    rw [hX, ← map_mul, ← ht', map_sub]
  exact isUnit_algebraMap_adicCompletion_of_mul_eq_sub hu hmul

/-- Paper: Complete IV.2.1.2, (IV.2.1.2.1), p. 411. For every `j : ℕ` (paper level `j + 1 ≥ 1`),
`f_{j+1}^*(d_{v,j})` maps to a unit in `P_{j+1}`: for `j ≥ 1` it is `d_{v,j+1}`, while for
`j = 0` it is `h · t_v` where `h` is already a unit in `P^+_1` (`divisionDisc_isUnit_X_one`)
and `t_v` is inverted in `P_1`. -/
theorem divisionDiscFrob_map_d_isUnit (s : LocalGround g v w) (j : ℕ) :
    IsUnit ((algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)))
      (divisionDiscFrob G R s j (divisionFactorDisc G v w R j))) := by
  rw [divisionFactorDisc, divisionDiscFrob_algebraMap]
  cases j with
  | zero =>
    rw [localDiscInvFrobenius_divisionFactorInv_zero, map_mul, map_mul]
    exact ((divisionDisc_isUnit_X_one G R s.liesOver).map _).mul
      (IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w R 1))
  | succ j =>
    rw [localDiscInvFrobenius_divisionFactorInv_succ]
    exact IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w R (j + 2))

/-- Paper: Complete IV.2.1.2, (IV.2.1.2.1) (`sht:discs`), p. 411. The Frobenius transition map
`f_{j+1}^* : P_j →+* P_{j+1}` (`j : ℕ`, corresponding to paper index `j + 1 ≥ 1`) between
punctured formal neighbourhoods of consecutive division divisors. -/
def puncturedDiscFrob (s : LocalGround g v w) (j : ℕ) :
    PuncturedDivisionDisc G v w R j →+* PuncturedDivisionDisc G v w R (j + 1) :=
  IsLocalization.Away.lift (divisionFactorDisc G v w R j)
    (g := (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))).comp
      (divisionDiscFrob G R s j))
    (divisionDiscFrob_map_d_isUnit G R s j)

/-- Paper: Complete IV.2.1.2, (IV.2.1.2.1), p. 411. `f_{j+1}^* : P^+_j →+* P^+_{j+1}` is induced
by `φ_w : D_{w,R} →+* D_{w,R}`. -/
theorem divisionDiscFrob_comp_toDivisionDisc (s : LocalGround g v w) (j : ℕ) :
    (divisionDiscFrob G R s j).comp (toDivisionDisc G v w R j) =
      (toDivisionDisc G v w R (j + 1)).comp (familyLocalFrobenius G s R) := by
  ext1 x
  simp only [toDivisionDisc, RingHom.comp_apply, divisionDiscFrob_algebraMap,
    localDiscInvFrobenius_algebraMap]

/-- Paper: Complete IV.2.1.2, (IV.2.1.2.1), p. 411. Compatibility of `f_{j+1}^*` before and after
puncturing: `P^+_j → P_j → P_{j+1}` equals `P^+_j → P^+_{j+1} → P_{j+1}`. -/
theorem puncturedDiscFrob_comp_algebraMap (s : LocalGround g v w) (j : ℕ) :
    (puncturedDiscFrob G R s j).comp
        (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)) =
      (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))).comp
        (divisionDiscFrob G R s j) :=
  IsLocalization.Away.lift_comp (divisionFactorDisc G v w R j)
    (divisionDiscFrob_map_d_isUnit G R s j)

/-- Paper: Complete IV.2.1.2, (IV.2.1.2.1), p. 411. `f_{j+1}^* : P_j →+* P_{j+1}` is induced by
`φ_w : D_{w,R} →+* D_{w,R}`. -/
theorem puncturedDiscFrob_comp_toPuncturedDisc (s : LocalGround g v w) (j : ℕ) :
    (puncturedDiscFrob G R s j).comp (toPuncturedDisc G v w R j) =
      (toPuncturedDisc G v w R (j + 1)).comp (familyLocalFrobenius G s R) := by
  rw [toPuncturedDisc, ← RingHom.comp_assoc, puncturedDiscFrob_comp_algebraMap,
    RingHom.comp_assoc, divisionDiscFrob_comp_toDivisionDisc, ← RingHom.comp_assoc]
  rfl

end DiscTransitions

end Masullo.PartIV.Shtukas
