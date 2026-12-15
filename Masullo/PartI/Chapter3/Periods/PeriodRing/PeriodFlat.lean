module

public import Masullo.PartI.Chapter3.Periods.PeriodRing
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodFlat.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.QuotientMap
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.2.1, p. 24 (`thm:s2-period`, lines 1517–1532),
and Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7933–7947).
Flatness of the actual coefficient map. Its extension to the p-completion
is faithfully flat. Modulo p we use the order of a series over the residue
field, then lift flatness by the principal adic criterion. Properness of
`(p, μ)` is also used in ADII v1, Theorem 9.2.2, p. 25 (`thm:s2-betti`,
lines 1589–1593) and Complete, Theorem I.3.5.3.2, p. 103
(`1:thm:s2-betti`, lines 8045–8050). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

section Flatness

open scoped Pointwise

/-- Identify the module quotient in the adic criterion with the ring quotient,
including its scalar action by the quotient of the base. -/
private theorem flat_quotSMulTop {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (r : R)
    (hf : Module.Flat (R ⧸ Ideal.span {r}) (B ⧸ (Ideal.span {r}).map (algebraMap R B))) :
    Module.Flat (R ⧸ Ideal.span {r}) (QuotSMulTop r B) := by
  let J := (Ideal.span {r}).map (algebraMap R B)
  have he : r • (⊤ : Submodule R B) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul r ⊤).symm.trans (Ideal.smul_top_eq_map _)
  apply Module.Flat.of_linearEquiv (M := B ⧸ J)
  apply LinearEquiv.extendScalarsOfSurjective (R := R) (S := R ⧸ Ideal.span {r})
    Ideal.Quotient.mk_surjective
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

/-- Use the principal adic criterion with the actual ring map on the special fibre. -/
private theorem flat_of_flat_reduction {R B : Type*} [CommRing R] [CommRing B]
    [IsNoetherianRing R] (p : ℕ) (f : R →+* B) [IsAdicComplete (Ideal.span {(p : B)}) B]
    (hreg : IsSMulRegular B (p : B)) {J : Ideal B} (hJ : (Ideal.span {(p : R)}).map f = J)
    (hf : (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.le)).Flat) : f.Flat := by
  subst J
  let : Algebra R B := f.toAlgebra
  have : IsAdicComplete (Ideal.span {(p : R)}) B :=
    (IsAdicComplete.span_natCast_iff (S := B) p).mpr inferInstance
  have hr : IsSMulRegular B (p : R) := by
    rw [← isSMulRegular_algebraMap_iff B, map_natCast]
    exact hreg
  have : Module.Flat (R ⧸ Ideal.span {(p : R)}) (QuotSMulTop (p : R) B) :=
    flat_quotSMulTop _ (RingHom.flat_algebraMap_iff.mp hf)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem injective_of_X_ne_zero {k B : Type*} [Field k] [CommRing B] [IsDomain B]
    (g : PowerSeries k →+* B) (hX : g PowerSeries.X ≠ 0) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hn
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := f), map_mul, map_pow] at hf
  exact mul_ne_zero (pow_ne_zero _ hX)
    ((PowerSeries.isUnit_divided_by_X_pow_order hn).map g).ne_zero hf

private theorem flat_on_quotient {R B : Type*} [CommRing R] [CommRing B] {f : R →+* B}
    (hf : f.Flat) {I : Ideal R} {J : Ideal B} (he : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp he.le)).Flat := by
  subst J
  exact RingHom.flat_quotientMap f hf I

end Flatness

open scoped NormedField Valued

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p)

local notation "Tilt" => PreTilt (valuationRing C) p
local notation "Ainf" => WittVector p Tilt
local notation "Shp" => AdicCompletion (Ideal.span {(p : Sh)}) Sh
local notation "Dp" => PowerSeries ℤ_[p]

/-! ### Extension of the integral coefficient map -/

/-- The p-adic extension of the given map on the Taylor base. -/
def periodBasePadic (hε : IsRootSystem p C ε) : Shp →+* Ainf :=
  AdicCompletion.liftOfComplete (J := Ideal.span {(p : Ainf)}) (periodBase p C ε hε)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

/-- The extension agrees with `periodBase` on all of `Ŝ`. -/
theorem periodBasePadic_comp (hε : IsRootSystem p C ε) :
    (periodBasePadic p C ε hε).comp (algebraMap Sh Shp) = periodBase p C ε hε := by
  refine RingHom.ext fun x => ?_
  rw [periodBasePadic, RingHom.comp_apply, AdicCompletion.liftOfComplete_algebraMap]

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The coefficient map from `D_p = ℤ_p[[h]]`. -/
def periodBaseDp (hε : IsRootSystem p C ε) : Dp →+* Ainf :=
  (periodBasePadic p C ε hε).comp (periodTaylorPadicEquiv p).symm.toRingHom

/-- Restriction along coefficient extension recovers the actual period homomorphism. -/
theorem periodBaseDp_taylor (hε : IsRootSystem p C ε) (s : Sh) :
    periodBaseDp p C ε hε (PowerSeries.map (Int.castRingHom ℤ_[p]) (periodTaylorEquiv s)) =
      periodBase p C ε hε s := by
  rw [← periodTaylorPadicEquiv_algebraMap, periodBaseDp, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  exact RingHom.congr_fun (periodBasePadic_comp p C ε hε) s

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The variable of `D_p` is sent to `μ`. -/
theorem periodBaseDp_X (hε : IsRootSystem p C ε) :
    periodBaseDp p C ε hε PowerSeries.X = mu p C ε := by
  simpa only [periodTaylorEquiv_h, PowerSeries.map_X, periodBase_h] using
    periodBaseDp_taylor p C ε hε (algebraMap S Sh h)

/-- The image of the variable characterizes the completed map, without an
additional continuity hypothesis. First restrict to `Ŝ`, then use p-adic density. -/
theorem periodBaseDp_unique (hε : IsRootSystem p C ε) (f : Dp →+* Ainf)
    (hf : f PowerSeries.X = mu p C ε) : f = periodBaseDp p C ε hε := by
  let g := f.comp (periodTaylorPadicEquiv p).toRingHom
  let u := g.comp (algebraMap Sh Shp)
  have hu : u (algebraMap S Sh h) = mu p C ε := by
    change f (periodTaylorPadicEquiv p (algebraMap Sh Shp (algebraMap S Sh h))) = _
    rw [periodTaylorPadicEquiv_h, hf]
  have hu' : u = periodBase p C ε hε := by
    refine (exists_periodBase p C ε hε).unique ⟨?_, fun n => ?_⟩ (periodBase_spec p C ε hε)
    · have hh : algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 :=
        (map_sub (algebraMap S Sh) Polynomial.X 1).trans (by rw [map_one])
      rw [hh, map_sub, map_one, mu] at hu
      exact (sub_eq_iff_eq_add.mp hu).trans (sub_add_cancel _ _)
    · rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, hu]
  have hg : g = periodBasePadic p C ε hε := by
    have hcont (v : Shp →+* Ainf) : (Ideal.span {(p : Sh)}).map (algebraMap Sh Shp) ≤
        (Ideal.span {(p : Ainf)}).comap v := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast, ← Ideal.map_le_iff_le_comap,
        Ideal.map_span, Set.image_singleton, map_natCast]
    exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton (p : Sh)) (hcont _) (hcont _)
      (hu'.trans (periodBasePadic_comp p C ε hε).symm)
  rw [periodBaseDp, ← hg]
  refine RingHom.ext fun x => ?_
  exact congrArg f ((periodTaylorPadicEquiv p).apply_symm_apply x).symm

/-! ### Special fibre -/

private theorem periodBaseDp_map_p (hε : IsRootSystem p C ε) :
    (Ideal.span {(p : Dp)}).map (periodBaseDp p C ε hε) = Ideal.span {(p : Ainf)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- The reduction of the period map in the coordinates `D_p/p = 𝔽_p[[h]]`
and `A_inf/p = 𝒪^♭`. -/
def periodBaseModP (hε : IsRootSystem p C ε) : PowerSeries (ZMod p) →+* Tilt :=
  WittVector.quotientPEquiv.toRingHom.comp
    ((Ideal.quotientMap (Ideal.span {(p : Ainf)}) (periodBaseDp p C ε hε)
      (Ideal.map_le_iff_le_comap.mp (periodBaseDp_map_p p C ε hε).le)).comp
        (periodTaylorModPEquiv p).symm.toRingHom)

/-- On any lift of the coefficients the result is the zeroth Witt coordinate. -/
theorem periodBaseModP_map (hε : IsRootSystem p C ε) (f : Dp) :
    periodBaseModP p C ε hε (PowerSeries.map PadicInt.toZMod f) =
      WittVector.constantCoeff (periodBaseDp p C ε hε f) := by
  rw [← periodTaylorModPEquiv_mk, periodBaseModP]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, Ideal.quotientMap_mk]
  exact WittVector.quotientPEquiv_mk _

/-- Reduction of `h ↦ [ε] - 1` gives `h ↦ ε - 1`. -/
theorem periodBaseModP_X (hε : IsRootSystem p C ε) :
    periodBaseModP p C ε hε PowerSeries.X = ε - 1 := by
  simpa only [PowerSeries.map_X, periodBaseDp_X, mu, map_sub, map_one,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] using
      periodBaseModP_map p C ε hε PowerSeries.X

private theorem period_tilt_domain : IsDomain Tilt := by
  have hv : (NormedField.valuation (K := C)).Integers (valuationRing C) :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  exact PreTilt.isDomain C _ _ hv p

/-- The root system has `ε ≠ 1`. Thus a power of `h` times a unit has
nonzero image in the tilt. -/
theorem periodBaseModP_injective (hε : IsRootSystem p C ε) :
    Function.Injective (periodBaseModP p C ε hε) := by
  have := period_tilt_domain p C
  apply injective_of_X_ne_zero
  rw [periodBaseModP_X, sub_ne_zero]
  exact fun he => hε.2 (by rw [he, map_one, map_one])

/-- The tilt has no torsion for the induced action of `𝔽_p[[h]]`. -/
theorem periodBaseModP_torsionFree (hε : IsRootSystem p C ε) :
    letI : Algebra (PowerSeries (ZMod p)) Tilt := (periodBaseModP p C ε hε).toAlgebra
    Module.IsTorsionFree (PowerSeries (ZMod p)) Tilt := by
  let : Algebra (PowerSeries (ZMod p)) Tilt := (periodBaseModP p C ε hε).toAlgebra
  have := period_tilt_domain p C
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr (periodBaseModP_injective p C ε hε)

/-- The special fibre is flat since the source is a discrete valuation ring. -/
theorem periodBaseModP_flat (hε : IsRootSystem p C ε) :
    (periodBaseModP p C ε hε).Flat := by
  let : Algebra (PowerSeries (ZMod p)) Tilt := (periodBaseModP p C ε hε).toAlgebra
  have : Module.IsTorsionFree (PowerSeries (ZMod p)) Tilt := periodBaseModP_torsionFree p C ε hε
  exact Module.Flat.of_isBezout

/-! ### Lifting and restriction -/

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. Flatness over the p-completed Taylor base.
The Witt ring is p-complete and p-torsion-free, so the principal adic criterion
lifts flatness of the special fibre without a finiteness assumption on the target. -/
theorem periodBaseDp_flat (hε : IsRootSystem p C ε) : (periodBaseDp p C ε hε).Flat := by
  have hr : IsSMulRegular Ainf (p : Ainf) := by
    have := period_tilt_domain p C
    exact (IsRegular.of_ne_zero (WittVector.p_ne_zero p _)).isSMulRegular
  apply flat_of_flat_reduction p _ hr (periodBaseDp_map_p p C ε hε)
  have hf := periodBaseModP_flat p C ε hε
  rw [periodBaseModP,
    RingHom.Flat.comp_iff_of_bijective_left (RingEquiv.bijective _),
    RingHom.Flat.comp_iff_of_bijective_right (RingEquiv.bijective _)] at hf
  exact hf

/-- The image of the closed point ideal of `D_p` is precisely `(p, μ)`. -/
theorem periodBaseDp_map_maximalIdeal (hε : IsRootSystem p C ε) :
    (IsLocalRing.maximalIdeal Dp).map (periodBaseDp p C ε hε) =
      Ideal.span {(p : Ainf), mu p C ε} := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p,
    map_natCast, Ideal.map_span, Set.image_pair, map_natCast, periodBaseDp_X]

/-- Paper: Complete Theorem I.3.5.3.2 (proof), p. 103. The extended closed point ideal
is proper because it lies in the proper ideal `(p, ξ)`. -/
theorem period_span_p_mu_ne_top (hε : IsRootSystem p C ε) :
    Ideal.span {(p : Ainf), mu p C ε} ≠ ⊤ := by
  have hJ := periodIdeal_ne_top p C ε hε (le_refl 1) (le_refl 1)
  rw [periodIdeal, pow_one, pow_one] at hJ
  exact ne_top_of_le_ne_top hJ (topologies_agree p C ε hε).1

/-- Paper: Complete Theorem I.3.5.3.2 (proof), p. 103. The map from `D_p` is faithfully flat. -/
theorem periodBaseDp_faithfullyFlat (hε : IsRootSystem p C ε) :
    (periodBaseDp p C ε hε).FaithfullyFlat := by
  let f := periodBaseDp p C ε hε
  let : Algebra Dp Ainf := f.toAlgebra
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal Dp Ainf).mpr
    ⟨periodBaseDp_flat p C ε hε, fun I hI => ?_⟩
  rw [ne_eq, Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff]
  change I.map (periodBaseDp p C ε hε) ≠ ⊤
  apply ne_top_of_le_ne_top (period_span_p_mu_ne_top p C ε hε)
  rw [← periodBaseDp_map_maximalIdeal p C ε hε]
  exact Ideal.map_mono (IsLocalRing.le_maximalIdeal hI)

/-- Transport from `D_p` back to the p-adic completion of `Ŝ`. -/
theorem periodBaseDp_comp (hε : IsRootSystem p C ε) :
    (periodBaseDp p C ε hε).comp (periodTaylorPadicEquiv p).toRingHom =
      periodBasePadic p C ε hε := by
  refine RingHom.ext fun x => ?_
  exact congrArg (periodBasePadic p C ε hε) ((periodTaylorPadicEquiv p).symm_apply_apply x)

/-- Flatness of the extension to the ordinary p-completion itself. -/
theorem periodBasePadic_flat (hε : IsRootSystem p C ε) :
    (periodBasePadic p C ε hε).Flat := by
  rw [← periodBaseDp_comp]
  exact RingHom.Flat.comp (.of_bijective (periodTaylorPadicEquiv p).bijective)
    (periodBaseDp_flat p C ε hε)

/-- The p-adic lift of the given Taylor coefficient map is faithfully flat. -/
theorem periodBasePadic_faithfullyFlat (hε : IsRootSystem p C ε) :
    (periodBasePadic p C ε hε).FaithfullyFlat := by
  rw [← periodBaseDp_comp]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (.of_bijective (periodTaylorPadicEquiv p).bijective) (periodBaseDp_faithfullyFlat p C ε hε)

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The coefficient map from `Ŝ`
is flat. It factors through the flat p-completion of the noetherian Taylor base. -/
theorem periodBase_flat (hε : IsRootSystem p C ε) : (periodBase p C ε hε).Flat := by
  have : IsNoetherianRing Sh :=
    isNoetherianRing_of_ringEquiv (PowerSeries ℤ) periodTaylorEquiv.symm
  rw [← periodBasePadic_comp]
  exact RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian _))
    (periodBasePadic_flat p C ε hε)

/-! ### Parameters and finite reductions -/

/-- The flat coefficient change carries the regular sequence `p, h` to
the regular sequence `p, μ`. -/
theorem period_mu_regular (hε : IsRootSystem p C ε) :
    RingTheory.Sequence.IsRegular Ainf [(p : Ainf), mu p C ε] := by
  let : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
  have : Module.Flat Sh Ainf := periodBase_flat p C ε hε
  have he : algebraMap Sh Ainf = periodBase p C ε hε := rfl
  constructor
  · simpa only [List.map_cons, List.map_nil, he, map_natCast, periodBase_h] using
      (periodTaylor_regular p).toIsWeaklyRegular.of_flat («S» := Ainf)
  · rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton,
      ← Ideal.span_insert]
    exact Ne.symm (period_span_p_mu_ne_top p C ε hε)

/-- At two independent precisions the extension of `(p^k, h^m)` is `(p^k, μ^m)`. -/
theorem periodBase_map_powers (hε : IsRootSystem p C ε) (k m : ℕ) :
    (Ideal.span {(p : Sh) ^ k, algebraMap S Sh h ^ m}).map (periodBase p C ε hε) =
      Ideal.span {(p : Ainf) ^ k, mu p C ε ^ m} := by
  rw [Ideal.map_span, Set.image_pair, map_pow, map_natCast, map_pow, periodBase_h]

/-- Flatness on the corresponding finite quotients. The target here uses powers of
`μ`, since this is the image of the Taylor variable. -/
theorem periodBase_flat_powers (hε : IsRootSystem p C ε) (k m : ℕ) :
    (Ideal.quotientMap (I := Ideal.span {(p : Sh) ^ k, algebraMap S Sh h ^ m})
      (Ideal.span {(p : Ainf) ^ k, mu p C ε ^ m}) (periodBase p C ε hε)
      (Ideal.map_le_iff_le_comap.mp (periodBase_map_powers p C ε hε k m).le)).Flat :=
  flat_on_quotient (periodBase_flat p C ε hε) (periodBase_map_powers p C ε hε k m)

end Masullo.ADII.Scholze
