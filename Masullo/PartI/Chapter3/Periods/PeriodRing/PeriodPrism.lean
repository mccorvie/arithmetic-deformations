module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodPrism.Taylor
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodPrism.QPD
import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.WittVector.Compare
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Jacobson
import TauCeti.RingTheory.Prismatic.Rigidity

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.2.1, p. 24 (`thm:s2-period`, lines 1517–1537).
Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7933–7953).

The map from the q-de Rham prism evaluates h at μ. On integral Taylor
coefficients it is exactly `periodBase`. The source prism ideal becomes
`(φ(ξ))`, while the ideal of equations defining the quotient base is `(ξ)`.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open TauCeti
open scoped TensorProduct

attribute [local instance] periodDeltaRing

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p)

local notation "Tilt" => PreTilt (valuationRing C) p
local notation "Ainf" => WittVector p Tilt
local notation "Φ" => WittVector.frobeniusEquiv p Tilt
local notation "θ" => WittVector.fontaineTheta (valuationRing C) p
local notation "Dp" => PowerSeries ℤ_[p]
local notation "qₚ" => (1 + PowerSeries.X : Dp)
local notation "uε" => WittVector.teichmuller p ε
local notation "ξ(" e ")" => xi p C ε e
local notation "J(" e ")" => Ideal.span ({(p : Ainf), ξ(e)} : Set Ainf)

section Evaluation

private theorem period_mu_mem (hε : IsRootSystem p C ε) : mu p C ε ∈ J(hε) :=
  (topologies_agree p C ε hε).1 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The homomorphism `D_p → A_inf`
evaluating the Taylor variable at μ, with constants from `W(𝔽_p)`. -/
def periodPadicBase (hε : IsRootSystem p C ε) : Dp →+* Ainf :=
  letI := period_isAdicComplete p C ε hε
  PowerSeries.adicEval₂Hom
    ((WittVector.map (ZMod.castHom (dvd_refl p) Tilt)).comp (WittVector.fromPadicInt p))
    J(hε) (period_mu_mem p C ε hε)

/-- The power series parameter specializes to μ. -/
theorem periodPadicBase_X (hε : IsRootSystem p C ε) :
    periodPadicBase p C ε hε PowerSeries.X = mu p C ε := by
  have := period_isAdicComplete p C ε hε
  exact PowerSeries.adicEval₂Hom_X _ _ _

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The parameter q specializes to `[ε]`. -/
theorem periodPadicBase_q (hε : IsRootSystem p C ε) :
    periodPadicBase p C ε hε qₚ = uε := by
  rw [map_add, map_one, periodPadicBase_X, mu, add_sub_cancel]

/-- The p-adic coefficient map restricts to the previously constructed
`periodBase` on the entire integral Taylor ring. -/
theorem periodPadicBase_comp_toPadicTaylor (hε : IsRootSystem p C ε) :
    (periodPadicBase p C ε hε).comp (toPadicTaylor p) = periodBase p C ε hε := by
  refine (exists_periodBase p C ε hε).unique ⟨?_, fun n => ?_⟩ (periodBase_spec p C ε hε)
  · rw [RingHom.comp_apply, toPadicTaylor_q, periodPadicBase_q]
  · rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, RingHom.comp_apply,
      toPadicTaylor_h, periodPadicBase_X]

/-- A homomorphism from `D_p` to the period ring is determined by the specified
image of q. Its restriction to the p-adic integers is automatic by p-adic separation. -/
theorem periodPadicBase_unique (hε : IsRootSystem p C ε) (f : Dp →+* Ainf)
    (hf : f qₚ = uε) : f = periodPadicBase p C ε hε := by
  have := period_isAdicComplete p C ε hε
  have hx := hf.trans (periodPadicBase_q p C ε hε).symm
  rw [map_add, map_one, map_add, map_one, add_right_inj] at hx
  apply PowerSeries.ringHom_ext_of_mem (I := J(hε)) (PadicInt.ringHom_eq_of_isHausdorff _ _) hx
  rw [hx, periodPadicBase_X]
  exact period_mu_mem p C ε hε

/-- The completed coefficient map on the q-integer agrees with `periodBase_qInt`. -/
theorem periodPadicBase_qInteger (hε : IsRootSystem p C ε) :
    periodPadicBase p C ε hε (QCrys.qInteger qₚ p) = Φ ξ(hε) := by
  rw [← toPadicTaylor_qInt, ← RingHom.comp_apply, periodPadicBase_comp_toPadicTaylor,
    periodBase_qInt]

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The power series
coefficient map takes the base ideal into the ideal of equations. -/
theorem periodPadicBase_map_X_le (hε : IsRootSystem p C ε) :
    Ideal.map (periodPadicBase p C ε hε) (Ideal.span {PowerSeries.X}) ≤
      (periodPrism p C ε hε).ideal := by
  rw [periodPrism_ideal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
    periodPadicBase_X]
  exact mu_mem_span_xi p C ε hε

end Evaluation

section Frobenius

/-- The completed coefficient homomorphism intertwines the q-de Rham
Frobenius and Witt Frobenius on every power series. -/
theorem periodPadicBase_frobenius (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    (periodPadicBase p C ε hε).comp (DeltaRing.frobenius p Dp) =
      (DeltaRing.frobenius p Ainf).comp (periodPadicBase p C ε hε) := by
  let := DeltaRing.qDeRham p
  have := period_isAdicComplete p C ε hε
  let f := (periodPadicBase p C ε hε).comp (DeltaRing.frobenius p Dp)
  let g := (DeltaRing.frobenius p Ainf).comp (periodPadicBase p C ε hε)
  have hf : f qₚ = uε ^ p := by
    rw [RingHom.comp_apply, DeltaRing.frobenius_one_add_X_qDeRham, map_pow, periodPadicBase_q]
  have hg : g qₚ = uε ^ p := by
    rw [RingHom.comp_apply, periodPadicBase_q, period_frobenius_teichmuller]
  have hX := hf.trans hg.symm
  rw [map_add, map_add, map_one, map_one, add_right_inj] at hX
  refine PowerSeries.ringHom_ext_of_mem (I := J(hε))
    (PadicInt.ringHom_eq_of_isHausdorff _ _) hX ?_
  have hmem : uε - 1 ∈ J(hε) := period_mu_mem p C ε hε
  rw [map_add, map_one, add_comm, ← eq_sub_iff_add_eq] at hf
  rw [hf]
  exact Ideal.mem_of_dvd _ (by
    simpa only [one_pow] using sub_dvd_pow_sub_pow uε 1 p) hmem

/-- The completed coefficient map is a morphism of δ-rings. -/
theorem periodPadicBase_isDeltaMap (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    DeltaRing.IsDeltaMap p (periodPadicBase p C ε hε) := by
  let := DeltaRing.qDeRham p
  exact (DeltaRing.isDeltaMap_iff_comp_frobenius (period_p_regular p C) _).mpr
    (periodPadicBase_frobenius p C ε hε)

/-- The integral Taylor map of `Sec9c` is a morphism of δ-rings. -/
theorem periodBase_isDeltaMap (hε : IsRootSystem p C ε) :
    letI := taylorDeltaRing p
    DeltaRing.IsDeltaMap p (periodBase p C ε hε) := by
  let := taylorDeltaRing p
  let := DeltaRing.qDeRham p
  rw [← periodPadicBase_comp_toPadicTaylor]
  exact (periodPadicBase_isDeltaMap p C ε hε).comp (toPadicTaylor_isDeltaMap p)

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The actual Taylor coefficient map
intertwines the substitution of Proposition 9.1.2 and Witt Frobenius. -/
theorem periodBase_qPow (hε : IsRootSystem p C ε) :
    (periodBase p C ε hε).comp (qPow p) = (Φ).toRingHom.comp (periodBase p C ε hε) := by
  let := taylorDeltaRing p
  have hf := (periodBase_isDeltaMap p C ε hε).comp_frobenius
  rw [taylor_frobenius, period_frobenius] at hf
  exact hf

end Frobenius

section PrismMap

/-- The period coefficient map preserves the chosen prism generators exactly. -/
theorem periodPadicBase_map_orientation (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    periodPadicBase p C ε hε (Prism.Orientation.qDeRham p).gen =
      (periodFrobeniusPrism_orientation p C ε hε).gen := by
  let := DeltaRing.qDeRham p
  rw [Prism.Orientation.qDeRham_gen, periodFrobeniusPrism_orientation_gen,
    periodPadicBase_qInteger]

/-- The q-de Rham prism ideal extends to the twisted period ideal. Together
with `periodPadicBase_isDeltaMap` this is the prism morphism over `q ↦ [ε]`. -/
theorem periodPadicBase_map_ideal (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    (Prism.qDeRham p).ideal.map (periodPadicBase p C ε hε) =
      (periodFrobeniusPrism p C ε hε).ideal := by
  let := DeltaRing.qDeRham p
  rw [Prism.qDeRham_ideal, Ideal.map_span, Set.image_singleton, periodPadicBase_qInteger,
    periodFrobeniusPrism_ideal]

/-- Rigidity forces the receiving prism structure on the Witt δ-ring
for any map of prisms with the indicated image of q. -/
theorem periodPadicBase_target_unique (hε : IsRootSystem p C ε) (P : Prism p Ainf)
    (f : Dp →+* Ainf) (hf : f qₚ = uε) :
    letI := DeltaRing.qDeRham p
    (Prism.qDeRham p).ideal.map f ≤ P.ideal → P = periodFrobeniusPrism p C ε hε := by
  let := DeltaRing.qDeRham p
  intro hmap
  rw [periodPadicBase_unique p C ε hε f hf, periodPadicBase_map_ideal] at hmap
  exact (Prism.eq_of_ideal_le hmap).symm

/-- For this coefficient homomorphism the Fontaine ideal cannot be used
as the target prism ideal. -/
theorem periodPadicBase_map_ideal_not_le (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    ¬ (Prism.qDeRham p).ideal.map (periodPadicBase p C ε hε) ≤
      (periodPrism p C ε hε).ideal := by
  let := DeltaRing.qDeRham p
  rw [periodPadicBase_map_ideal, periodFrobeniusPrism_ideal, periodPrism_ideal,
    Ideal.span_singleton_le_iff_mem]
  exact frobenius_xi_notMem_span_xi p C ε hε

/-- Extension of the q-de Rham prism ideal along the period δ-map gives
the twisted prism ideal as an invertible module. -/
def periodTensorIdealEquiv (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    letI := (periodPadicBase p C ε hε).toAlgebra
    Ainf ⊗[Dp] (Prism.qDeRham p).ideal ≃ₗ[Ainf] (periodFrobeniusPrism p C ε hε).ideal :=
  letI := DeltaRing.qDeRham p
  letI := (periodPadicBase p C ε hε).toAlgebra
  Prism.tensorIdealEquiv (Prism.qDeRham p) (periodFrobeniusPrism p C ε hε)
    (periodPadicBase_map_ideal p C ε hε).le (periodPadicBase_isDeltaMap p C ε hε)

/-- The isomorphism on extended prism ideals sends a pure tensor to the
product of its first factor and the image of its second factor. -/
theorem periodTensorIdealEquiv_tmul (hε : IsRootSystem p C ε) (a : Ainf) :
    letI := DeltaRing.qDeRham p
    letI := (periodPadicBase p C ε hε).toAlgebra
    ∀ x : (Prism.qDeRham p).ideal,
      (periodTensorIdealEquiv p C ε hε (a ⊗ₜ[Dp] x) : Ainf) = a * periodPadicBase p C ε hε x := by
  let := DeltaRing.qDeRham p
  let := (periodPadicBase p C ε hε).toAlgebra
  intro x
  rw [periodTensorIdealEquiv, Prism.tensorIdealEquiv_apply, LinearMap.liftBaseChange_tmul]
  rfl

/-- On q the quotient by ξ is the specialization to 1. -/
theorem periodPadicBase_quotient_q (hε : IsRootSystem p C ε) :
    periodPrism_quotient p C ε hε (Ideal.Quotient.mk _ (periodPadicBase p C ε hε qₚ)) = 1 := by
  rw [periodPrism_quotient_mk, periodPadicBase_q, WittVector.fontaineTheta_teichmuller, hε.1]

/-- On q the quotient by φ(ξ) gives the first nontrivial root of unity. -/
theorem periodPadicBase_twisted_quotient_q (hε : IsRootSystem p C ε) :
    periodFrobeniusPrism_quotient p C ε hε
        (Ideal.Quotient.mk _ (periodPadicBase p C ε hε qₚ)) =
      PreTilt.untilt ((frobeniusEquiv Tilt p).symm ε) := by
  have hroot : (Φ).symm uε =
      WittVector.teichmuller p ((frobeniusEquiv Tilt p).symm ε) := by
    rw [RingEquiv.symm_apply_eq, WittVector.frobeniusEquiv_apply,
      WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
    exact congrArg (WittVector.teichmuller p) ((frobeniusEquiv Tilt p).apply_symm_apply ε).symm
  rw [periodFrobeniusPrism_quotient_mk, periodPadicBase_q, hroot,
    WittVector.fontaineTheta_teichmuller]

end PrismMap

section Completion

/-- On the p-adic completion of Ŝ the coefficient map is a δ-map extending
the original Taylor coefficient homomorphism. -/
theorem periodPadicBase_on_p_completion (hε : IsRootSystem p C ε) :
    let I := Ideal.span {(p : Sh)}
    letI := taylorDeltaRing p
    letI := DeltaRing.adicCompletion (show (p : Sh) ∈ I from Ideal.mem_span_singleton_self _)
    let f := (periodPadicBase p C ε hε).comp (padicTaylorEquiv p).toRingHom
    DeltaRing.IsDeltaMap p f ∧ f.comp (algebraMap Sh _) = periodBase p C ε hε := by
  let := DeltaRing.qDeRham p
  let := taylorDeltaRing p
  let := DeltaRing.adicCompletion (Ideal.mem_span_singleton_self (p : Sh))
  refine ⟨(periodPadicBase_isDeltaMap p C ε hε).comp (padicTaylorEquiv_isDeltaMap p), ?_⟩
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    padicTaylorEquiv_algebraMap]
  exact RingHom.congr_fun (periodPadicBase_comp_toPadicTaylor p C ε hε) x

/-- The same extension property for the (p,h)-adic coefficients used in §9.1. -/
theorem periodPadicBase_on_ph_completion (hε : IsRootSystem p C ε) :
    let I := Ideal.span {(p : Sh), algebraMap S Sh h}
    letI := taylorDeltaRing p
    letI := DeltaRing.adicCompletion (show (p : Sh) ∈ I from Ideal.subset_span (Set.mem_insert _ _))
    let f := (periodPadicBase p C ε hε).comp (phTaylorEquiv p).toRingHom
    DeltaRing.IsDeltaMap p f ∧ f.comp (algebraMap Sh _) = periodBase p C ε hε := by
  let := DeltaRing.qDeRham p
  let := taylorDeltaRing p
  let := DeltaRing.adicCompletion (show (p : Sh) ∈ Ideal.span {(p : Sh), algebraMap S Sh h} from
    Ideal.subset_span (Set.mem_insert _ _))
  refine ⟨(periodPadicBase_isDeltaMap p C ε hε).comp (phTaylorEquiv_isDeltaMap p), ?_⟩
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    phTaylorEquiv_algebraMap]
  exact RingHom.congr_fun (periodPadicBase_comp_toPadicTaylor p C ε hε) x

/-- Reduction modulo ξ specializes the whole coefficient ring at h = 0,
using the given embedding of the p-adic integers into C. -/
theorem fontaineTheta_periodPadicBase (hε : IsRootSystem p C ε) (x : Dp) :
    (θ (periodPadicBase p C ε hε x) : C) =
      algebraMap ℚ_[p] C (PowerSeries.constantCoeff x : ℤ_[p]) := by
  let a : ℤ_[p] →+* valuationRing C :=
    ((algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom).codRestrict (valuationRing C)
      (fun z => PadicInt.norm_algebraMap_le_one z)
  have h0 : (θ).comp (periodPadicBase p C ε hε) PowerSeries.X = 0 := by
    rw [RingHom.comp_apply, periodPadicBase_X, mu, map_sub,
      WittVector.fontaineTheta_teichmuller, hε.1, map_one, sub_self]
  have he : (θ).comp (periodPadicBase p C ε hε) = a.comp PowerSeries.constantCoeff := by
    apply PowerSeries.ringHom_ext_of_mem (I := Ideal.span {(p : valuationRing C)})
      (PadicInt.ringHom_eq_of_isHausdorff _ _)
    · rw [h0, RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]
    · rw [h0]
      exact Ideal.zero_mem _
  exact congrArg Subtype.val (RingHom.congr_fun he x)

end Completion

section DividedPowers

/-- On the Frobenius divisibility ideal the q-divided power operation commutes
with extension of coefficients. Regularity gives uniqueness of the quotient. -/
theorem periodPadicBase_gamma (hε : IsRootSystem p C ε) (x : Dp) :
    letI := DeltaRing.qDeRham p
    x ∈ QCrys.frobeniusPreimageIdeal p qₚ →
      periodPadicBase p C ε hε (QCrys.gamma p qₚ x) =
        QCrys.gamma p uε (periodPadicBase p C ε hε x) := by
  let := DeltaRing.qDeRham p
  intro hx
  have hd := periodPadicBase_isDeltaMap p C ε hε
  symm
  apply QCrys.gamma_eq_of_mul_eq (period_qInteger_regular p C ε hε)
  have hmul := congrArg (periodPadicBase p C ε hε) (QCrys.pAnalog_mul_gamma hx)
  rw [map_mul, QCrys.map_qInteger, periodPadicBase_q, map_add, hd.map_delta,
    hd.map_frobenius] at hmul
  exact hmul

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The target conditions of
`Setup.primeFactor_universal` on period coefficients. The closed ideal of
equations is the Fontaine ideal even though the prism map uses its twist. -/
theorem periodPadicBase_qPD (hε : IsRootSystem p C ε) :
    let q := periodPadicBase p C ε hε qₚ
    let K := (periodPrism p C ε hε).ideal
    let I := Ideal.span {(p : Ainf), q - 1}
    IsAdicComplete I Ainf ∧ (⨅ n : ℕ, K ⊔ I ^ n) = K ∧ IsRegular (QCrys.qInteger q p) ∧
      K ≤ QCrys.frobeniusPreimageIdeal p q ∧ (∀ x ∈ K, QCrys.gamma p q x ∈ K) := by
  rw [periodPadicBase_q, periodPrism_ideal]
  exact ⟨period_isAdicComplete_mu p C ε hε, periodPrism_closed p C ε hε,
    period_qInteger_regular p C ε hε, (period_frobeniusPreimageIdeal p C ε hε).ge,
    period_gamma_mem p C ε hε⟩

end DividedPowers

section Ideals

/-- The toric element `[ε]` is a unit, as the image of the unit `1 + h`. -/
theorem period_teichmuller_isUnit (hε : IsRootSystem p C ε) : IsUnit uε := by
  rw [← periodPadicBase_q p C ε hε]
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X,
    add_zero]
  exact isUnit_one

/-- Extension of the coefficient ideal of completion gives `(p,μ)`. -/
theorem periodPadicBase_map_completionIdeal (hε : IsRootSystem p C ε) :
    Ideal.map (periodPadicBase p C ε hε) (Ideal.span {(p : Dp), PowerSeries.X}) =
      Ideal.span {(p : Ainf), mu p C ε} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, periodPadicBase_X]

/-- The ideal of completion of the receiving prism is the rectangular ideal
at precision `(1,p)` of the period comparison. -/
theorem periodFrobeniusPrism_completionIdeal (hε : IsRootSystem p C ε) :
    Ideal.span {(p : Ainf)} ⊔ (periodFrobeniusPrism p C ε hε).ideal =
      periodIdeal p C ε hε 1 p := by
  have hf := DeltaRing.frobenius_apply (p := p) ξ(hε)
  rw [period_frobenius, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hf
  rw [periodFrobeniusPrism_ideal, ← Ideal.span_insert, hf, Ideal.span_pair_add_left_mul,
    periodIdeal, pow_one]

/-- The receiving prism induces the same topology as the Fontaine prism. -/
theorem periodFrobeniusPrism_topology (hε : IsRootSystem p C ε) :
    let I := Ideal.span {(p : Ainf)} ⊔ (periodFrobeniusPrism p C ε hε).ideal
    J(hε) ^ (1 + p) ≤ I ∧ I ≤ J(hε) := by
  rw [periodFrobeniusPrism_completionIdeal]
  simpa only [min_eq_left (Fact.out : p.Prime).one_le, pow_one] using
    periodIdeal_bounds p C ε hε 1 p

/-- The Fontaine ideal contracts to the ideal of the specialization at h = 0. -/
theorem periodPadicBase_comap_ideal (hε : IsRootSystem p C ε) :
    (periodPrism p C ε hε).ideal.comap (periodPadicBase p C ε hε) =
      Ideal.span {PowerSeries.X} := by
  ext x
  rw [Ideal.mem_comap, periodPrism_ideal, ← (fontaineTheta_ker p C ε hε).2, RingHom.mem_ker,
    ← Subring.coe_eq_zero_iff, fontaineTheta_periodPadicBase,
    map_eq_zero_iff _ (algebraMap ℚ_[p] C).injective, PadicInt.coe_eq_zero,
    Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

-- Modulo X the kernel is generated by the constant term p of the q-integer.
-- Cancel X in the domain and use Nakayama to lift this generation statement.
private theorem twisted_kernel {R : Type} [CommRing R] [IsDomain R] (g : Dp →+* R)
    (hX : g PowerSeries.X ≠ 0) (hd : g (QCrys.qInteger qₚ p) = 0) :
    RingHom.ker g = Ideal.span {QCrys.qInteger qₚ p} := by
  let d := QCrys.qInteger qₚ p
  have hJ : Ideal.span {(PowerSeries.X : Dp)} ≤ Ring.jacobson Dp := by
    rw [Ideal.span_singleton_le_iff_mem, PowerSeries.mem_jacobson_iff, PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson
    (IsNoetherian.noetherian (RingHom.ker g)) hJ ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hd))
  intro x hx
  have hx0 := RingHom.mem_ker.mp hx
  have hn : ¬ IsUnit (PowerSeries.constantCoeff x) := fun hu =>
    not_isUnit_zero (hx0 ▸ (PowerSeries.isUnit_iff_constantCoeff.mpr hu).map g)
  obtain ⟨a, ha⟩ := PadicInt.not_isUnit_iff_dvd.mp hn
  have hx' : (PowerSeries.X : Dp) ∣ x - d * PowerSeries.C a := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_mul, PowerSeries.constantCoeff_C, ha,
      show PowerSeries.constantCoeff d = (p : ℤ_[p]) from constantCoeff_qInteger_one_add_X p,
      sub_self]
  obtain ⟨y, hy⟩ := hx'
  have hy0 := congrArg g hy
  rw [map_sub, map_mul, hx0, show g d = 0 from hd, zero_mul, sub_self, map_mul] at hy0
  have hyK : y ∈ RingHom.ker g :=
    RingHom.mem_ker.mpr ((mul_eq_zero.mp hy0.symm).resolve_left hX)
  rw [sub_eq_iff_eq_add'.mp hy]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hyK)

/-- The twisted prism ideal contracts to precisely the q-de Rham prism ideal. -/
theorem periodPadicBase_comap_twisted_ideal (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    (periodFrobeniusPrism p C ε hε).ideal.comap (periodPadicBase p C ε hε) =
      (Prism.qDeRham p).ideal := by
  let := DeltaRing.qDeRham p
  rw [periodFrobeniusPrism_ker, RingHom.comap_ker, Prism.qDeRham_ideal]
  apply twisted_kernel p
  · have hq := periodPadicBase_twisted_quotient_q p C ε hε
    rw [periodFrobeniusPrism_quotient_mk] at hq
    intro h0
    apply hε.2
    rw [← hq, map_add, map_one, map_add, map_one, map_add, map_one]
    exact (congrArg (fun x : valuationRing C => 1 + x) h0).trans (add_zero _)
  · rw [RingHom.comp_apply, periodPadicBase_qInteger, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply, fontaineTheta_xi]

/-- On the q-de Rham base, the Frobenius divisibility ideal is exactly
`(h)`. It is the contraction of the q-PD ideal `(ξ)` of the period ring. -/
theorem periodPadicBase_frobeniusPreimageIdeal (hε : IsRootSystem p C ε) :
    letI := DeltaRing.qDeRham p
    QCrys.frobeniusPreimageIdeal p qₚ =
      (QCrys.frobeniusPreimageIdeal p uε).comap (periodPadicBase p C ε hε) ∧
    QCrys.frobeniusPreimageIdeal p qₚ = Ideal.span {PowerSeries.X} := by
  let := DeltaRing.qDeRham p
  have he : QCrys.frobeniusPreimageIdeal p qₚ =
      (QCrys.frobeniusPreimageIdeal p uε).comap (periodPadicBase p C ε hε) := by
    ext x
    rw [QCrys.mem_frobeniusPreimageIdeal, ← Ideal.mem_span_singleton,
      ← Prism.qDeRham_ideal, ← periodPadicBase_comap_twisted_ideal p C ε hε,
      Ideal.mem_comap, (periodPadicBase_isDeltaMap p C ε hε).map_frobenius,
      periodFrobeniusPrism_ideal, ← period_qInteger, Ideal.mem_span_singleton,
      Ideal.mem_comap, QCrys.mem_frobeniusPreimageIdeal]
  refine ⟨he, ?_⟩
  rw [he, period_frobeniusPreimageIdeal p C ε hε, ← periodPrism_ideal,
    periodPadicBase_comap_ideal]

end Ideals

end Masullo.ADII.Scholze
