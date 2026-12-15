module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients.Complete
public import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.Algebra.Ring.QInteger

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.2.1, p. 24 (`thm:s2-period`, lines 1517–1537).
Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7933–7953).

The two orientations on the same perfect δ-ring are related by Witt Frobenius.
Fontaine's map kills ξ, whereas the image of the q-integer is φ(ξ). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open TauCeti
open scoped NormedField Valued

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]

local notation "Tilt" => PreTilt (valuationRing C) p
local notation "Ainf" => WittVector p Tilt
local notation "Φ" => WittVector.frobeniusEquiv p Tilt
local notation "θ" => WittVector.fontaineTheta (valuationRing C) p

section Witt

private theorem periodTilt_domain : IsDomain Tilt := by
  have hv : (NormedField.valuation (K := C)).Integers (valuationRing C) :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  exact PreTilt.isDomain C _ _ hv p

/-- Multiplication by the prime is injective on the period ring. -/
theorem period_p_regular : IsRegular (p : Ainf) := by
  have := periodTilt_domain p C
  exact IsRegular.of_ne_zero (WittVector.p_ne_zero p _)

private theorem period_frobenius_lift : DeltaRing.IsFrobeniusLift p (Φ).toRingHom := by
  refine ⟨fun x => ?_⟩
  rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker,
    map_sub, map_pow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    WittVector.frobeniusEquiv_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.coeff_frobenius_charP, sub_self]

/-- The δ-ring on the period coefficients, obtained from Witt Frobenius. -/
@[instance_reducible] def periodDeltaRing : DeltaRing p Ainf :=
  DeltaRing.ofFrobeniusLift (period_p_regular p C) (Φ).toRingHom (period_frobenius_lift p C)

attribute [local instance] periodDeltaRing

/-- The Frobenius of the period δ-ring is exactly the automorphism used in `xi_spec`. -/
theorem period_frobenius : DeltaRing.frobenius p Ainf = (Φ).toRingHom :=
  DeltaRing.frobenius_ofFrobeniusLift _ _ (period_frobenius_lift p C)

/-- The period δ-ring is perfect. This is the perfection condition for both prisms. -/
theorem period_isPerfect : DeltaRing.IsPerfect p Ainf := by
  rw [DeltaRing.isPerfect_iff, period_frobenius]
  exact (Φ).bijective

/-- Teichmüller lifts are toric for Witt Frobenius. -/
theorem period_frobenius_teichmuller (ε : Tilt) :
    DeltaRing.frobenius p Ainf (WittVector.teichmuller p ε) =
      WittVector.teichmuller p ε ^ p := by
  rw [period_frobenius, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
    WittVector.map_teichmuller, frobenius_def, map_pow]

/-- In particular `δ([ε]) = 0`. -/
theorem period_delta_teichmuller (ε : Tilt) :
    DeltaRing.delta p (WittVector.teichmuller p ε) = 0 := by
  rw [← (period_p_regular p C).left.mul_left_eq_zero_iff,
    ← DeltaRing.frobenius_sub_pow, period_frobenius_teichmuller, sub_self]

end Witt

attribute [local instance] periodDeltaRing

variable [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p)

local notation "ξ(" e ")" => xi p C ε e

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The q-integer of the Teichmüller
lift is the Frobenius of ξ, in TauCeti's q-integer notation. -/
theorem period_qInteger (hε : IsRootSystem p C ε) :
    QCrys.qInteger (WittVector.teichmuller p ε) p = Φ ξ(hε) := by
  rw [← periodBase_qInt, QCrys.qInteger_eq_sum, qInt_eq_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_pow, map_pow, (periodBase_spec p C ε hε).1]

/-- Fontaine's map takes the denominator to `p`, while it kills ξ. -/
theorem fontaineTheta_frobenius_xi (hε : IsRootSystem p C ε) :
    θ (Φ ξ(hε)) = p := by
  rw [← period_qInteger, QCrys.map_qInteger, WittVector.fontaineTheta_teichmuller,
    hε.1, QCrys.qInteger_one_left]

/-- The two orientations give distinct ideals, even before completing. -/
theorem frobenius_xi_notMem_span_xi (hε : IsRootSystem p C ε) :
    Φ ξ(hε) ∉ Ideal.span {ξ(hε)} := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  rw [← (fontaineTheta_ker p C ε hε).2, RingHom.mem_ker, fontaineTheta_frobenius_xi]
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-- The chosen generator of Fontaine's kernel is regular. -/
theorem period_xi_regular (hε : IsRootSystem p C ε) : IsRegular ξ(hε) := by
  have := periodTilt_domain p C
  refine IsRegular.of_ne_zero fun h0 => xi_constantCoeff_ne_zero p C ε hε ?_
  rw [h0, map_zero]

/-- The prism relation follows from `θ(p - φ(ξ)) = 0`. Completeness places
both `p` and `ξ` in the Jacobson radical, so `δ(ξ)` is a unit. -/
theorem period_xi_distinguished (hε : IsRootSystem p C ε) :
    DeltaRing.IsDistinguished p ξ(hε) := by
  have := period_isAdicComplete p C ε hε
  have hJ := IsAdicComplete.le_jacobson (Ideal.span {(p : Ainf), ξ(hε)})
  refine (DeltaRing.isDistinguished_iff_natCast_mem_span_frobenius
    (hJ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (hJ (Ideal.subset_span (Set.mem_insert _ _)))).mpr ?_
  rw [period_frobenius, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Ideal.span_insert]
  have hsub : (p : Ainf) - Φ ξ(hε) ∈ Ideal.span {ξ(hε)} := by
    rw [← (fontaineTheta_ker p C ε hε).2, RingHom.mem_ker, map_sub, map_natCast,
      fontaineTheta_frobenius_xi, sub_self]
  exact Submodule.mem_sup.mpr ⟨_, hsub, _, Ideal.mem_span_singleton_self _, sub_add_cancel _ _⟩

/-- The period prism with the orientation of Fontaine's quotient. -/
def periodPrism (hε : IsRootSystem p C ε) : Prism p Ainf :=
  Prism.ofIsDistinguished (period_xi_regular p C ε hε) (period_xi_distinguished p C ε hε)
    (by
      rw [← Ideal.span_insert]
      have := period_isAdicComplete p C ε hε
      exact IsDerivedComplete.of_isAdicComplete)

/-- The ideal of the period prism is generated by the actual ξ of `Sec9c`. -/
theorem periodPrism_ideal (hε : IsRootSystem p C ε) :
    (periodPrism p C ε hε).ideal = Ideal.span {ξ(hε)} :=
  Prism.ofIsDistinguished_ideal _ _ _

/-- The Witt Frobenius automorphism respects the δ-operation. -/
theorem period_isDeltaMap_frobenius :
    DeltaRing.IsDeltaMap p (Φ).toRingHom := by
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius (period_p_regular p C), period_frobenius]

/-- The ideal for completion can also be written using the Frobenius twist. -/
theorem period_isAdicComplete_frobenius (hε : IsRootSystem p C ε) :
    IsAdicComplete (Ideal.span {(p : Ainf), Φ ξ(hε)}) Ainf := by
  have hc := (IsAdicComplete.congr_ringEquiv _ Φ).mpr (period_isAdicComplete p C ε hε)
  rw [Ideal.map_span, Set.image_pair, map_natCast] at hc
  exact hc

/-- The Frobenius of ξ is a nonzerodivisor. -/
theorem period_frobenius_xi_regular (hε : IsRootSystem p C ε) :
    IsRegular (Φ ξ(hε)) := by
  have := periodTilt_domain p C
  exact IsRegular.of_ne_zero fun h0 => frobenius_xi_notMem_span_xi p C ε hε
    (h0.symm ▸ Ideal.zero_mem _)

/-- The Frobenius twist of the period prism, with the orientation that receives
the q-de Rham prism under `q ↦ [ε]`. -/
def periodFrobeniusPrism (hε : IsRootSystem p C ε) : Prism p Ainf :=
  Prism.ofIsDistinguished (period_frobenius_xi_regular p C ε hε)
    (DeltaRing.IsDistinguished.map (period_isDeltaMap_frobenius p C)
      (period_xi_distinguished p C ε hε))
    (by
      rw [← Ideal.span_insert]
      have := period_isAdicComplete_frobenius p C ε hε
      exact IsDerivedComplete.of_isAdicComplete)

/-- The twisted ideal is generated by the denominator `φ(ξ)`. -/
theorem periodFrobeniusPrism_ideal (hε : IsRootSystem p C ε) :
    (periodFrobeniusPrism p C ε hε).ideal = Ideal.span {Φ ξ(hε)} :=
  Prism.ofIsDistinguished_ideal _ _ _

/-- Fontaine's choice of generator gives a TauCeti orientation. -/
def periodPrism_orientation (hε : IsRootSystem p C ε) :
    Prism.Orientation (periodPrism p C ε hε) :=
  ⟨ξ(hε), periodPrism_ideal p C ε hε⟩

/-- The chosen orientation of the Fontaine prism has generator ξ. -/
theorem periodPrism_orientation_gen (hε : IsRootSystem p C ε) :
    (periodPrism_orientation p C ε hε).gen = ξ(hε) := by
  rw [periodPrism_orientation]

/-- The twist of Fontaine's choice gives the orientation receiving `[p]_q`. -/
def periodFrobeniusPrism_orientation (hε : IsRootSystem p C ε) :
    Prism.Orientation (periodFrobeniusPrism p C ε hε) :=
  ⟨Φ ξ(hε), periodFrobeniusPrism_ideal p C ε hε⟩

/-- The orientation of the receiving prism has generator φ(ξ). -/
theorem periodFrobeniusPrism_orientation_gen (hε : IsRootSystem p C ε) :
    (periodFrobeniusPrism_orientation p C ε hε).gen = Φ ξ(hε) := by
  rw [periodFrobeniusPrism_orientation]

/-- Frobenius takes the untwisted prism ideal onto the twisted one. -/
theorem periodPrism_map_frobenius (hε : IsRootSystem p C ε) :
    (periodPrism p C ε hε).ideal.map (Φ).toRingHom = (periodFrobeniusPrism p C ε hε).ideal := by
  rw [periodPrism_ideal, periodFrobeniusPrism_ideal, Ideal.map_span, Set.image_singleton]
  rfl

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. Fontaine's quotient of the period prism. -/
def periodPrism_quotient (hε : IsRootSystem p C ε) :
    (Ainf ⧸ (periodPrism p C ε hε).ideal) ≃+* valuationRing C :=
  (Ideal.quotEquivOfEq ((periodPrism_ideal p C ε hε).trans
    (fontaineTheta_ker p C ε hε).2.symm)).trans
      (RingHom.quotientKerEquivOfSurjective (fontaineTheta_ker p C ε hε).1)

/-- On residue classes this is the original Fontaine map. -/
theorem periodPrism_quotient_mk (hε : IsRootSystem p C ε) (x : Ainf) :
    periodPrism_quotient p C ε hε (Ideal.Quotient.mk _ x) = θ x := by
  rw [periodPrism_quotient, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- With the twisted ideal one must first apply inverse Witt Frobenius. -/
theorem periodFrobeniusPrism_ker (hε : IsRootSystem p C ε) :
    (periodFrobeniusPrism p C ε hε).ideal = RingHom.ker ((θ).comp (Φ).symm.toRingHom) := by
  rw [← periodPrism_map_frobenius, periodPrism_ideal, ← (fontaineTheta_ker p C ε hε).2,
    ← RingHom.comap_ker]
  exact Ideal.map_comap_of_equiv Φ

/-- The quotient of the receiving prism is also `𝒪`, via `θ ∘ φ⁻¹`. -/
def periodFrobeniusPrism_quotient (hε : IsRootSystem p C ε) :
    (Ainf ⧸ (periodFrobeniusPrism p C ε hε).ideal) ≃+* valuationRing C :=
  (Ideal.quotEquivOfEq (periodFrobeniusPrism_ker p C ε hε)).trans
    (RingHom.quotientKerEquivOfSurjective
      ((fontaineTheta_ker p C ε hε).1.comp (Φ).symm.surjective))

/-- Evaluation of the twisted quotient on a representative. -/
theorem periodFrobeniusPrism_quotient_mk (hε : IsRootSystem p C ε) (x : Ainf) :
    periodFrobeniusPrism_quotient p C ε hε (Ideal.Quotient.mk _ x) = θ ((Φ).symm x) := by
  rw [periodFrobeniusPrism_quotient, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

section Transversality

private theorem transversal_of_period_quotient (P : Prism p Ainf)
    (e : (Ainf ⧸ P.ideal) ≃+* valuationRing C) : P.IsTransversal := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have hp : (p : valuationRing C) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [Prism.isTransversal_iff]
  intro x y hxy
  apply e.injective
  have he := congrArg e hxy
  rw [map_mul, map_mul, map_natCast] at he
  exact mul_left_cancel₀ hp he

end Transversality

/-- The quotient by ξ has no p-torsion. -/
theorem periodPrism_transversal (hε : IsRootSystem p C ε) :
    (periodPrism p C ε hε).IsTransversal :=
  transversal_of_period_quotient p C _ (periodPrism_quotient p C ε hε)

/-- The quotient by φ(ξ) has no p-torsion. -/
theorem periodFrobeniusPrism_transversal (hε : IsRootSystem p C ε) :
    (periodFrobeniusPrism p C ε hε).IsTransversal :=
  transversal_of_period_quotient p C _ (periodFrobeniusPrism_quotient p C ε hε)

/-- Boundedness for the Fontaine orientation. -/
theorem periodPrism_bounded (hε : IsRootSystem p C ε) :
    (periodPrism p C ε hε).IsBounded :=
  (periodPrism_transversal p C ε hε).isBounded

/-- Boundedness for the orientation receiving the q-de Rham prism. -/
theorem periodFrobeniusPrism_bounded (hε : IsRootSystem p C ε) :
    (periodFrobeniusPrism p C ε hε).IsBounded :=
  (periodFrobeniusPrism_transversal p C ε hε).isBounded

end Masullo.ADII.Scholze
