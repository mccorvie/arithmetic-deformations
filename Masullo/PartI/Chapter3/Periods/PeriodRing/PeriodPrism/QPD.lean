module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodPrism.Witt
public import TauCeti.RingTheory.DeltaRing.QDividedPower
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Pow

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.2.1, p. 24 (`thm:s2-period`, lines 1517–1530).
Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7933–7945).

For the q-PD pair over `A_inf`, the denominator is the twisted prism generator
and the ideal of equations is the untwisted prism ideal. We verify the target
conditions of the universal property in ADII Proposition 4.2.1. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open TauCeti

attribute [local instance] periodDeltaRing

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p)

local notation "Ainf" => WittVector p (PreTilt (valuationRing C) p)
local notation "Φ" => WittVector.frobeniusEquiv p (PreTilt (valuationRing C) p)
local notation "θ" => WittVector.fontaineTheta (valuationRing C) p
local notation "uε" => WittVector.teichmuller p ε
local notation "ξ(" e ")" => xi p C ε e
local notation "Jμ" => Ideal.span ({(p : Ainf), mu p C ε} : Set Ainf)

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The period ring is also complete
for the image of the completion ideal of the q-de Rham base. -/
theorem period_isAdicComplete_mu (hε : IsRootSystem p C ε) :
    IsAdicComplete Jμ Ainf := by
  have := period_isAdicComplete p C ε hε
  obtain ⟨h₁, h₂⟩ := topologies_agree p C ε hε
  exact IsAdicComplete.of_pow_le_of_pow_le ((pow_one _).le.trans h₁) h₂

/-- The equation ideal is closed for the `(p,μ)`-adic topology. On the quotient
this is p-adic separation of the valuation ring. -/
theorem periodPrism_closed (hε : IsRootSystem p C ε) :
    (⨅ n : ℕ, Ideal.span {ξ(hε)} ⊔ Jμ ^ n) = Ideal.span {ξ(hε)} := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun _ => le_sup_left)
  rw [← (fontaineTheta_ker p C ε hε).2, RingHom.mem_ker]
  apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : valuationRing C)
  intro n
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx n)
  rw [← (fontaineTheta_ker p C ε hε).2, RingHom.mem_ker] at ha
  rw [map_add, ha, zero_add, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  have hmap : Ideal.map θ Jμ = Ideal.span {(p : valuationRing C)} := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, mu, map_sub, map_one,
      WittVector.fontaineTheta_teichmuller, hε.1, sub_self, Set.pair_comm, Ideal.span_insert_zero]
  rw [← hmap, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hb

/-- The regular denominator of the q-PD operation is `φ(ξ)`. -/
theorem period_qInteger_regular (hε : IsRootSystem p C ε) :
    IsRegular (QCrys.qInteger uε p) := by
  rw [period_qInteger p C ε hε]
  exact period_frobenius_xi_regular p C ε hε

/-- The q-PD Frobenius divisibility ideal is exactly Fontaine's kernel. -/
theorem period_frobeniusPreimageIdeal (hε : IsRootSystem p C ε) :
    QCrys.frobeniusPreimageIdeal p uε = Ideal.span {ξ(hε)} := by
  ext x
  rw [QCrys.mem_frobeniusPreimageIdeal, period_qInteger p C ε hε, period_frobenius,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_dvd_iff, Ideal.mem_span_singleton]

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The only possible fraction
`φ(ξ)/[p]_{[ε]}` is 1, with the equation taken in the period ring itself. -/
theorem period_xi_fraction (hε : IsRootSystem p C ε) (y : Ainf) :
    QCrys.qInteger uε p * y = DeltaRing.frobenius p Ainf ξ(hε) ↔ y = 1 := by
  have ht : DeltaRing.frobenius p Ainf ξ(hε) = QCrys.qInteger uε p * 1 := by
    rw [period_frobenius, period_qInteger p C ε hε, mul_one]
    rfl
  rw [ht]
  exact (period_qInteger_regular p C ε hε).left.eq_iff

/-- The q-divided power of the additional generator is `1 - δ(ξ)`. -/
theorem period_gamma_xi (hε : IsRootSystem p C ε) :
    QCrys.gamma p uε ξ(hε) = 1 - DeltaRing.delta p ξ(hε) := by
  apply QCrys.gamma_eq_of_mul_eq (period_qInteger_regular p C ε hε)
  rw [period_xi_fraction p C ε hε, sub_add_cancel]

/-- Fontaine's map kills the new q-divided power. Cancel p after applying
θ to the Frobenius formula for ξ. -/
theorem period_gamma_xi_mem (hε : IsRootSystem p C ε) :
    QCrys.gamma p uε ξ(hε) ∈ Ideal.span {ξ(hε)} := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have hp : (p : valuationRing C) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he := congrArg θ (DeltaRing.frobenius_apply (p := p) ξ(hε))
  rw [period_frobenius, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    fontaineTheta_frobenius_xi, map_add, map_pow, fontaineTheta_xi,
    zero_pow (Fact.out : p.Prime).ne_zero, zero_add, map_mul, map_natCast] at he
  rw [period_gamma_xi, ← (fontaineTheta_ker p C ε hε).2, RingHom.mem_ker, map_sub, map_one,
    sub_eq_zero]
  exact mul_left_cancel₀ hp ((mul_one _).trans he)

/-- The entire ideal `(ξ)` is stable under q-divided powers. -/
theorem period_gamma_mem (hε : IsRootSystem p C ε) (x : Ainf) (hx : x ∈ Ideal.span {ξ(hε)}) :
    QCrys.gamma p uε x ∈ Ideal.span {ξ(hε)} := by
  have hr := period_qInteger_regular p C ε hε
  have hle : Ideal.span {ξ(hε)} ≤ QCrys.gammaIdeal hr (Ideal.span {ξ(hε)}) := by
    rw [Ideal.span_singleton_le_iff_mem, QCrys.mem_gammaIdeal, period_frobeniusPreimageIdeal p C ε hε]
    exact ⟨Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
      period_gamma_xi_mem p C ε hε⟩
  exact ((QCrys.mem_gammaIdeal hr).mp (hle hx)).2.2

end Masullo.ADII.Scholze
