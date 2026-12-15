module

public import Masullo.PartI.Chapter3.Periods.PeriodRing
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Ideal.Span.Pair
import TauCeti.RingTheory.Regular.Pair

/-! Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7908–7919).
The two independent exponents in the finite period quotients and regularity
of their generators in the Witt ring of ADII v1, Theorem 9.2.1, p. 24. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open scoped NormedField Valued
open RingTheory.Sequence

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p)

local notation "Ainf" => WittVector p (PreTilt (valuationRing C) p)

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The ideal at precision `(k,m)`. -/
@[expose] def periodIdeal (hε : IsRootSystem p C ε) (k m : ℕ) : Ideal Ainf :=
  Ideal.span {(p : Ainf) ^ k, xi p C ε hε ^ m}

/-- Increasing either precision shrinks the period ideal. -/
theorem periodIdeal_anti (hε : IsRootSystem p C ε) {k k' m m' : ℕ}
    (hk : k ≤ k') (hm : m ≤ m') :
    periodIdeal p C ε hε k' m' ≤ periodIdeal p C ε hε k m := by
  rw [periodIdeal, periodIdeal, Ideal.span_insert, Ideal.span_insert]
  exact sup_le_sup (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hk))
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hm))

/-- The rectangular quotients are cofinal with the powers of the completion
ideal, with the two bounds valid also at precision zero. -/
theorem periodIdeal_bounds (hε : IsRootSystem p C ε) (k m : ℕ) :
    Ideal.span {(p : Ainf), xi p C ε hε} ^ (k + m) ≤ periodIdeal p C ε hε k m ∧
      periodIdeal p C ε hε k m ≤ Ideal.span {(p : Ainf), xi p C ε hε} ^ min k m :=
  ⟨Ideal.span_pair_pow_add_le_span_pow_pair _ _ _ _,
    (periodIdeal_anti p C ε hε (min_le_left k m) (min_le_right k m)).trans
      (Ideal.span_pow_pair_le_span_pair_pow _ _ _)⟩

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The image of `ξ` in the tilt
is nonzero. Its product with the reduction of `φ⁻¹(μ)` is `ε - 1`. -/
theorem xi_constantCoeff_ne_zero (hε : IsRootSystem p C ε) :
    WittVector.constantCoeff (xi p C ε hε) ≠ 0 := by
  intro h0
  have he := congrArg WittVector.constantCoeff (xi_spec p C ε hε)
  rw [map_mul, h0, zero_mul, mu, map_sub, map_one, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero] at he
  exact hε.2 (by rw [sub_eq_zero.mp he.symm, map_one, map_one])

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The pair `p, ξ` is successively
regular. Use the zeroth Witt coordinate with kernel `(p)` to cancel `ξ` modulo `p`. -/
theorem period_weaklyRegular (hε : IsRootSystem p C ε) :
    IsWeaklyRegular Ainf [(p : Ainf), xi p C ε hε] := by
  have hv : (NormedField.valuation (K := C)).Integers (valuationRing C) :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  have : IsDomain (PreTilt (valuationRing C) p) := PreTilt.isDomain C _ _ hv p
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  refine ⟨(_root_.IsRegular.of_ne_zero (WittVector.p_ne_zero p _)).isSMulRegular, ?_⟩
  intro x hx
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top,
    ← WittVector.ker_constantCoeff, RingHom.mem_ker] at hx ⊢
  rw [smul_eq_mul, map_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (xi_constantCoeff_ne_zero p C ε hε)

/-- Powering the two generators separately preserves successive regularity. -/
theorem period_weaklyRegular_pow (hε : IsRootSystem p C ε) (k m : ℕ) :
    IsWeaklyRegular Ainf [(p : Ainf) ^ k, xi p C ε hε ^ m] := by
  have hr := period_weaklyRegular p C ε hε
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact ⟨((isWeaklyRegular_cons_iff ..).mp hr).1.pow k,
    hr.isSMulRegular_quotSMulTop_pow k m⟩

/-- The two injectivity statements on the ring and the ordinary quotient,
with the coefficients in the order used for successive reductions. -/
theorem period_pow_injective (hε : IsRootSystem p C ε) (k m : ℕ) :
    IsSMulRegular Ainf ((p : Ainf) ^ k) ∧
      IsSMulRegular (Ainf ⧸ Ideal.span {(p : Ainf) ^ k}) (xi p C ε hε ^ m) := by
  have hr := period_weaklyRegular_pow p C ε hε k m
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hr
  refine ⟨hr.1, ?_⟩
  have hq := hr.2
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at hq
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem ..).mpr hq

/-- Fontaine's map vanishes on the chosen generator of its kernel. -/
theorem fontaineTheta_xi (hε : IsRootSystem p C ε) :
    WittVector.fontaineTheta (valuationRing C) p (xi p C ε hε) = 0 := by
  rw [← RingHom.mem_ker, (fontaineTheta_ker p C ε hε).2]
  exact Ideal.mem_span_singleton_self _

/-- The image ideal at positive ξ-precision is exactly `(p^k)` in `𝒪`. -/
theorem periodIdeal_map_fontaineTheta (hε : IsRootSystem p C ε) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (periodIdeal p C ε hε k m).map (WittVector.fontaineTheta (valuationRing C) p) =
      Ideal.span {(p : valuationRing C) ^ k} := by
  rw [periodIdeal, Ideal.map_span, Set.image_pair, map_pow, map_natCast, map_pow,
    fontaineTheta_xi, zero_pow (Nat.ne_of_gt hm), Ideal.span_pair_zero]

/-- At positive precision the quotient is nonzero. Fontaine's map carries
the ideal into `(p)` in the valuation ring. -/
theorem periodIdeal_ne_top (hε : IsRootSystem p C ε) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    periodIdeal p C ε hε k m ≠ ⊤ := by
  intro he
  have hθ := congrArg (Ideal.map (WittVector.fontaineTheta (valuationRing C) p)) he
  rw [periodIdeal_map_fontaineTheta p C ε hε k hm, Ideal.map_top,
    Ideal.span_singleton_eq_top, isUnit_pow_iff (Nat.ne_of_gt hk)] at hθ
  exact (Fact.out : ¬IsUnit (p : valuationRing C)) hθ

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. For all positive exponents the
finite period ideal is generated by the regular sequence `p^k, ξ^m`. -/
theorem period_regular_pow (hε : IsRootSystem p C ε) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    RingTheory.Sequence.IsRegular Ainf [(p : Ainf) ^ k, xi p C ε hε ^ m] := by
  refine ⟨period_weaklyRegular_pow p C ε hε k m, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton,
    ← Ideal.span_insert]
  exact Ne.symm (periodIdeal_ne_top p C ε hε hk hm)

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The unpowered regular sequence. -/
theorem period_regular (hε : IsRootSystem p C ε) :
    RingTheory.Sequence.IsRegular Ainf [(p : Ainf), xi p C ε hε] := by
  simpa only [pow_one] using period_regular_pow p C ε hε (le_refl 1) (le_refl 1)

end Masullo.ADII.Scholze
