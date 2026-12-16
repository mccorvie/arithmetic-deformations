module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope

/-! ADII v1 Theorem 9.2.1, p. 24. A test of the period adjunction on the
nonempty toric presentation of ADII Example 2.1.1, p. 4. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

attribute [local instance] periodDeltaRing
local notation "S" => Polynomial ℤ
variable (p : Nat.Primes)
local instance factToric : Fact p.val.Prime := ⟨p.property⟩

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "uε" => WittVector.teichmuller p.val ε
local notation "μ" => mu p.val C ε
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "δβ(" e ")" => periodPadicBase_isDeltaMap p.val C ε e

local notation "P" => Polynomial S
local notation "Tilt" => PreTilt (valuationRing C) p.val
local notation "φ" => DeltaRing.frobenius p.val Ainf
local notation "z₀" => ite (p.val = 2) (1 : Ainf) (-μ)

section Points

private theorem toric_value (hε : IsRootSystem p.val C ε) :
    ∃ t : Ainf, φ t = t ^ p.val ∧ t + 1 ∈ Ideal.span {ξ(hε)} ∧
      QCrys.qInteger uε p.val * z₀ = φ (t + 1) ∧ z₀ ≠ 0 := by
  by_cases hp : p.val = 2
  · let r := (frobeniusEquiv Tilt p.val).symm ε
    have hr : r ^ p.val = ε := (frobeniusEquiv Tilt p.val).apply_symm_apply ε
    have hh : PreTilt.untilt r = -1 := by
      refine (sq_eq_one_iff.mp ?_).resolve_left hε.2
      have he : PreTilt.untilt r ^ p.val = 1 := by rw [← map_pow, hr, hε.1]
      exact (congrArg (PreTilt.untilt r ^ ·) hp.symm).trans he
    have hq : QCrys.qInteger uε p.val = 1 + uε := by
      refine (congrArg (QCrys.qInteger uε) hp).trans ?_
      simp only [QCrys.qInteger_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, pow_zero, pow_one]
    rw [ite_eq_left hp]
    refine ⟨WittVector.teichmuller p.val r, period_frobenius_teichmuller _ _ _, ?_, ?_, ?_⟩
    · rw [← (fontaineTheta_ker p.val C ε hε).2, RingHom.mem_ker, map_add, map_one,
        WittVector.fontaineTheta_teichmuller, hh, neg_add_cancel]
    · rw [mul_one, map_add, map_one, period_frobenius_teichmuller, ← map_pow, hr, hq, add_comm]
    · intro he
      apply frobenius_xi_notMem_span_xi p.val C ε hε
      rw [← period_qInteger, ← mul_one (QCrys.qInteger uε p.val), he, mul_zero]
      exact Ideal.zero_mem _
  · rw [ite_eq_right hp]
    refine ⟨-uε, ?_, ?_, ?_, ?_⟩
    · rw [map_neg, period_frobenius_teichmuller, (p.property.odd_of_ne_two hp).neg_pow]
    · rw [← (fontaineTheta_ker p.val C ε hε).2, RingHom.mem_ker, map_add, map_one, map_neg,
        WittVector.fontaineTheta_teichmuller, hε.1, neg_add_cancel]
    · rw [mu, mul_neg, QCrys.qInteger_mul_sub_one, map_add, map_neg,
        period_frobenius_teichmuller, map_one, neg_sub, sub_eq_neg_add]
    · rw [neg_ne_zero, mu, sub_ne_zero]
      intro he
      have he' := congrArg (fun w : Ainf => w.coeff 0) he
      simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at he'
      exact hε.2 (by rw [he', map_one, map_one])

private theorem toric_eval (V : Setup P S)
    (hT : V.lambda.adams p.val Polynomial.X = Polynomial.X ^ p.val)
    (t : Ainf) (ht : φ t = t ^ p.val) :
    letI := V.toAmbient.deltaRing p
    ∃ b : P →+* Ainf, IsDeltaMap p.val b ∧ b Polynomial.X = t ∧
      b (algebraMap S P Polynomial.X) = uε := by
  let := V.toAmbient.deltaRing p
  let c : S →+* Ainf := Polynomial.eval₂RingHom (Int.castRingHom _) uε
  let b : P →+* Ainf := Polynomial.eval₂RingHom c t
  have hb : b Polynomial.X = t := Polynomial.eval₂_X _ _
  have hq : b (algebraMap S P Polynomial.X) = uε :=
    (Polynomial.eval₂_C c t).trans (Polynomial.eval₂_X _ _)
  refine ⟨b, ?_, hb, hq⟩
  rw [isDeltaMap_iff_comp_frobenius (period_p_regular p.val C)]
  apply Polynomial.ringHom_ext
  · suffices he : (b.comp (DeltaRing.frobenius p.val P)).comp (algebraMap S P) =
        ((φ).comp b).comp (algebraMap S P) from RingHom.congr_fun he
    apply Polynomial.ringHom_ext
    · intro a
      rw [show (Polynomial.C a : S) = (a : S) from eq_intCast Polynomial.C a, map_intCast,
        map_intCast]
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        V.toAmbient.frobenius_deltaRing, V.adams_q _ p.property.ne_zero, map_pow, hq,
        period_frobenius_teichmuller]
  · rw [RingHom.comp_apply, RingHom.comp_apply, V.toAmbient.frobenius_deltaRing, hT,
      map_pow, hb, ht]

end Points

/-- In the toric example T+1 there is an A_inf-point of the closed pair
at every prime. It sees the nonzero fraction 1 at two and −μ at odd primes.
In particular both the equation and its fraction survive completed base change. -/
theorem toric_evaluation (hε : IsRootSystem p.val C ε) :
    let V := toric_minus_setup.choose
    let E := CommAlgCat.of P (V.E p)
    let F := primeCompletion p E
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI := (β(hε)).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
    let D := AdicCompletion (tensorIdeal Dp p.val ξ(hε) F) (Ainf ⊗[Dp] F)
    let i := left Dp p.val ξ(hε) F
    let j := right Dp p.val ξ(hε) F
    ∃ (s : V.indices) (f : D →+* Ainf), IsDeltaMap p.val f ∧ f.comp i = RingHom.id Ainf ∧
      jointIdeal p.val ξ(hε) i j (RingHom.ker (V.primeFactorAug p)) ≤
        (Ideal.span {ξ(hε)}).comap f ∧
      f (j (algebraMap P F (V.x s))) ≠ 0 ∧
      f (j (algebraMap E (AdicCompletion (primeIdeal p E) E) (V.generator p s))) = z₀ ∧
      z₀ ≠ 0 := by
  intro V E F
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let := (β(hε)).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ(hε) F δβ(hε) (factorBase_delta p V)
  intro D i j
  have hidx : V.indices = Set.Iio 1 := toric_minus_setup.choose_spec.1
  have hfin : V.indices.Finite := by rw [hidx]; exact Set.finite_Iio _
  have hx : ∀ s, V.x s = Polynomial.X + 1 := toric_minus_setup.choose_spec.2.2.1
  let s : V.indices := ⟨0, by rw [hidx]; exact Nat.zero_lt_one⟩
  obtain ⟨t, ht, htK, hφ, hz⟩ := toric_value p C ε hε
  obtain ⟨b, hb, hbT, hbq⟩ := toric_eval p C ε V
    (toric_minus_setup.choose_spec.2.2.2 _ p.property.ne_zero) t ht
  have hbh : b (algebraMap S P h) = μ := by
    rw [h, map_sub, map_one, map_sub, map_one, hbq, mu]
  have hbx (s : V.indices) : b (V.x s) = t + 1 := by rw [hx, map_add, map_one, hbT]
  obtain ⟨f, ⟨hf, hi, hj, hK⟩, _⟩ := period_presentation_universal p C ε V hε hfin
    (RingHom.id Ainf) b _ (period_target p C ε hε) (isDeltaMap_id _ _) hb hbh
    (Ideal.mem_span_singleton_self _) (fun s => by rw [hbx]; exact htK)
  have hq : f.comp j (algebraMap P F (algebraMap S P Polynomial.X)) = uε :=
    (RingHom.congr_fun hj _).trans hbq
  have he : f.comp j (algebraMap P F (V.x s)) = t + 1 :=
    (RingHom.congr_fun hj _).trans (hbx s)
  have hr := period_qInteger_regular p.val C ε hε
  refine ⟨s, f, hf, hi, hK, ?_, ?_, hz⟩
  · intro h0
    have ht0 := he.symm.trans h0
    rw [ht0, map_zero] at hφ
    exact hz (hr.left (hφ.trans (mul_zero _).symm))
  · have hg := generator_image p V (f.comp j) (hf.comp (period_scalars p C ε V hε).2.1)
      _ hq hr s 0
    dsimp only [Function.iterate_zero_apply] at hg
    rw [he] at hg
    refine hg.trans (hr.left ?_)
    exact (QCrys.pAnalog_mul_gamma ((period_target p C ε hε).2.2.2.1 htK)).trans hφ.symm

end Masullo.ADII.Scholze.PeriodEnvelope
