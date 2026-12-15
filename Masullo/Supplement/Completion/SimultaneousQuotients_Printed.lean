module

public import Masullo.PartI.Chapter1.Completion.FactorialCompletion

public section
namespace Masullo.ADII.Printed

local notation "S" => Polynomial ℤ

/-- Paper: ADII Example 4.1.1, p. 8. Reading “the simultaneous quotients” as those
of (4.1.1), the H-quotient at (m,r) is already P/hᵐ for r ≥ m in an empty
identity presentation. The preceding sentence of the example discusses G. -/
@[expose] def empty_simultaneous_H : Prop :=
  ∀ (P : Type*) [CommRing P] [Algebra S P] (V : Setup P P), V.ε = AlgHom.id S P →
    V.indices = ∅ → ∀ m r : ℕ+, m ≤ r →
      Nonempty ((P ⧸ level (algebraMap S P h) m.val) ≃ₐ[P]
        (V.B ⧸ (OrderRing.onB V).mixedIdeal (m.val, r.val)))

section

/-- At index two the rational order is one and the parameter reduces to zero. -/
private theorem parameter_mem_H_two (V : Setup S S) :
    parameter V.B ∈ (OrderRing.onB V).H 2 := by
  let X := OrderRing.onB V
  have hF : parameter V.B ∈ X.F 1 := by
    have hcolon : (1 : V.B) ∈ (X.F 1).colon {parameter V.B} := by
      rw [parameter, X.F_colon_h 0]
      exact Submodule.mem_top
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] using hcolon
  have hd : d 1 = 1 := by simp [d_eq_prod, qInt_eq_sum]
  have hG : parameter V.B ∈ X.G 1 := by
    simpa only [OrderRing.G, hd, map_one, one_smul] using hF
  have hρ : X.rho (parameter V.B) = 0 := by
    obtain ⟨e, he⟩ := V.rho_factors
    change V.rho (toCompletion V.B (algebraMap S V.B h)) = 0
    rw [(toCompletion V.B).commutes, he]
    have hz : reduction V.D 1 (algebraMap S V.D h) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [level, pow_one]
      exact Ideal.mem_span_singleton_self _
    exact (congrArg e hz).trans (map_zero e)
  refine ⟨hG, ?_⟩
  apply Ideal.mem_comap.mpr
  rw [hρ]
  exact Ideal.zero_mem _

end

/-- Paper: ADII Example 4.1.1, p. 8. Take P = R = ℤ[q] with no equations, and
r = m = 2. Then B = P and H₂ = G₁ ∩ (h) = (h). The two quotients are P/(h²)
and P/(h). The class of h survives in the first and vanishes in the second. -/
theorem empty_simultaneous_H_false : ¬ empty_simultaneous_H.{0} := by
  intro hprinted
  obtain ⟨V, hempty, hε⟩ := empty_setup
  obtain ⟨e⟩ := hprinted S V hε hempty 2 2 le_rfl
  have hzero : Ideal.Quotient.mk ((OrderRing.onB V).mixedIdeal (2, 2)) (parameter V.B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (parameter_mem_H_two V))
  have hsource : Ideal.Quotient.mk (level h 2) h = 0 :=
    e.injective ((e.commutes h).trans (hzero.trans (map_zero e).symm))
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hsource
  rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  have hp : Prime h := by simpa only [h, map_one] using Polynomial.prime_X_sub_C (1 : ℤ)
  have hdvd : h ^ 2 ∣ h ^ 1 := by simpa only [pow_one] using hmem
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp hdvd)

end Masullo.ADII.Printed
