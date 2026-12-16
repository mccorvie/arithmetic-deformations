module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Tensor
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Jets

/-! Finite precision for nilpotent jets in the special comparison.
The factorials are cancelled only in the target. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline TauCeti
open Affine.ClassicalCech (complete)
open DividedPowers

section

variable {T L : Type} [CommRing T] [CommRing L]

/-- Divided powers on the augmentation ideal intersected with the ideal
of elements whose powers admit factorial division. -/
def jetPowers (p : T →+* L) (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T))
    (hl : ∀ k : ℕ, IsSMulRegular L (k.factorial : L)) :
    DividedPowers (RingHom.ker p ⊓ factorialDvdPowIdeal T) := by
  classical
  let γ := dividedPowersFactorialDvdPowIdeal ht
  have h : γ.IsSubDPIdeal (RingHom.ker p ⊓ factorialDvdPowIdeal T) := by
    refine ⟨inf_le_right, ?_⟩
    intro n hn x hx
    refine ⟨RingHom.mem_ker.mpr ?_, γ.dpow_mem hn hx.2⟩
    apply hl n
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, mul_zero, ← map_natCast p, ← map_mul,
      γ.factorial_mul_dpow_eq_pow hx.2, map_pow, RingHom.mem_ker.mp hx.1, zero_pow hn]
  exact h.dividedPowers γ

private theorem weighted {I : Ideal T} (γ : DividedPowers I)
    (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T))
    (l : List (ℕ × T)) (hl : ∀ a ∈ l, a.2 ∈ I) :
    ∃ c : T, IsSMulRegular T c ∧
      c * (l.map fun a => γ.dpow a.1 a.2).prod ∈ I ^ (l.map Prod.fst).sum := by
  induction l with
  | nil =>
    refine ⟨1, ?_, ?_⟩
    · intro x y h
      simpa only [one_smul] using h
    · simp only [List.map_nil, List.sum_nil, pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | cons a l ih =>
    obtain ⟨c, hc, hm⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have ha := hl a List.mem_cons_self
    refine ⟨(a.1.factorial : T) * c, ?_, ?_⟩
    · intro x y h
      dsimp only at h
      rw [mul_smul, mul_smul] at h
      exact hc (ht _ h)
    · simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      rw [mul_mul_mul_comm, γ.factorial_mul_dpow_eq_pow ha]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha _) hm

/-- The factorial filtration at a nilpotence bound vanishes if factorials
are regular. In particular, every map to such a PD ring sees a finite jet. -/
theorem nilpotent_level {I : Ideal T} (γ : DividedPowers I)
    (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T))
    {m : ℕ} (hm : I ^ m = ⊥) : (pdSystem γ).level m ≤ ⊥ := by
  have h : γ.pdFiltration m ≤ ⊥ := by
    apply γ.pdFiltration_le_iff.mpr
    intro l hl hn
    obtain ⟨c, hc, he⟩ := weighted γ ht l hl
    have hz := Ideal.pow_le_pow_right hn he
    rw [hm, Ideal.mem_bot] at hz
    rw [Ideal.mem_bot]
    apply hc
    dsimp only
    rw [smul_eq_mul, hz, smul_zero]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  exact Submodule.smul_mem _ _ (h hy)

end

/-- Read a single factorial quotient of a compatible family. -/
@[expose] def readLevel (D : DividedPowerRing.{0}) (m : ℕ) :
    complete D →+* D ⧸ (pdSystem D.dividedPowers).level m where
  toFun z := z.val m
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Extend a PD morphism to the completion by using its nilpotent target. -/
theorem complete_lift {D T : DividedPowerRing.{0}} (g : D ⟶ T)
    (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T)) {m : ℕ} (hm : T.ideal ^ m = ⊥) :
    ∃ b : complete D →+* T,
      (∀ z, b ((pdSystem D.dividedPowers).of z) = g z) ∧
      ∀ z z', readLevel D m z = readLevel D m z' → b z = b z' := by
  have hh : (pdSystem D.dividedPowers).level m ≤ RingHom.ker g.toRingHom :=
    fun _ hx => nilpotent_level T.dividedPowers ht hm (pd_le g.isDPMorphism m hx)
  let b := Ideal.Quotient.lift _ g.toRingHom hh
  exact ⟨b.comp (readLevel D m), fun _ => rfl, fun _ _ h => congrArg b h⟩

end Masullo.ADII.Scholze.SpecialComparison
