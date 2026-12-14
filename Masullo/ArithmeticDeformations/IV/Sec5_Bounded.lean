module

public import TauCeti.RingTheory.Prismatic.Orientation

/-! ADIV §5.1. Classical completeness of the test rings for marked lifting. -/

public section
namespace Masullo.ADIV.PrimeComparison

open TauCeti
open scoped Pointwise

section

variable {T : Type*} [CommRing T] {p : ℕ} [Fact p.Prime] [DeltaRing p T]

/-- Division by d preserves the intersection of the powers of (p,d). To control
the p-part at precision n, use n+c powers of p, where c bounds torsion modulo d. -/
private theorem sec5_divide_intersection (Q : Prism p T) (hb : Q.IsBounded)
    (D : Q.Orientation) {y : T}
    (hy : ∀ n : ℕ, D.gen * y ∈ (Ideal.span {(p : T)} ⊔ Q.ideal) ^ n) :
    ∀ n : ℕ, y ∈ (Ideal.span {(p : T)} ⊔ Q.ideal) ^ n := by
  obtain ⟨c, hc⟩ := Q.isBounded_iff.mp hb
  intro n
  obtain ⟨a, ha, b, hb', h⟩ := Submodule.mem_sup.mp
    (Ideal.sup_pow_add_le_pow_sup_pow (hy (n + c + (n + 1))))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  rw [D.ideal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb'
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb'
  rw [pow_succ', mul_assoc] at h
  have hd : (p : T) ^ c * u ∈ Q.ideal := by
    have hmem : (p : T) ^ (n + c) * u ∈ Q.ideal := by
      rw [D.ideal_eq, Ideal.mem_span_singleton]
      exact ⟨y - D.gen ^ n * v, by rw [mul_sub, ← h, add_sub_cancel_right]⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast] at hmem ⊢
    exact hc _ ⟨_, hmem⟩
  rw [D.ideal_eq, Ideal.mem_span_singleton] at hd
  obtain ⟨w, hw⟩ := hd
  rw [pow_add, mul_assoc, hw, mul_left_comm, ← mul_add] at h
  rw [← D.isRegular.left h]
  exact add_mem
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_sup_left
      (Ideal.mem_span_singleton_self _)) n))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_sup_right D.gen_mem) n))

/-- The quotient of a bounded oriented prism is p-adically complete. -/
theorem boundedPrism_residue_complete (Q : Prism p T) (hb : Q.IsBounded)
    (D : Q.Orientation) : IsAdicComplete (Ideal.span {(p : T ⧸ Q.ideal)}) (T ⧸ Q.ideal) := by
  let P := Ideal.span {(p : T)}
  let R := T ⧸ Q.ideal
  have hT : TauCeti.IsDerivedComplete P T := Q.isDerivedComplete.of_le le_sup_left
  have hR : TauCeti.IsDerivedComplete P R := by
    let l := LinearMap.toSpanSingleton T T D.gen
    have he : LinearMap.range l = Q.ideal :=
      (LinearMap.range_toSpanSingleton _).trans D.ideal_eq.symm
    dsimp only [R]
    rw [← he]
    exact hT.quotient_range hT l
  obtain ⟨c, hc⟩ := Q.isBounded_iff.mp hb
  let K : Submodule T R := ⨅ n : ℕ, (p : T) ^ n • (⊤ : Submodule T R)
  have hK : K ≤ (p : T) • K := by
    intro a ha
    have div (n : ℕ) : ∃ b : R, (p : R) ^ (n+1) * b = a := by
      obtain ⟨b, _, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
        ((Submodule.mem_iInf _).mp ha (n+1))
      exact ⟨b, by simpa only [Algebra.smul_def, map_pow, map_natCast] using he⟩
    obtain ⟨b, hb'⟩ := div c
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(p : R) ^ c * b, (Submodule.mem_iInf _).mpr fun n => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := div (c+n)
      have h : (p : R) ^ c * (b - (p : R) ^ n * z) = 0 := by
        apply hc _ ⟨c+1, ?_⟩
        rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_right_comm c 1 n, hz, hb', sub_self]
      rw [mul_sub, sub_eq_zero, ← mul_assoc, mul_comm _ ((p : R) ^ n), mul_assoc] at h
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨(p : R) ^ c * z, Submodule.mem_top, by rw [Algebra.smul_def, map_pow, map_natCast, h]⟩
    · rw [Algebra.smul_def, map_natCast, ← mul_assoc, ← pow_succ', hb']
  have hzero := hR.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self _) hK
  have hdc : TauCeti.IsDerivedComplete (Ideal.span {(p : R)}) R := by
    apply TauCeti.isDerivedComplete_span_singleton_iff.mpr
    have h := TauCeti.isDerivedComplete_span_singleton_iff.mp hR
    convert h using 1
    ext x n
    simp only [TauCeti.telescope_apply, Algebra.smul_def, map_natCast]
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton _)).mpr ⟨hdc, ⟨fun x hx =>
      (Submodule.eq_bot_iff K).mp hzero x ?_⟩⟩
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  have h : (p : R) ^ n ∣ x := by
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using hx n
  obtain ⟨a, ha⟩ := h
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨a, Submodule.mem_top, by rw [Algebra.smul_def, map_pow, map_natCast, ha]⟩

private theorem sec5_zero_mod (Q : Prism p T) (hb : Q.IsBounded)
    (D : Q.Orientation) {x : T}
    (hx : ∀ n : ℕ, x ∈ (Ideal.span {(p : T)} ⊔ Q.ideal) ^ n) : x ∈ Q.ideal := by
  have hc := boundedPrism_residue_complete Q hb D
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsHausdorff.haus' (I := Ideal.span {(p : T ⧸ Q.ideal)})
  intro n
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk Q.ideal) (hx n)
  simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.map_pow, Ideal.map_sup,
    Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_quotient_self, sup_bot_eq] using h

/-- A bounded oriented prism is classically complete for the joint ideal (p,d).
In particular a map to such a prism can be extended by ordinary adic completion. -/
theorem boundedPrism_complete (Q : Prism p T) (hb : Q.IsBounded) (D : Q.Orientation) :
    IsAdicComplete (Ideal.span {(p : T)} ⊔ Q.ideal) T := by
  let H := Ideal.span {(p : T)} ⊔ Q.ideal
  let K : Ideal T := ⨅ n : ℕ, H ^ n
  have hK : K ≤ D.gen • K := by
    intro x hx
    have ha := Ideal.mem_iInf.mp hx
    have hJ := sec5_zero_mod Q hb D ha
    rw [D.ideal_eq, Ideal.mem_span_singleton] at hJ
    obtain ⟨y, rfl⟩ := hJ
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨y, Ideal.mem_iInf.mpr (sec5_divide_intersection Q hb D ha), rfl⟩
  have hzero := Q.isDerivedComplete.eq_bot_of_le_pointwise_smul (Ideal.mem_sup_right D.gen_mem) hK
  have hfg : H.FG := (Submodule.fg_span_singleton _).sup
    (D.ideal_eq.symm ▸ Submodule.fg_span_singleton D.gen)
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hfg).mpr
    ⟨Q.isDerivedComplete, ⟨fun x hx => (Submodule.eq_bot_iff K).mp hzero x ?_⟩⟩
  exact Ideal.mem_iInf.mpr fun n => by
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx n

end

end Masullo.ADIV.PrimeComparison
