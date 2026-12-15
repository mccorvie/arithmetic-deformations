module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients.Regular
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Regular.Pair

/-! Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7916–7919).
Ordinary completeness of the coefficient ring. First lift in the tilt,
then lift modulo successive powers of p and use p-adic completeness. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

section Lifting

variable {R B : Type*} [CommRing R] [CommRing B] {u t : R}

local notation "J(" k "," m ")" => Ideal.span {u ^ k, t ^ m}

private theorem reduce_first (π : R →+* B) (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {u}) (m : ℕ) (z : R) :
    z ∈ Ideal.span {u, t ^ m} ↔ π t ^ m ∣ π z := by
  rw [Ideal.span_insert, sup_comm, ← hk, ← Ideal.comap_map_of_surjective' π hs,
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow]

private theorem lower_power {i j : ℕ} (hij : i ≤ j) (m : ℕ) :
    J(j,m) ≤ J(i,m) := by
  rw [Ideal.span_insert, Ideal.span_insert]
  exact sup_le_sup
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow u hij)) (le_refl (Ideal.span {t ^ m}))

private theorem cancel_first (hr : RingTheory.Sequence.IsWeaklyRegular R [u, t])
    (k m : ℕ) (z : R) (hz : u * z ∈ J(k+1,m)) : z ∈ J(k,m) := by
  obtain ⟨a, b, he⟩ := Ideal.mem_span_pair.mp hz
  have ha := hr.isSMulRegular_quotient_pow_smul_top m
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at ha
  have hmem : z - a * u ^ k ∈ Ideal.span {t ^ m} := by
    apply ha
    rw [smul_eq_mul, mul_sub, ← he, pow_succ, mul_left_comm u a, mul_comm u (u ^ k),
      add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  exact Ideal.mem_span_pair.mpr ⟨a, c, by rw [hc, add_sub_cancel]⟩

/-- At fixed first precision the intersection of the rectangular ideals is
exactly the power of the first generator. -/
private theorem separated_row (π : R →+* B) (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {u}) [IsHausdorff (Ideal.span {π t}) B]
    (hr : RingTheory.Sequence.IsWeaklyRegular R [u, t])
    (k : ℕ) (z : R) (hz : ∀ m : ℕ, z ∈ J(k,m)) : u ^ k ∣ z := by
  induction k generalizing z with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    have hd : u ∣ z := by
      rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
      apply IsHausdorff.eq_zero_of_forall_pow_dvd (π t)
      intro m
      apply (reduce_first π hs hk m z).mp
      simpa only [pow_one] using lower_power (Nat.succ_pos k) m (hz m)
    obtain ⟨w, rfl⟩ := hd
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih w fun m => cancel_first hr k m w (hz m))

/-- Lift the common residue modulo `u` and write the error as `u * g m`
modulo each `t^m`. -/
private theorem first_digit (π : R →+* B) (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {u}) [IsPrecomplete (Ideal.span {π t}) B]
    (k : ℕ) (f : ℕ → R) (hf : ∀ i j, i ≤ j → f i - f j ∈ J(k+1,i)) :
    ∃ a : R, ∃ g : ℕ → R, ∀ m, f m - (a + u * g m) ∈ Ideal.span {t ^ m} := by
  have h : ∀ i j, i ≤ j → π t ^ i ∣ π (f i) - π (f j) := by
    intro i j hij
    rw [← map_sub, ← reduce_first π hs hk]
    simpa only [pow_one] using lower_power (Nat.succ_pos k) i (hf i j hij)
  obtain ⟨b, hb⟩ := IsPrecomplete.prec (I := Ideal.span {π t}) inferInstance (f := π ∘ f)
    fun {i j} hij => (TauCeti.sModEq_span_singleton_pow_iff ..).mpr (h i j hij)
  obtain ⟨a, rfl⟩ := hs b
  have hd (m : ℕ) : ∃ w, f m - (a + u * w) ∈ Ideal.span {t ^ m} := by
    have hm := (TauCeti.sModEq_span_singleton_pow_iff ..).mp (hb m)
    rw [Function.comp_apply, ← map_sub, ← reduce_first π hs hk] at hm
    obtain ⟨w, c, hc⟩ := Ideal.mem_span_pair.mp hm
    refine ⟨w, Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩⟩
    rw [← sub_sub, ← hc, mul_comm u w, add_sub_cancel_left]
  choose g hg using hd
  exact ⟨a, g, hg⟩

private theorem lift_row (π : R →+* B) (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {u}) [IsPrecomplete (Ideal.span {π t}) B]
    (hr : RingTheory.Sequence.IsWeaklyRegular R [u, t])
    (k : ℕ) (f : ℕ → R) (hf : ∀ i j, i ≤ j → f i - f j ∈ J(k,i)) :
    ∃ a : R, ∀ m, f m - a ∈ J(k,m) := by
  induction k generalizing f with
  | zero =>
    refine ⟨0, fun m => ?_⟩
    rw [pow_zero, Ideal.span_insert, Ideal.span_singleton_one, top_sup_eq]
    exact Submodule.mem_top
  | succ k ih =>
    obtain ⟨a, g, hg⟩ := first_digit π hs hk k f hf
    have hmem (i j : ℕ) (hij : i ≤ j) : f j - (a + u * g j) ∈ J(k+1,i) := by
      rw [Ideal.span_insert]
      exact Ideal.mem_sup_right (Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow t hij) (hg j))
    have hg' (i j : ℕ) (hij : i ≤ j) : g i - g j ∈ J(k,i) := by
      apply cancel_first hr
      have he : u * (g i - g j) =
          (f i - f j) - (f i - (a + u * g i)) + (f j - (a + u * g j)) := by ring
      rw [he]
      exact add_mem (sub_mem (hf i j hij) (hmem i i le_rfl)) (hmem i j hij)
    obtain ⟨b, hb⟩ := ih g hg'
    refine ⟨a + u * b, fun m => ?_⟩
    obtain ⟨v, w, hw⟩ := Ideal.mem_span_pair.mp (hb m)
    have he : f m - (a + u * b) = (f m - (a + u * g m)) + u * (g m - b) := by ring
    rw [he, ← hw]
    refine add_mem (hmem m m le_rfl) (Ideal.mem_span_pair.mpr ⟨v, u * w, ?_⟩)
    ring

private theorem lift_all (π : R →+* B) (hs : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {u}) [IsAdicComplete (Ideal.span {π t}) B]
    [IsAdicComplete (Ideal.span {u}) R] (hr : RingTheory.Sequence.IsWeaklyRegular R [u, t])
    (f : ℕ → ℕ → R)
    (hf : ∀ {i j m n}, i ≤ j → m ≤ n → f i m - f j n ∈ J(i,m)) :
    ∃! a : R, ∀ k m, f k m - a ∈ J(k,m) := by
  choose b hb using fun k => lift_row π hs hk hr k (f k) (fun _ _ h => hf le_rfl h)
  have hc {i j : ℕ} (hij : i ≤ j) : u ^ i ∣ b i - b j := by
    apply separated_row π hs hk hr
    intro m
    have he : b i - b j = (f i m - f j m) - (f i m - b i) + (f j m - b j) := by abel
    rw [he]
    exact add_mem (sub_mem (hf hij le_rfl) (hb i m)) (lower_power hij m (hb j m))
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := Ideal.span {u}) inferInstance (f := b)
    fun h => (TauCeti.sModEq_span_singleton_pow_iff ..).mpr (hc h)
  have ha' (k m : ℕ) : f k m - a ∈ J(k,m) := by
    rw [← sub_add_sub_cancel (f k m) (b k) a]
    refine add_mem (hb k m) ?_
    rw [Ideal.span_insert]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr
      ((TauCeti.sModEq_span_singleton_pow_iff ..).mp (ha k)))
  refine ⟨a, ha', fun y hy => sub_eq_zero.mp ?_⟩
  apply IsHausdorff.eq_zero_of_forall_pow_dvd u
  intro k
  apply separated_row π hs hk hr
  intro m
  simpa only [sub_sub_sub_cancel_left] using sub_mem (ha' k m) (hy k m)

end Lifting

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p)

local notation "Ainf" => WittVector p (PreTilt (valuationRing C) p)
local notation "J(" e "," k "," m ")" => periodIdeal p C ε e k m

/-- The tilt is complete at the reduction of `ξ`. Indeed `θ(ξ) = 0` shows
that the sharp of that reduction vanishes modulo `p`. -/
theorem tilt_complete_xi (hε : IsRootSystem p C ε) :
    IsAdicComplete (Ideal.span {WittVector.constantCoeff (xi p C ε hε)})
      (PreTilt (valuationRing C) p) := by
  apply PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := 1)
  rw [pow_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    PreTilt.mk_untilt_eq_coeff_zero, WittVector.constantCoeff_apply,
    ← WittVector.mk_fontaineTheta, fontaineTheta_xi, map_zero]

section Representatives

private theorem period_lift_reps (hε : IsRootSystem p C ε) (f : ℕ → ℕ → Ainf)
    (hf : ∀ {i j m n}, i ≤ j → m ≤ n → f i m - f j n ∈ J(hε,i,m)) :
    ∃! a : Ainf, ∀ k m, f k m - a ∈ J(hε,k,m) := by
  have := tilt_complete_xi p C ε hε
  exact lift_all WittVector.constantCoeff (WittVector.constantCoeff_surjective p)
    WittVector.ker_constantCoeff (period_weaklyRegular p C ε hε) f hf

end Representatives

/-- Each compatible family in the two-parameter system `A_inf/(p^k,ξ^m)`
is the reduction of a unique Witt vector. -/
theorem existsUnique_period_lift (hε : IsRootSystem p C ε)
    (x : ∀ k m : ℕ, Ainf ⧸ J(hε,k,m))
    (hx : ∀ {i j m n} (hi : i ≤ j) (hm : m ≤ n),
      Ideal.Quotient.factor (periodIdeal_anti p C ε hε hi hm) (x j n) = x i m) :
    ∃! a : Ainf, ∀ k m, Ideal.Quotient.mk J(hε,k,m) a = x k m := by
  choose f hf using fun k m => Ideal.Quotient.mk_surjective (x k m)
  have hc {i j m n : ℕ} (hi : i ≤ j) (hm : m ≤ n) : f i m - f j n ∈ J(hε,i,m) := by
    rw [← Ideal.Quotient.eq, hf, ← hx hi hm, ← hf j n, Ideal.Quotient.factor_mk]
  have he (a : Ainf) (k m : ℕ) : Ideal.Quotient.mk J(hε,k,m) a = x k m ↔
      f k m - a ∈ J(hε,k,m) := by
    rw [← hf k m, eq_comm, Ideal.Quotient.eq]
  simp only [he]
  exact period_lift_reps p C ε hε f hc

/-- The Witt ring is complete and separated for the actual completion
ideal `(p,ξ)` of the period comparison. -/
theorem period_isAdicComplete (hε : IsRootSystem p C ε) :
    IsAdicComplete (Ideal.span {(p : Ainf), xi p C ε hε}) Ainf := by
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · refine ⟨fun x hx => ?_⟩
    have hu := period_lift_reps p C ε hε (fun _ _ => x) (fun _ _ => by
      rw [sub_self]
      exact zero_mem _)
    apply hu.unique
    · intro k m
      rw [sub_self]
      exact zero_mem _
    · intro k m
      exact (periodIdeal_bounds p C ε hε k m).1
        (SModEq.ideal_smul_top_iff_sub_mem.mp (hx (k + m)))
  · refine ⟨fun f hf => ?_⟩
    obtain ⟨a, ha, -⟩ := period_lift_reps p C ε hε (fun k m => f (k + m))
      fun {i j m n} hi hm => (periodIdeal_bounds p C ε hε i m).1
        (SModEq.ideal_smul_top_iff_sub_mem.mp (hf (Nat.add_le_add hi hm)))
    refine ⟨a, fun n => (hf (Nat.le_add_right n n)).trans ?_⟩
    rw [SModEq.ideal_smul_top_iff_sub_mem]
    simpa only [min_self] using (periodIdeal_bounds p C ε hε n n).2 (ha n n)

end Masullo.ADII.Scholze
