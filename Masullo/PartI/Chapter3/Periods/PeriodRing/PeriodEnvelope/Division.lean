module

public import TauCeti.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Ideal.Span.Pair

/-! Adic estimates for the two completions in ADII Theorem 9.2.1, p. 24.
In the absence of noetherian hypotheses we check directly that division
by the denominator is continuous, also after completion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open RingTheory.Sequence
open scoped Pointwise
variable {B : Type*} [CommRing B] {I : Ideal B} {a b : B}

/-- Division by d on its image with the subspace I-adic topology is
uniformly continuous. In a separated ring this implies regularity. -/
@[expose] def DivisionBound (I : Ideal B) (d : B) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ z, d * z ∈ I ^ m → z ∈ I ^ n

/-- The estimate is unchanged by passing to cofinal powers. -/
theorem DivisionBound.cofinal (hd : DivisionBound I a) {J : Ideal B} (hi : I ≤ J)
    {k : ℕ} (hj : J ^ k ≤ I) : DivisionBound J a := by
  intro n
  obtain ⟨m, hm⟩ := hd n
  refine ⟨k * m, fun z hz => Ideal.pow_right_mono hi n (hm z ?_)⟩
  rw [pow_mul] at hz
  exact Ideal.pow_right_mono hj m hz

/-- The same division estimate passes to the adic completion by approximation. -/
theorem DivisionBound.completion (hd : DivisionBound I a) (fg : I.FG) :
    let i := algebraMap B (AdicCompletion I B)
    DivisionBound (I.map i) (i a) := by
  intro i n
  obtain ⟨m, hm⟩ := hd n
  refine ⟨m, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg (max m n) z
  rw [Ideal.map_pow] at hw
  have he : i (a * w) ∈ (I ^ m).map i := by
    rw [map_mul, Ideal.map_pow]
    have hsub := (I.map i ^ m).mul_mem_left (i a) (Ideal.pow_le_pow_right (le_max_left m n) hw)
    rw [mul_sub] at hsub
    have he := (I.map i ^ m).sub_mem hz hsub
    rw [sub_sub_cancel] at he
    exact he
  have hw' := hm w ((AdicCompletion.algebraMap_mem_map_pow_iff (I := I) m).mp he)
  have hi : i w ∈ I.map i ^ n := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hw'
  have hz' := (I.map i ^ n).add_mem (Ideal.pow_le_pow_right (le_max_right m n) hw) hi
  rw [sub_add_cancel] at hz'
  exact hz'

/-- A separated ideal of definition makes the estimated factor regular. -/
theorem DivisionBound.regular (hd : DivisionBound I a) [IsHausdorff I B] : IsRegular a := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  change a * x = a * y at hxy
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  obtain ⟨m, hm⟩ := hd n
  exact hm _ (by rw [mul_sub, hxy, sub_self]; exact Ideal.zero_mem _)

/-- Divisibility at all finite precisions implies divisibility in the complete
ring. The preimages form a Cauchy sequence by the division estimate. -/
theorem DivisionBound.dvd (hd : DivisionBound I a) [IsAdicComplete I B] {x : B}
    (hx : ∀ n : ℕ, ∃ y, x - a * y ∈ I ^ n) : a ∣ x := by
  choose r hr using hd
  let N (n : ℕ) := max n ((Finset.range (n + 1)).sup r)
  have hN (m n : ℕ) (hmn : m ≤ n) : r m ≤ N n :=
    (Finset.le_sup (f := r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))).trans (le_max_right _ _)
  choose f hf using fun n => hx (N n)
  have hC : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (I ^ m • ⊤ : Ideal B)] := by
    intro m n hmn
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    apply hr m
    rw [mul_sub]
    have he := (I ^ r m).sub_mem (Ideal.pow_le_pow_right (hN m n hmn) (hf n))
      (Ideal.pow_le_pow_right (hN m m le_rfl) (hf m))
    rw [sub_sub_sub_cancel_left] at he
    exact he
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := I) f hC
  refine ⟨y, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  specialize hy n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hy ⊢
  have h₁ : x - a * f n ∈ I ^ n := Ideal.pow_le_pow_right (le_max_left _ _) (hf n)
  have h₂ := (I ^ n).mul_mem_left a hy
  rw [mul_sub] at h₂
  simpa only [sub_add_sub_cancel] using (I ^ n).add_mem h₁ h₂

section Pair

private theorem cancel_mod_pow (h : IsSMulRegular (QuotSMulTop a B) b)
    {x : B} (hx : b * x ∈ Ideal.span {a}) : x ∈ Ideal.span {a} := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at h
  exact h x hx

private theorem bound_of_cancel (h : ∀ n : ℕ, IsSMulRegular (QuotSMulTop (a ^ n) B) b) :
    DivisionBound (Ideal.span {a, b}) b := by
  intro n
  refine ⟨n + (n+1), fun z hz => ?_⟩
  have hm := Ideal.span_pair_pow_add_le_span_pow_pair a b n (n+1) hz
  rw [Ideal.span_insert] at hm
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hz' : z - b ^ n * w ∈ Ideal.span {a ^ n} := by
    apply cancel_mod_pow (h n)
    rw [mul_sub, ← mul_assoc, ← pow_succ', ← he, add_sub_cancel_right]
    exact hx
  apply Ideal.span_pow_pair_le_span_pair_pow a b n
  rw [Ideal.span_insert]
  exact Submodule.mem_sup.mpr ⟨_, hz', _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ w),
    sub_add_cancel _ _⟩

/-- The second member of a weakly regular pair has the division estimate,
even if it is only regular modulo the first member. -/
theorem divisionBound_second (h : IsWeaklyRegular B [a, b]) :
    DivisionBound (Ideal.span {a, b}) b :=
  bound_of_cancel fun n => by simpa only [pow_one] using h.isSMulRegular_quotSMulTop_pow n 1

/-- A weakly regular pair (a,b) becomes weakly regular in the order (b,a)
after joint completion. -/
theorem completion_pair_swap (h : IsWeaklyRegular B [a, b]) :
    let J := Ideal.span {b, a}
    let i := algebraMap B (AdicCompletion J B)
    IsWeaklyRegular (AdicCompletion J B) [i b, i a] := by
  intro J i
  have fg : J.FG := Submodule.fg_span (Set.toFinite _)
  have hc : IsAdicComplete (J.map i) (AdicCompletion J B) :=
    AdicCompletion.isAdicComplete_self _ fg
  have hb : DivisionBound J b := by
    rw [show J = Ideal.span {a, b} from Ideal.span_pair_comm]
    exact divisionBound_second h
  have hd := hb.completion fg
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨hd.regular.left.isSMulRegular, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hz
  change i a * z = i b * w at hw
  apply Ideal.mem_span_singleton.mpr
  apply hd.dvd
  intro n
  let k := 1 + (n + 1)
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg k z
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg k w
  have hxy : a * x - b * y ∈ J ^ k := by
    apply (AdicCompletion.algebraMap_mem_map_pow_iff (I := J) k).mp
    have hh := ((J ^ k).map i).sub_mem (((J ^ k).map i).mul_mem_left (i b) hy)
      (((J ^ k).map i).mul_mem_left (i a) hx)
    rw [mul_sub, mul_sub, hw, sub_sub_sub_cancel_left] at hh
    rw [map_sub, map_mul, map_mul]
    exact hh
  have ha := Ideal.span_pair_pow_add_le_span_pow_pair b a 1 (n+1) hxy
  rw [pow_one, Ideal.span_insert] at ha
  obtain ⟨c, hc', d, hd', he⟩ := Submodule.mem_sup.mp ha
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hd'
  have ha' : IsSMulRegular (QuotSMulTop b B) a := by
    have hs := h.isSMulRegular_quotSMulTop_pow_swap 1 1
    rw [pow_one, pow_one] at hs
    exact hs
  have hx' : x - a ^ n * t ∈ Ideal.span {b} := by
    apply cancel_mod_pow ha'
    rw [mul_sub, ← mul_assoc, ← pow_succ', ← sub_add_cancel (a * x) (b * y), ← he,
      add_right_comm, add_sub_cancel_right]
    exact (Ideal.span {b}).add_mem hc' (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton.mp hx'
  refine ⟨i t', ?_⟩
  have hi : i a ^ n * i t ∈ J.map i ^ n := by
    apply Ideal.mul_mem_right
    exact Ideal.pow_mem_pow (Ideal.mem_map_of_mem i (Ideal.subset_span
      (Set.mem_insert_of_mem _ rfl))) n
  have hx₀ : z - i x ∈ J.map i ^ n := by
    rw [Ideal.map_pow] at hx
    exact Ideal.pow_le_pow_right (by dsimp only [k]; omega : n ≤ k) hx
  rw [← map_mul, ← ht', map_sub, map_mul, map_pow, ← sub_add]
  exact (J.map i ^ n).add_mem hx₀ hi

end Pair

end Masullo.ADII.Scholze.PeriodEnvelope
