module

public import Masullo.PartIV.Chapter1.LocalChartTower
import Masullo.PartIV.Chapter1.LocalChartWeights_Imports

/-! Complete IV.1.4 (2026-12-13), annuli, rational weights and Laurent coefficients (pp. 385–387). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace LocalChart

variable {H : Type u} [Field H] [NumberField H] {v : ChartPlace H}

/-- Paper: Complete IV.1.4.2, pp. 385, 387. A finite scalar extension of K,
with normalized discrete valuation, ramification index and chosen uniformizer.
The trivial extension gives the original charts. -/
structure CoeffField (v : ChartPlace H) where
  L : Type u
  [field : Field L]
  [algebra : Algebra (v.w.adicCompletion H) L]
  [finite : FiniteDimensional (v.w.adicCompletion H) L]
  [valued : Valued L (WithZero (Multiplicative ℤ))]
  [complete : CompleteSpace L]
  e : ℕ+
  extends_val : ∀ x, Valued.v (algebraMap (v.w.adicCompletion H) L x) =
    Valued.v x ^ (e : ℕ)
  uniformizer : L
  normalized : Valued.v uniformizer = WithZero.exp (-1 : ℤ)

attribute [instance] CoeffField.field CoeffField.algebra CoeffField.finite CoeffField.valued
  CoeffField.complete

/-- The original field K, with e = 1. -/
@[expose] def baseField (v : ChartPlace H) : CoeffField v where
  L := v.w.adicCompletion H
  e := 1
  extends_val _ := (pow_one _).symm
  uniformizer := v.π
  normalized := v.uniformizer

/-- Paper: Complete IV.1.4.2, pp. 385, 387. The additive order relative to π,
dividing the order upstairs by e. Weight conditions always exclude zero. -/
@[expose] def ord (D : CoeffField v) (x : D.L) : ℚ :=
  -((WithZero.log (Valued.v x) : ℤ) : ℚ) / (D.e : ℚ)

/-- Paper: Complete IV.1.4.2, p. 385. The normalization survives finite base change. -/
theorem ord_pi (D : CoeffField v) :
    ord D (algebraMap (v.w.adicCompletion H) D.L v.π) = 1 := by
  have he : (D.e : ℚ) ≠ 0 := by exact_mod_cast D.e.ne_zero
  rw [ord, D.extends_val, v.uniformizer, WithZero.log_pow, WithZero.log_exp,
    nsmul_eq_mul, mul_neg_one, Int.cast_neg, Int.cast_natCast, neg_neg, div_self he]

/-- Integrality is read in the valuation ring of the extended field. -/
theorem integral_iff (D : CoeffField v) (x : D.L) (hx : x ≠ 0) :
    Valued.v x ≤ 1 ↔ 0 ≤ ord D x := by
  have he : 0 < (D.e : ℚ) := by exact_mod_cast D.e.pos
  rw [ord, le_div_iff₀ he, zero_mul, neg_nonneg, Int.cast_nonpos,
    WithZero.log_le_iff_le_exp (Valued.v.ne_zero_iff.mpr hx), WithZero.exp_zero]

/-- Paper: Complete (IV.1.4.2.1), p. 385. Integral end of the puncture U_N.
The arguments are the absolute values of t and π respectively. -/
@[expose] def InU (N : ℕ) (t π : ℝ) : Prop :=
  1 < N ∧ 0 < t ∧ t < 1 ∧ 0 ≤ π ∧ π ≤ t ^ N

/-- Paper: Complete (IV.1.4.2.1), p. 385. U_{N,M} also has a lower bound on |π|. -/
@[expose] def InClosed (N M : ℕ) (t π : ℝ) : Prop :=
  InU N t π ∧ N < M ∧ t ^ M ≤ π

/-- Paper: Complete IV.1.4.2, p. 387. Every U_N contains the special point. -/
theorem inU_zero {N : ℕ} (hN : 1 < N) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    InU N t 0 := ⟨hN, ht, ht', le_rfl, (pow_pos ht _).le⟩

/-- Paper: Complete IV.1.4.2, p. 387. Every closed band avoids π = 0. -/
theorem InClosed.pos {N M : ℕ} {t π : ℝ} (h : InClosed N M t π) :
    0 < π := (pow_pos h.1.2.1 M).trans_le h.2.2

/-- Paper: Complete IV.1.4.2, p. 386. The positive rational endpoints are
weights for π when the weight of t is one. No upper endpoint means U_N. -/
inductive Band where
  | integral (N : ℕ) (hN : 1 < N)
  | mixed (a b : ℚ) (ha : 0 < a) (hab : a < b)

/-- The integer bands of (IV.1.4.2.1). -/
@[expose] def closed (N M : ℕ) (hN : 1 < N) (hM : N < M) : Band :=
  .mixed N M (by exact_mod_cast (Nat.zero_lt_one.trans hN)) (by exact_mod_cast hM)

/-- Paper: Complete IV.1.4.2, p. 386. The two rational inequalities are
cleared of denominators to include arbitrary real-valued absolute values. -/
@[expose] def Band.contains (t π : ℝ) : Band → Prop
  | .integral N _ => InU N t π
  | .mixed a b _ _ => 0 < t ∧ t < 1 ∧ 0 < π ∧
      π ^ a.den ≤ t ^ a.num.toNat ∧ t ^ b.num.toNat ≤ π ^ b.den

/-- The two descriptions agree at integral endpoints. -/
theorem closed_contains (N M : ℕ) (hN : 1 < N) (hM : N < M) (t π : ℝ) :
    (closed N M hN hM).contains t π ↔ InClosed N M t π := by
  simp only [closed, Band.contains, Rat.den_natCast, Rat.num_natCast, Int.toNat_natCast, pow_one]
  exact ⟨fun h ↦ ⟨⟨hN, h.1, h.2.1, h.2.2.1.le, h.2.2.2.1⟩, hM, h.2.2.2.2⟩,
    fun h ↦ ⟨h.1.2.1, h.1.2.2.1, h.pos, h.1.2.2.2.2, h.2.2⟩⟩

/-- Paper: Complete IV.1.4.2, p. 386. All positive rational bands are needed
away from π = 0. The integer bands alone need not cover the disc. -/
theorem exists_band {t π : ℝ} (ht : 0 < t) (ht' : t < 1) (hπ : 0 ≤ π) (hπ' : π < 1) :
    ∃ B : Band, B.contains t π := by
  rcases hπ.eq_or_lt with rfl | hπ₀
  · exact ⟨.integral 2 (by decide), inU_zero (by decide) ht ht'⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht hπ'
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hπ₀ ht'
  have hn₁ : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm₁ : (1 : ℚ) < ((m + 2 : ℕ) : ℚ) := by
    exact_mod_cast (show 1 < m + 2 by omega)
  refine ⟨.mixed (((n + 1 : ℕ) : ℚ)⁻¹) (m + 2 : ℕ)
    (inv_pos.mpr (zero_lt_one.trans_le hn₁)) ((inv_le_one_of_one_le₀ hn₁).trans_lt hm₁),
    ht, ht', hπ₀, ?_, ?_⟩
  · simpa only [Rat.inv_natCast_den_of_pos (Nat.succ_pos n),
      Rat.inv_natCast_num_of_pos (Nat.succ_pos n), Int.toNat_one, pow_one] using
      (pow_le_pow_of_le_one hπ₀.le hπ'.le (Nat.le_succ n)).trans hn.le
  · simpa only [Rat.num_natCast, Int.toNat_natCast, Rat.den_natCast, pow_one] using
      (pow_le_pow_of_le_one ht.le ht'.le (Nat.le_add_right m 2)).trans hm.le

/-- Paper: Complete IV.1.4.2, p. 385. The additive group ℤ[1/p] in ℚ. -/
@[expose] def exponents (p : ℕ) : AddSubgroup ℚ :=
  AddSubgroup.closure (Set.range fun n : ℕ ↦ ((p : ℚ) ^ n)⁻¹)

/-- Paper: Complete IV.1.4.2, p. 385. The exponent 1/p^n of a division root. -/
@[expose] def rootIndex (p n : ℕ) : exponents p :=
  ⟨((p : ℚ) ^ n)⁻¹, AddSubgroup.subset_closure ⟨n, rfl⟩⟩

/-- Characterization by a single power of p in the denominator. -/
theorem mem_exponents {p : ℕ} (hp : p.Prime) (i : ℚ) :
    i ∈ exponents p ↔ ∃ (n : ℕ) (m : ℤ), i * (p : ℚ) ^ n = m := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · intro hi
    rw [exponents] at hi
    induction hi using AddSubgroup.closure_induction with
    | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        exact ⟨n, 1, by rw [inv_mul_cancel₀ (pow_ne_zero _ hpq), Int.cast_one]⟩
    | zero => exact ⟨0, 0, by rw [zero_mul, Int.cast_zero]⟩
    | add x y _ _ hx hy =>
        obtain ⟨n, m, hm⟩ := hx
        obtain ⟨k, l, hl⟩ := hy
        have hx' : x * (p : ℚ) ^ (n + k) = (m : ℚ) * (p : ℚ) ^ k := by
          rw [pow_add, ← mul_assoc, hm]
        have hy' : y * (p : ℚ) ^ (n + k) = (l : ℚ) * (p : ℚ) ^ n := by
          rw [Nat.add_comm n k, pow_add, ← mul_assoc, hl]
        refine ⟨n + k, m * (p : ℤ) ^ k + l * (p : ℤ) ^ n, ?_⟩
        simp only [add_mul, hx', hy', Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    | neg x _ hx =>
        obtain ⟨n, m, hm⟩ := hx
        exact ⟨n, -m, by rw [neg_mul, hm, Int.cast_neg]⟩
  · rintro ⟨n, m, hm⟩
    have hi := (eq_div_iff (pow_ne_zero n hpq)).mpr hm
    rw [hi, div_eq_mul_inv, ← zsmul_eq_mul]
    exact (exponents p).zsmul_mem (rootIndex p n).property m

variable {D : CoeffField v}

/-- Paper: Complete (IV.1.4.2.2), p. 385. The weight i + r v_π(a_i) at a
nonzero coefficient. -/
@[expose] def weight (D : CoeffField v) (r : ℚ) (i : exponents v.p) (a : D.L) : ℚ :=
  i.val + r * ord D a

/-- Paper: Complete (IV.1.4.2.2), p. 385. Escape to +∞ off finite sets of
nonzero coefficients, including accumulation of exponents in bounded intervals. -/
@[expose] def Converges (D : CoeffField v) (r : ℚ) (a : exponents v.p → D.L) : Prop :=
  ∀ c : ℚ, Set.Finite {i | a i ≠ 0 ∧ weight D r i (a i) ≤ c}

/-- Paper: Complete IV.1.4.2, pp. 385–386. Laurent coefficients on a chart.
The unbounded end requires integral coefficients and one convergence condition. -/
@[expose] def Expands (D : CoeffField v) (a : exponents v.p → D.L) : Band → Prop
  | .integral N _ => (∀ i, Valued.v (a i) ≤ 1) ∧ Converges D N a
  | .mixed l r _ _ => Converges D l a ∧ Converges D r a

/-- Paper: Complete IV.1.4.2, p. 387. Bound at one Gauss point. -/
@[expose] def BoundedAt (D : CoeffField v) (r c : ℚ) (a : exponents v.p → D.L) : Prop :=
  ∀ i, a i ≠ 0 → -c ≤ weight D r i (a i)

/-- The weight at any interior radius dominates the minimum at the endpoints. -/
theorem weight_min (D : CoeffField v) {l r x : ℚ} (hl : l ≤ x) (hr : x ≤ r)
    (i : exponents v.p) (a : D.L) :
    min (weight D l i a) (weight D r i a) ≤ weight D x i a := by
  rcases le_total 0 (ord D a) with h | h
  · exact (min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_right hl h) _)
  · exact (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_right hr h) _)

/-- Paper: Complete IV.1.4.2, p. 386. Restriction to intermediate radii. -/
theorem Converges.between {a : exponents v.p → D.L} {l r x : ℚ}
    (hl : Converges D l a) (hr : Converges D r a) (hx : l ≤ x) (hx' : x ≤ r) :
    Converges D x a := by
  intro c
  apply ((hl c).union (hr c)).subset
  intro i hi
  rcases min_le_iff.mp ((weight_min D hx hx' i (a i)).trans hi.2) with h | h
  · exact Or.inl ⟨hi.1, h⟩
  · exact Or.inr ⟨hi.1, h⟩

/-- Increasing the weight of π preserves convergence for integral coefficients. -/
theorem Converges.of_integral {a : exponents v.p → D.L} {l r : ℚ}
    (hl : Converges D l a) (ha : ∀ i, Valued.v (a i) ≤ 1) (h : l ≤ r) :
    Converges D r a := by
  intro c
  apply (hl c).subset
  intro i hi
  have ho := (integral_iff D _ hi.1).mp (ha i)
  exact ⟨hi.1, (add_le_add_right (mul_le_mul_of_nonneg_right h ho) _).trans hi.2⟩

/-- Paper: Complete IV.1.4.2.2, p. 387. A fixed bound as M increases excludes
every negative coefficient order, also after ramified extension. -/
theorem integral_of_bounded (D : CoeffField v) (N : ℕ) (i : exponents v.p) (a : D.L)
    (ha : a ≠ 0) (c : ℚ) (h : ∀ M : ℕ, N < M → -c ≤ weight D M i a) :
    Valued.v a ≤ 1 := by
  apply (integral_iff D a ha).mpr
  by_contra! hneg
  obtain ⟨M, hm⟩ := exists_nat_gt (max (N : ℚ) ((i.val + c) / (-ord D a)))
  have hn : (N : ℚ) < M := (le_max_left _ _).trans_lt hm
  have hb := (div_lt_iff₀ (neg_pos.mpr hneg)).mp ((le_max_right _ _).trans_lt hm)
  have h' := h M (by exact_mod_cast hn)
  unfold weight at h'
  linarith

/-- Paper: Complete IV.1.4.2.2, p. 387. The common Laurent expansion on the
mixed bands extends across π = 0 with the same coefficients. -/
theorem expands_of_bounded (D : CoeffField v) (N : ℕ) (hN : 1 < N)
    (a : exponents v.p → D.L) (c : ℚ)
    (ha : ∀ M (hM : N < M), Expands D a (closed N M hN hM))
    (hb : ∀ M : ℕ, N < M → BoundedAt D M c a) :
    Expands D a (.integral N hN) := by
  refine ⟨fun i ↦ ?_, (ha (N + 1) (Nat.lt_succ_self N)).1⟩
  by_cases hi : a i = 0
  · rw [hi, map_zero]
    exact zero_le_one
  exact integral_of_bounded D N i (a i) hi c fun M hM ↦ hb M hM i hi

/-- Joint radius and nonzero fractional monomial check on both charts. -/
theorem band_witness (D : CoeffField v) :
    InU 2 (1/2) 0 ∧ InClosed 2 3 (1/2) (1/8) ∧
    ∃ a : exponents v.p → D.L, a (rootIndex v.p 1) = 1 ∧ a 0 = 0 ∧
      Expands D a (.integral 2 (by decide)) ∧
      ∀ M (hM : 2 < M), Expands D a (closed 2 M (by decide) hM) ∧ BoundedAt D M 0 a := by
  classical
  let j := rootIndex v.p 1
  have hj : 0 < j.val := by
    have hp : 0 < (v.p : ℚ) := by exact_mod_cast v.prime.pos
    exact inv_pos.mpr (pow_pos hp _)
  have hj0 : (0 : exponents v.p) ≠ j := fun h ↦ hj.ne (congrArg Subtype.val h)
  let a : exponents v.p → D.L := fun i ↦ if i = j then 1 else 0
  have ha : a j = 1 := ite_eq_left rfl
  have hs : ∀ i, a i ≠ 0 → i = j := fun i hi ↦ by
    by_contra h
    exact hi (ite_eq_right h)
  have hc (r : ℚ) : Converges D r a :=
    fun _ ↦ (Set.finite_singleton j).subset fun i hi ↦ hs i hi.1
  refine ⟨by norm_num [InU], by norm_num [InClosed, InU], a, ha, ite_eq_right hj0,
    ⟨?_, hc _⟩, fun M _ ↦ ⟨⟨hc _, hc _⟩, ?_⟩⟩
  · intro i
    by_cases h : a i = 0
    · rw [h, map_zero]
      exact zero_le_one
    rw [hs i h, ha, map_one]
  · intro i hi
    rw [hs i hi, ha, weight, ord, map_one, WithZero.log_one, Int.cast_zero,
      neg_zero, zero_div, mul_zero, add_zero]
    exact hj.le

end LocalChart

end Masullo.PartIV.Chapter1
