module

public import Masullo.PartIV.Chapter1.LocalChartWeights
import Masullo.PartIV.Chapter1.LocalChartAlgebra_Imports

/-! Complete IV.1.4 (2026-12-13), analytic Laurent algebras and bounded extension (pp. 385–387). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace LocalChart

variable {H : Type u} [Field H] [NumberField H] {v : ChartPlace H} {D : CoeffField v}

/-- Paper: Complete IV.1.4.2, pp. 385–386. Simultaneous Gauss bounds
at the defining endpoints. As c tends to minus infinity these give the topology. -/
@[expose] def Band.bound (D : CoeffField v) (a : exponents v.p → D.L) (c : ℚ) : Band → Prop
  | .integral N _ => BoundedAt D N c a
  | .mixed l r _ _ => BoundedAt D l c a ∧ BoundedAt D r c a

/-- Paper: Complete (IV.1.4.2.2), pp. 385–386. A presentation of the chart
ring by *all* and only the convergent Laurent series. Both the convolution
sum and the endpoint topology are specified, as is the map from B. -/
structure LaurentChart (D : CoeffField v) (B : Band) where
  test : UniformTateTest (𝓞 H)
  plus : test.plus = Huber.powerBoundedSubring test.carrier
  coeff : test.carrier →+ (exponents v.p → D.L)
  unique : Function.Injective coeff
  range : ∀ a, a ∈ Set.range coeff ↔ Expands D a B
  one : ∀ i, coeff 1 i = if i.val = 0 then 1 else 0
  constants : ∀ b i, coeff (test.algebraMapB b) i =
    if i.val = 0 then algebraMap (v.w.adicCompletion H) D.L
      (algebraMap (𝓞 H) (v.w.adicCompletion H) b) else 0
  convolution : ∀ x y i, HasSum (fun j ↦ coeff x j * coeff y (i - j)) (coeff (x * y) i)
  topology : ∀ U : Set test.carrier, U ∈ nhds (0 : test.carrier) ↔
    ∃ c : ℚ, ∀ x, B.bound D (coeff x) c → x ∈ U

variable {B : Band} (A : LaurentChart D B)

/-- Paper: Complete IV.1.4.2, p. 386. A function satisfies the endpoint conditions. -/
theorem LaurentChart.expands (x : A.test.carrier) : Expands D (A.coeff x) B :=
  (A.range _).mp ⟨x, rfl⟩

/-- Paper: Complete IV.1.4.2, p. 386. A convergent expansion gives exactly one function. -/
theorem LaurentChart.existsUnique_of_expands (a : exponents v.p → D.L) (ha : Expands D a B) :
    ∃! x, A.coeff x = a := by
  obtain ⟨x, hx⟩ := (A.range a).mpr ha
  exact ⟨x, hx, fun y hy ↦ A.unique (hy.trans hx.symm)⟩

/-- Paper: Complete IV.1.4.2, p. 386. An element is determined coefficientwise. -/
theorem LaurentChart.ext {x y : A.test.carrier} (h : ∀ i, A.coeff x i = A.coeff y i) :
    x = y := A.unique (funext h)

section

universe w

variable {H : Type w} [Field H] [NumberField H] {v : ChartPlace H} {D : CoeffField v}

private def endpoints (B : Band) : Finset ℚ :=
  Band.rec (fun N _ ↦ {(N : ℚ)}) (fun l r _ _ ↦ {l, r}) B

private theorem endpoint_pos {B : Band} {r : ℚ} (hr : r ∈ endpoints B) : 0 < r := by
  cases B with
  | integral N hN =>
    simp only [endpoints, Finset.mem_singleton] at hr
    rw [hr]
    exact_mod_cast Nat.zero_lt_one.trans hN
  | mixed l u hl hlu =>
    simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hl
    · exact hl.trans hlu

private def integralCoefficient (b : D.L) (B : Band) : Prop :=
  Band.rec (fun _ _ ↦ Valued.v b ≤ 1) (fun _ _ _ _ ↦ True) B

private theorem expands_iff_endpoints {a : exponents v.p → D.L} {B : Band} :
    Expands D a B ↔ (∀ i, integralCoefficient (a i) B) ∧ ∀ r ∈ endpoints B, Converges D r a := by
  cases B <;> simp only [Expands, endpoints, integralCoefficient, Finset.mem_singleton, forall_eq,
    Finset.forall_mem_insert, implies_true, true_and]

private theorem bound_iff_endpoints {a : exponents v.p → D.L} {B : Band} {c : ℚ} :
    B.bound D a c ↔ ∀ r ∈ endpoints B, BoundedAt D r c a := by
  cases B with
  | integral N _ =>
    show BoundedAt D N c a ↔ _
    simp only [endpoints, Finset.mem_singleton, forall_eq]
  | mixed l r _ _ =>
    show (BoundedAt D l c a ∧ BoundedAt D r c a) ↔ _
    simp only [endpoints, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

end

/-- Paper: Complete IV.1.4.2, p. 386. Finite Laurent polynomials are dense. -/
theorem LaurentChart.dense :
    Dense {x : A.test.carrier | (Function.support (A.coeff x)).Finite} := by
  classical
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hshift : (fun y : A.test.carrier ↦ x - y) ⁻¹' U ∈ nhds 0 := by
    have hc : Continuous (fun y : A.test.carrier ↦ x - y) :=
      continuous_const.sub continuous_id
    apply hc.continuousAt.preimage_mem_nhds
    rwa [sub_zero]
  obtain ⟨c, hc⟩ := (A.topology _).mp hshift
  have ha := expands_iff_endpoints.mp (A.expands x)
  let S := ⋃ r ∈ (endpoints B : Set ℚ), {i | A.coeff x i ≠ 0 ∧ weight D r i (A.coeff x i) ≤ -c}
  have hS : S.Finite := (endpoints B).finite_toSet.biUnion fun r hr ↦ ha.2 r hr (-c)
  let a := fun i ↦ if i ∈ S then A.coeff x i else 0
  have hsupport : (Function.support a).Finite := hS.subset fun i hi ↦ by
    by_contra hout
    exact hi (ite_eq_right hout)
  have he : Expands D a B := by
    refine expands_iff_endpoints.mpr ⟨?_, fun r _ c' ↦ hsupport.subset fun _ h ↦ h.1⟩
    intro i
    by_cases hi : i ∈ S
    · simpa only [a, ite_eq_left hi] using ha.1 i
    · cases B with
      | integral => simp only [a, ite_eq_right hi, integralCoefficient, map_zero, zero_le_one]
      | mixed => trivial
  obtain ⟨y, hy⟩ := (A.range a).mpr he
  refine ⟨y, ?_, ?_⟩
  · have hub := hc (x - y) (bound_iff_endpoints.mpr ?_)
    · simpa only [Set.mem_preimage, sub_sub_cancel] using hub
    intro r hr i hi
    rw [map_sub, Pi.sub_apply, hy] at hi ⊢
    by_cases his : i ∈ S
    · exact False.elim (hi (by simp only [a, ite_eq_left his, sub_self]))
    · simp only [a, ite_eq_right his, sub_zero] at hi ⊢
      exact le_of_not_ge fun hle ↦ his (Set.mem_biUnion hr ⟨hi, hle⟩)
  · rw [Set.mem_ofPred_eq, hy]
    exact hsupport

section

universe w

variable {H : Type w} [Field H] [NumberField H] {v : ChartPlace H} {D : CoeffField v}

private theorem gauss_base_gt_one : (1 : ℝ) < v.p := by exact_mod_cast v.prime.one_lt

open Classical in
private def termNorm (r : ℚ) (i : exponents v.p) (a : D.L) : ℝ :=
  if a = 0 then 0 else (v.p : ℝ) ^ (-(weight D r i a : ℝ))

private theorem termNorm_zero (r : ℚ) (i : exponents v.p) :
    termNorm (D := D) r i 0 = 0 := by rw [termNorm, ite_eq_left rfl]

private theorem termNorm_of_ne (r : ℚ) (i : exponents v.p) {a : D.L} (ha : a ≠ 0) :
    termNorm (D := D) r i a = (v.p : ℝ) ^ (-(weight D r i a : ℝ)) := ite_eq_right ha

private theorem termNorm_nonneg (r : ℚ) (i : exponents v.p) (a : D.L) :
    0 ≤ termNorm (D := D) r i a := by
  rw [termNorm]
  split
  · exact le_rfl
  · exact (Real.rpow_pos_of_pos (zero_lt_one.trans (gauss_base_gt_one (v := v))) _).le

private theorem termNorm_pos (r : ℚ) (i : exponents v.p) {a : D.L} (ha : a ≠ 0) :
    0 < termNorm (D := D) r i a := by
  rw [termNorm, ite_eq_right ha]
  exact Real.rpow_pos_of_pos (zero_lt_one.trans (gauss_base_gt_one (v := v))) _

private theorem termNorm_le_rpow (r : ℚ) (i : exponents v.p) (a : D.L) (c : ℚ) :
    termNorm (D := D) r i a ≤ (v.p : ℝ) ^ (c : ℝ) ↔
      (a ≠ 0 → -c ≤ weight D r i a) := by
  by_cases ha : a = 0
  · subst a
    simp only [termNorm_zero, ne_eq, not_true_eq_false, false_implies, iff_true]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans (gauss_base_gt_one (v := v))) _).le
  · rw [termNorm, ite_eq_right ha, Real.rpow_le_rpow_left_iff (gauss_base_gt_one (v := v))]
    rw [neg_le, ← Rat.cast_neg, Rat.cast_le]
    exact ⟨fun h _ ↦ h, fun h ↦ h ha⟩

private theorem termNorm_mono_valuation {r : ℚ} (hr : 0 < r) (i : exponents v.p)
    {a b : D.L} (h : Valued.v a ≤ Valued.v b) :
    termNorm (D := D) r i a ≤ termNorm (D := D) r i b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [termNorm_zero]
    exact termNorm_nonneg r i b
  have hva := (Valued.v.ne_zero_iff).mpr ha
  have hvb := ne_of_gt ((pos_iff_ne_zero.mpr hva).trans_le h)
  have hb := (Valued.v.ne_zero_iff).mp hvb
  have hl : (WithZero.log (Valued.v a) : ℤ) ≤ WithZero.log (Valued.v b) :=
    (WithZero.log_le_log hva hvb).mpr h
  have he : (0 : ℚ) < D.e := by exact_mod_cast D.e.pos
  have hord : ord D b ≤ ord D a :=
    div_le_div_of_nonneg_right (neg_le_neg (Int.cast_le.mpr hl)) he.le
  rw [termNorm, termNorm, ite_eq_right ha, ite_eq_right hb,
    Real.rpow_le_rpow_left_iff (gauss_base_gt_one (v := v)), neg_le_neg_iff, Rat.cast_le]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hord hr.le) _

private theorem termNorm_valuation_lt {r : ℚ} (hr : 0 < r) (i : exponents v.p)
    {a b : D.L} (h : termNorm (D := D) r i a < termNorm (D := D) r i b) :
    Valued.v a < Valued.v b :=
  lt_of_not_ge fun hge ↦ h.not_ge (termNorm_mono_valuation hr i hge)

private theorem termNorm_one (r : ℚ) : termNorm (D := D) r 0 (1 : D.L) = 1 := by
  simp only [termNorm, ite_eq_right one_ne_zero, weight, ZeroMemClass.coe_zero, ord, map_one,
    WithZero.log_one, Int.cast_zero, neg_zero, zero_div, mul_zero, add_zero, Rat.cast_zero,
    Real.rpow_zero]

private theorem termNorm_mul (r : ℚ) (i j : exponents v.p) (a b : D.L) :
    termNorm (D := D) r (i + j) (a * b) = termNorm (D := D) r i a * termNorm (D := D) r j b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul, termNorm_zero, termNorm_zero, zero_mul]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, termNorm_zero, termNorm_zero, mul_zero]
  have hw : weight D r (i + j) (a * b) = weight D r i a + weight D r j b := by
    simp only [weight, ord, AddSubgroup.coe_add, map_mul,
      WithZero.log_mul (Valued.v.ne_zero_iff.mpr ha) (Valued.v.ne_zero_iff.mpr hb), Int.cast_add]
    ring
  rw [termNorm, termNorm, termNorm, ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha,
    ite_eq_right hb, hw, Rat.cast_add, neg_add, Real.rpow_add
      (zero_lt_one.trans (gauss_base_gt_one (v := v)))]

/-- In the valuation topology, strict balls about zero are closed under summation. -/
private theorem valuation_sum_lt {ι : Type*} {f : ι → D.L} {b t : D.L} (ht : t ≠ 0)
    (hs : HasSum f b) (hf : ∀ i, Valued.v (f i) < Valued.v t) :
    Valued.v b < Valued.v t := by
  let vD := (Valued.v : Valuation D.L (WithZero (Multiplicative ℤ)))
  apply vD.restrict_lt_iff.mp
  refine (Valued.isClosed_ball D.L (vD.restrict t)).mem_of_tendsto hs
    (Filter.Eventually.of_forall fun s ↦ ?_)
  apply vD.restrict_lt_iff.mpr
  exact vD.map_sum_lt (vD.ne_zero_iff.mpr ht) fun i _ ↦ hf i

private theorem termNorm_sum_le {ι : Type*} {f : ι → D.L} {b : D.L} {r : ℚ} (hr : 0 < r)
    (i : exponents v.p) {c : ℝ} (hc : 0 ≤ c) (hs : HasSum f b)
    (hf : ∀ j, termNorm (D := D) r i (f j) ≤ c) :
    termNorm (D := D) r i b ≤ c := by
  by_contra! h
  have hb : b ≠ 0 := fun hb ↦ by
    rw [hb, termNorm_zero] at h
    exact h.not_ge hc
  exact lt_irrefl _ (valuation_sum_lt hb hs fun j ↦ termNorm_valuation_lt hr i ((hf j).trans_lt h))

private theorem termNorm_sum_lead {ι : Type*} {f : ι → D.L} {b : D.L} {r : ℚ} (hr : 0 < r)
    (i : exponents v.p) (j : ι) (hj : f j ≠ 0) (hs : HasSum f b)
    (hf : ∀ k, k ≠ j → termNorm (D := D) r i (f k) < termNorm (D := D) r i (f j)) :
    termNorm (D := D) r i b = termNorm (D := D) r i (f j) := by
  classical
  have hsub := hs.sub (hasSum_ite_eq j (f j))
  have hv := valuation_sum_lt hj hsub fun k ↦ by
    apply termNorm_valuation_lt hr i
    by_cases hk : k = j
    · subst k
      simpa only [Pi.sub_apply, ite_true, sub_self, termNorm_zero] using termNorm_pos r i hj
    · simpa only [Pi.sub_apply, ite_eq_right hk, sub_zero] using hf k hk
  have he := Valued.v.map_add_eq_of_lt_left hv
  rw [add_comm (f j), sub_add_cancel] at he
  exact le_antisymm (termNorm_mono_valuation hr i he.le)
    (termNorm_mono_valuation hr i he.ge)

/-- Escape of the weights gives an attained maximum, and only finitely many
nonzero coefficients can attain it. -/
private theorem exists_leading_term (r : ℚ) (a : exponents v.p → D.L)
    (ha : Converges D r a) (hn : a ≠ 0) :
    ∃ i, a i ≠ 0 ∧ (∀ j, termNorm (D := D) r j (a j) ≤ termNorm (D := D) r i (a i)) ∧
      ∀ j, j < i → termNorm (D := D) r j (a j) < termNorm (D := D) r i (a i) := by
  classical
  have hex : ∃ j, a j ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  obtain ⟨j, hj⟩ := hex
  let S := {k | a k ≠ 0 ∧ weight D r k (a k) ≤ weight D r j (a j)}
  have hS : S.Finite := ha _
  have hmem : j ∈ S := ⟨hj, le_rfl⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image hS.toFinset
    (fun k ↦ termNorm (D := D) r k (a k)) ⟨j, hS.mem_toFinset.mpr hmem⟩
  have hk0 := (hS.mem_toFinset.mp hk).1
  have hglob (l) : termNorm (D := D) r l (a l) ≤ termNorm (D := D) r k (a k) := by
    by_cases hl : l ∈ S
    · exact hmax l (hS.mem_toFinset.mpr hl)
    · have hle : termNorm (D := D) r l (a l) ≤ termNorm (D := D) r j (a j) := by
        rw [termNorm_of_ne r j hj]
        have hb (hne : a l ≠ 0) : -(-weight D r j (a j)) ≤ weight D r l (a l) :=
          le_of_not_ge fun h ↦ hl ⟨hne, by simpa only [neg_neg] using h⟩
        simpa only [Rat.cast_neg] using (termNorm_le_rpow r l (a l) (-weight D r j (a j))).mpr
          hb
      exact hle.trans (hmax j (hS.mem_toFinset.mpr hmem))
  let M := {l | termNorm (D := D) r l (a l) = termNorm (D := D) r k (a k)}
  have hM : M.Finite := by
    apply (ha (weight D r k (a k))).subset
    intro l hl
    have heq : termNorm (D := D) r l (a l) = termNorm (D := D) r k (a k) := hl
    have hl0 : a l ≠ 0 := fun hz ↦ by
      rw [hz, termNorm_zero] at heq
      exact (termNorm_pos r k hk0).ne' heq.symm
    rw [termNorm, termNorm, ite_eq_right hl0, ite_eq_right hk0] at heq
    have hw := (Real.rpow_le_rpow_left_iff (gauss_base_gt_one (v := v))).mp heq.ge
    exact ⟨hl0, by simpa only [neg_le_neg_iff, Rat.cast_le] using hw⟩
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image hM.toFinset (fun l ↦ l)
    ⟨k, hM.mem_toFinset.mpr rfl⟩
  have heq : termNorm (D := D) r l (a l) = termNorm (D := D) r k (a k) := hM.mem_toFinset.mp hl
  have hh (t) : termNorm (D := D) r t (a t) ≤ termNorm (D := D) r l (a l) :=
    heq.symm ▸ hglob t
  refine ⟨l, ?_, hh, fun t ht ↦ ?_⟩
  · intro h0
    rw [h0, termNorm_zero] at heq
    exact (termNorm_pos r k hk0).ne' heq.symm
  · apply lt_of_le_of_ne (hh t)
    intro ht'
    exact ht.not_ge (hmin t (hM.mem_toFinset.mpr (ht'.trans heq)))

private def gaussValue (r : ℚ) (a : exponents v.p → D.L) :=
  sSup (Set.range fun i ↦ termNorm (D := D) r i (a i))

private theorem gaussValue_zero (r : ℚ) : gaussValue (D := D) r 0 = 0 := by
  simp only [gaussValue, Pi.zero_apply, termNorm_zero, Set.range_const, csSup_singleton]

private theorem gaussValue_spec (r : ℚ) {a : exponents v.p → D.L} (ha : Converges D r a) :
    (∀ i, termNorm (D := D) r i (a i) ≤ gaussValue r a) ∧
      (∀ c, gaussValue r a ≤ c ↔ ∀ i, termNorm (D := D) r i (a i) ≤ c) := by
  rcases eq_or_ne a 0 with rfl | hn
  · simp only [gaussValue_zero, Pi.zero_apply, termNorm_zero, le_refl, implies_true, true_and,
      forall_const]
  obtain ⟨i, _, hi, _⟩ := exists_leading_term r a ha hn
  have hgreatest : IsGreatest (Set.range fun j ↦ termNorm (D := D) r j (a j))
      (termNorm (D := D) r i (a i)) := ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi j⟩
  rw [gaussValue, hgreatest.csSup_eq]
  exact ⟨hi, fun c ↦ ⟨fun h j ↦ (hi j).trans h, fun h ↦ h i⟩⟩

private theorem termNorm_add_le_max {r : ℚ} (hr : 0 < r) (i : exponents v.p) (a b : D.L) :
    termNorm (D := D) r i (a + b) ≤ max (termNorm (D := D) r i a) (termNorm (D := D) r i b) := by
  rcases le_total (Valued.v a) (Valued.v b) with h | h
  · exact (termNorm_mono_valuation hr i ((Valued.v.map_add a b).trans (max_eq_right h).le)).trans
      (le_max_right _ _)
  · exact (termNorm_mono_valuation hr i ((Valued.v.map_add a b).trans (max_eq_left h).le)).trans
      (le_max_left _ _)

private theorem termNorm_convolution_mul (r : ℚ) (i k : exponents v.p) (a b : D.L) :
    termNorm (D := D) r k (a * b) = termNorm (D := D) r i a * termNorm (D := D) r (k - i) b := by
  simpa only [add_sub_cancel] using termNorm_mul r i (k - i) a b

private theorem gaussValue_mul {B : Band} (A : LaurentChart D B) (r : ℚ) (hr : 0 < r)
    (hc : ∀ x, Converges D r (A.coeff x)) (x y : A.test.carrier) :
    gaussValue r (A.coeff (x * y)) = gaussValue r (A.coeff x) * gaussValue r (A.coeff y) := by
  let nx := gaussValue r (A.coeff x)
  let ny := gaussValue r (A.coeff y)
  have hx := (gaussValue_spec _ (hc x)).1
  have hy := (gaussValue_spec _ (hc y)).1
  have hx0 : 0 ≤ nx := (termNorm_nonneg r 0 (A.coeff x 0)).trans (hx 0)
  have hy0 : 0 ≤ ny := (termNorm_nonneg r 0 (A.coeff y 0)).trans (hy 0)
  refine le_antisymm ((gaussValue_spec _ (hc (x * y))).2 _ |>.mpr fun k ↦ ?_) ?_
  · refine termNorm_sum_le hr k (mul_nonneg hx0 hy0) (A.convolution x y k) fun i ↦ ?_
    rw [termNorm_convolution_mul r i]
    exact mul_le_mul (hx i) (hy (k - i)) (termNorm_nonneg r _ _) hx0
  · rcases eq_or_ne x 0 with rfl | hxne
    · simp only [map_zero, zero_mul, gaussValue_zero, le_refl]
    rcases eq_or_ne y 0 with rfl | hyne
    · simp only [map_zero, mul_zero, gaussValue_zero, le_refl]
    obtain ⟨i, hi, hix, hil⟩ := exists_leading_term r (A.coeff x) (hc x)
      (fun h ↦ hxne (A.unique (h.trans (map_zero A.coeff).symm)))
    obtain ⟨j, hj, hjy, hjl⟩ := exists_leading_term r (A.coeff y) (hc y)
      (fun h ↦ hyne (A.unique (h.trans (map_zero A.coeff).symm)))
    have hxi : nx = termNorm (D := D) r i (A.coeff x i) :=
      le_antisymm ((gaussValue_spec _ (hc x)).2 _ |>.mpr hix) (hx i)
    have hyj : ny = termNorm (D := D) r j (A.coeff y j) :=
      le_antisymm ((gaussValue_spec _ (hc y)).2 _ |>.mpr hjy) (hy j)
    have hleadNe : A.coeff x i * A.coeff y (i + j - i) ≠ 0 := by
      rw [add_sub_cancel_left]
      exact mul_ne_zero hi hj
    have hlead := termNorm_sum_lead hr (i + j) i hleadNe (A.convolution x y (i + j)) ?_
    · rw [add_sub_cancel_left, termNorm_mul, ← hxi, ← hyj] at hlead
      exact hlead ▸ (gaussValue_spec _ (hc (x * y))).1 (i + j)
    · intro k hk
      simp only [add_sub_cancel_left]
      rw [termNorm_convolution_mul r k]
      rw [termNorm_mul]
      rcases lt_or_gt_of_ne hk with hki | hik
      · exact (mul_le_mul_of_nonneg_left (hjy (i + j - k)) (termNorm_nonneg r _ _)).trans_lt
          (mul_lt_mul_of_pos_right (hil k hki) (termNorm_pos r j hj))
      · have hjk : i + j - k < j := sub_lt_iff_lt_add.mpr (add_lt_add_left hik j |>.trans_eq (add_comm k j))
        exact (mul_le_mul_of_nonneg_right (hix k) (termNorm_nonneg r _ _)).trans_lt
          (mul_lt_mul_of_pos_left (hjl _ hjk) (termNorm_pos r i hi))

private def gaussRingNorm {B : Band} (A : LaurentChart D B) (r : ℚ) (hr : 0 < r)
    (hc : ∀ x, Converges D r (A.coeff x)) : MulRingNorm A.test.carrier :=
  { toFun := fun x ↦ gaussValue r (A.coeff x)
    map_zero' := by rw [map_zero, gaussValue_zero]
    map_one' := by
      refine le_antisymm ((gaussValue_spec r (hc 1)).2 1 |>.mpr fun i ↦ ?_) ?_
      · rw [A.one]
        split
        · rename_i hi
          rw [show i = 0 from Subtype.ext hi, termNorm_one]
        · rw [termNorm_zero]
          exact zero_le_one
      · have h0 := (gaussValue_spec r (hc 1)).1 0
        rwa [A.one, ZeroMemClass.coe_zero, ite_eq_left rfl, termNorm_one] at h0
    map_mul' := gaussValue_mul A r hr hc
    add_le' := fun x y ↦ (gaussValue_spec r (hc (x + y))).2 _ |>.mpr fun i ↦ by
      rw [map_add, Pi.add_apply]
      refine (termNorm_add_le_max hr i _ _).trans (max_le ?_ ?_)
      · exact ((gaussValue_spec r (hc x)).1 i).trans
          (le_add_of_nonneg_right ((termNorm_nonneg r i _).trans ((gaussValue_spec r (hc y)).1 i)))
      · exact ((gaussValue_spec r (hc y)).1 i).trans
          (le_add_of_nonneg_left ((termNorm_nonneg r i _).trans ((gaussValue_spec r (hc x)).1 i)))
    neg' := fun x ↦ by
      have hneg (i) : termNorm (D := D) r i (A.coeff (-x) i) = termNorm (D := D) r i (A.coeff x i) := by
        have he : Valued.v (A.coeff (-x) i) = Valued.v (A.coeff x i) := by
          rw [map_neg, Pi.neg_apply, Valuation.map_neg]
        exact le_antisymm (termNorm_mono_valuation hr i he.le) (termNorm_mono_valuation hr i he.ge)
      simp only [gaussValue, hneg]
    eq_zero_of_map_eq_zero' := fun x hx ↦ by
      apply A.ext
      intro i
      rw [map_zero, Pi.zero_apply]
      by_contra h
      exact (termNorm_pos r i h).not_ge (((gaussValue_spec r (hc x)).1 i).trans_eq hx) }

end

section

open Filter

universe w

variable {H : Type w} [Field H] [NumberField H] {v : ChartPlace H} {D : CoeffField v}
  {B : Band}

private theorem endpoints_nonempty (B : Band) : (endpoints B).Nonempty := by
  cases B <;> simp only [endpoints, Finset.singleton_nonempty, Finset.insert_nonempty]

private theorem converges_bounded_below {r : ℚ} {a : exponents v.p → D.L} (ha : Converges D r a) :
    ∃ c : ℚ, BoundedAt D r c a := by
  let S := {i | a i ≠ 0 ∧ weight D r i (a i) ≤ 0}
  have hS : S.Finite := ha 0
  by_cases hne : hS.toFinset.Nonempty
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hS.toFinset (fun i ↦ weight D r i (a i)) hne
    refine ⟨-weight D r m (a m), fun i hi ↦ ?_⟩
    rw [neg_neg]
    by_cases hi' : weight D r i (a i) ≤ 0
    · exact hmin i (hS.mem_toFinset.mpr ⟨hi, hi'⟩)
    · exact (hS.mem_toFinset.mp hm).2.trans (le_of_not_ge hi')
  · refine ⟨0, fun i hi ↦ ?_⟩
    rw [neg_zero]
    contrapose! hne
    exact ⟨i, hS.mem_toFinset.mpr ⟨hi, hne.le⟩⟩

private theorem weight_mul_nonzero (r : ℚ) (i j : exponents v.p)
    {a b : D.L} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight D r (i + j) (a * b) = weight D r i a + weight D r j b := by
  simp only [weight, ord, AddSubgroup.coe_add, map_mul, WithZero.log_mul
    (Valued.v.ne_zero_iff.mpr ha) (Valued.v.ne_zero_iff.mpr hb), Int.cast_add]
  ring

private theorem finite_product_cutoff {r : ℚ} {a b : exponents v.p → D.L}
    (ha : Converges D r a) (hb : Converges D r b) (c : ℚ) :
    {p : exponents v.p × exponents v.p | a p.1 * b p.2 ≠ 0 ∧
      weight D r (p.1 + p.2) (a p.1 * b p.2) ≤ c}.Finite := by
  obtain ⟨ca, hca⟩ := converges_bounded_below ha
  obtain ⟨cb, hcb⟩ := converges_bounded_below hb
  apply ((ha (c + cb)).prod (hb (c + ca))).subset
  rintro ⟨i, j⟩ ⟨hne, hw⟩
  have hai := left_ne_zero_of_mul hne
  have hbj := right_ne_zero_of_mul hne
  rw [weight_mul_nonzero r i j hai hbj] at hw
  exact ⟨⟨hai, by linarith [hcb j hbj]⟩, ⟨hbj, by linarith [hca i hai]⟩⟩

private theorem exists_ball_radius (vD : Valuation D.L (WithZero (Multiplicative ℤ)))
    (γ : (vD : D.L →*₀ WithZero (Multiplicative ℤ)).ValueGroup₀ˣ) :
    ∃ t : D.L, t ≠ 0 ∧ vD.restrict t = γ.val := by
  obtain ⟨t, ht⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (vD : D.L →*₀ WithZero (Multiplicative ℤ)) γ.val
  have he : vD.restrict t = γ.val := (vD.restrict_def t).trans ht
  refine ⟨t, ?_, he⟩
  intro hz
  rw [hz, map_zero] at he
  exact γ.ne_zero he.symm

private theorem summable_cutoffs {ι : Type*} {r : ℚ} (hr : 0 < r) (k : exponents v.p)
    (f : ι → D.L) (hf : ∀ c, {i | f i ≠ 0 ∧ weight D r k (f i) ≤ c}.Finite) :
    Summable f := by
  let vD := (Valued.v : Valuation D.L (WithZero (Multiplicative ℤ)))
  let : NonarchimedeanRing D.L :=
    (Valued.toUniformSpace_eq D.L (WithZero (Multiplicative ℤ))).symm ▸
      vD.subgroups_basis.nonarchimedean
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine (Valued.hasBasis_nhds_zero D.L (WithZero (Multiplicative ℤ))).tendsto_right_iff.mpr ?_
  intro γ _
  obtain ⟨t, ht0, ht'⟩ := exists_ball_radius vD γ
  apply (hf (weight D r k t)).subset
  intro i hi
  have hrestrict : vD.restrict t ≤ vD.restrict (f i) := by
    rw [ht']
    exact le_of_not_gt hi
  have hv := vD.restrict_le_iff.mp hrestrict
  have hv0 := (pos_iff_ne_zero.mpr (vD.ne_zero_iff.mpr ht0)).trans_le hv
  have hh := (WithZero.log_le_log (vD.ne_zero_iff.mpr ht0) hv0.ne').mpr hv
  have hord : ord D (f i) ≤ ord D t :=
    div_le_div_of_nonneg_right (neg_le_neg (Int.cast_le.mpr hh)) (by positivity)
  exact ⟨vD.ne_zero_iff.mp hv0.ne',
    add_le_add_right (mul_le_mul_of_nonneg_left hord hr.le) _⟩

private theorem convergent_convolution_coefficients {r : ℚ} (hr : 0 < r) {a b : exponents v.p → D.L}
    (ha : Converges D r a) (hb : Converges D r b) (k : exponents v.p) :
    Summable fun i ↦ a i * b (k - i) := by
  apply summable_cutoffs hr k
  intro c
  let f : exponents v.p → exponents v.p × exponents v.p := fun i ↦ (i, k - i)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  apply ((finite_product_cutoff ha hb c).preimage hf.injOn).subset
  intro i hi
  exact ⟨hi.1, by simpa only [f, add_sub_cancel] using hi.2⟩

/-- Coefficientwise Cauchy multiplication preserves convergence at a positive endpoint. -/
private theorem converges_cauchy_product {r : ℚ} (hr : 0 < r) {a b : exponents v.p → D.L}
    (ha : Converges D r a) (hb : Converges D r b) :
    Converges D r (fun k ↦ ∑' i, a i * b (k - i)) := by
  intro c
  let P := {p : exponents v.p × exponents v.p | a p.1 * b p.2 ≠ 0 ∧
      weight D r (p.1 + p.2) (a p.1 * b p.2) ≤ c}
  apply ((finite_product_cutoff ha hb c).image (fun p ↦ p.1 + p.2)).subset
  intro k hk
  let f := fun i ↦ a i * b (k - i)
  have hsum : HasSum f (∑' i, f i) := (convergent_convolution_coefficients hr ha hb k).hasSum
  have hkn : (∑' i, f i) ≠ 0 := hk.1
  by_contra h
  refine lt_irrefl _ (valuation_sum_lt hkn hsum fun i ↦ ?_)
  have hv0 := Valued.v.ne_zero_iff.mpr hkn
  rcases eq_or_ne (f i) 0 with hh | hh
  · rw [hh, map_zero]
    exact pos_iff_ne_zero.mpr hv0
  · by_contra! hval
    have hlog := (WithZero.log_le_log hv0 (Valued.v.ne_zero_iff.mpr hh)).mpr hval
    have hord : ord D (f i) ≤ ord D (∑' i, f i) :=
      div_le_div_of_nonneg_right (neg_le_neg (Int.cast_le.mpr hlog)) (by positivity)
    have he : i + (k - i) = k := by abel
    have hw : weight D r k (f i) ≤ c :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hord hr.le) _).trans hk.2
    exact h ⟨(i, k - i), show (i, k - i) ∈ P from ⟨hh, he.symm ▸ hw⟩, he⟩

/-- For fixed total degree the third weight is bounded below, so a cutoff
on triples maps injectively into a finite cutoff on pairs. -/
private theorem summable_triple {r : ℚ} (hr : 0 < r) {a b d : exponents v.p → D.L}
    (ha : Converges D r a) (hb : Converges D r b) (hd : Converges D r d) (k : exponents v.p) :
    Summable (Function.uncurry fun i j ↦ a i * b (j - i) * d (k - j)) := by
  apply summable_cutoffs hr k
  intro c
  obtain ⟨m, hm⟩ := converges_bounded_below hd
  let f : exponents v.p × exponents v.p → exponents v.p × exponents v.p :=
    fun p ↦ (p.1, p.2 - p.1)
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [sub_left_inj.mp h]
  apply ((finite_product_cutoff ha hb (c + m)).preimage hf.injOn).subset
  rintro ⟨i, j⟩ ⟨hne, hw⟩
  dsimp only [Function.uncurry] at hne hw
  have h₁ := left_ne_zero_of_mul hne
  have h₂ := right_ne_zero_of_mul hne
  have he := weight_mul_nonzero r j (k - j) h₁ h₂
  rw [add_sub_cancel] at he
  rw [he] at hw
  refine ⟨h₁, ?_⟩
  dsimp only [f]
  rw [add_sub_cancel]
  linarith [hm (k - j) h₂]

private theorem finite_large_iff (r : ℚ) (a : exponents v.p → D.L) (c : ℚ) :
    {i | a i ≠ 0 ∧ weight D r i (a i) ≤ c} =
      {i | (v.p : ℝ) ^ (-(c : ℝ)) ≤ termNorm (D := D) r i (a i)} := by
  ext i
  simp only [Set.mem_ofPred_eq]
  rcases eq_or_ne (a i) 0 with hi | hi
  · rw [hi, termNorm_zero]
    simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_le]
    exact Real.rpow_pos_of_pos (zero_lt_one.trans gauss_base_gt_one) _
  · rw [termNorm_of_ne r i hi, Real.rpow_le_rpow_left_iff gauss_base_gt_one,
      neg_le_neg_iff, Rat.cast_le, and_iff_right hi]

/- The coefficient families form an additive subgroup. Convolution supplies their
multiplication. We equip this group with the endpoint norm only after proving the ring laws. -/
private def families (D : CoeffField v) (B : Band) : AddSubgroup (exponents v.p → D.L) where
  carrier := {a | Expands D a B}
  zero_mem' := by
    refine expands_iff_endpoints.mpr ⟨?_, fun r _ c ↦ ?_⟩
    · cases B <;> simp only [integralCoefficient, Pi.zero_apply, map_zero, zero_le_one,
        implies_true]
    · simp only [Pi.zero_apply, ne_eq, not_true_eq_false, false_and, Set.ofPred_false,
        Set.finite_empty]
  add_mem' := by
    intro a b ha hb
    obtain ⟨ia, ca⟩ := expands_iff_endpoints.mp ha
    obtain ⟨ib, cb⟩ := expands_iff_endpoints.mp hb
    refine expands_iff_endpoints.mpr ⟨fun i ↦ ?_, fun r hr c ↦ ?_⟩
    · cases B with
      | integral => exact (Valued.v.map_add _ _).trans (max_le (ia i) (ib i))
      | mixed => trivial
    · have h := (ca r hr c).union (cb r hr c)
      rw [finite_large_iff, finite_large_iff] at h
      rw [finite_large_iff]
      exact h.subset fun i hi ↦ le_max_iff.mp
        (le_trans hi (termNorm_add_le_max (endpoint_pos hr) i (a i) (b i)))
  neg_mem' := by
    intro a ha
    obtain ⟨ia, ca⟩ := expands_iff_endpoints.mp ha
    refine expands_iff_endpoints.mpr ⟨fun i ↦ ?_, fun r hr c ↦ ?_⟩
    · simpa only [Pi.neg_apply, integralCoefficient, Valuation.map_neg] using ia i
    · simpa only [Pi.neg_apply, neg_ne_zero, weight, ord, Valuation.map_neg] using ca r hr c

private def Series (D : CoeffField v) (B : Band) := ↥(families D B)

private instance seriesAdd : AddCommGroup (Series D B) :=
  inferInstanceAs (AddCommGroup (families D B))

private def cf : Series D B →+ (exponents v.p → D.L) := (families D B).subtype

private theorem cf_inj : Function.Injective (cf (D := D) (B := B)) :=
  fun _ _ h ↦ Subtype.ext h

private theorem cf_spec (x : Series D B) : Expands D (cf x) B := x.property

private theorem cf_converges (x : Series D B) {r : ℚ} (hr : r ∈ endpoints B) :
    Converges D r (cf x) := (expands_iff_endpoints.mp (cf_spec x)).2 r hr

private theorem product_expands (x y : Series D B) :
    Expands D (fun k ↦ ∑' i, cf x i * cf y (k - i)) B := by
  refine expands_iff_endpoints.mpr ⟨fun k ↦ ?_, fun r hr ↦
    converges_cauchy_product (endpoint_pos hr) (cf_converges x hr) (cf_converges y hr)⟩
  cases B with
  | mixed => trivial
  | integral N hN =>
    have hx := cf_spec x
    have hy := cf_spec y
    have hs := (convergent_convolution_coefficients
      (by exact_mod_cast Nat.zero_lt_one.trans hN : (0 : ℚ) < N) hx.2 hy.2 k).hasSum
    refine (Valued.isClosed_integer D.L).mem_of_tendsto hs (Eventually.of_forall fun s ↦ ?_)
    exact Valued.v.integer.sum_mem fun i _ ↦ Valued.v.integer.mul_mem (hx.1 i) (hy.1 _)

private instance seriesMul : Mul (Series D B) :=
  ⟨fun x y ↦ (⟨_, product_expands x y⟩ : ↥(families D B))⟩

private theorem cf_mul (x y : Series D B) (k : exponents v.p) :
    cf (x * y) k = ∑' i, cf x i * cf y (k - i) := rfl

private theorem cf_sum (x y : Series D B) (k : exponents v.p) :
    HasSum (fun i ↦ cf x i * cf y (k - i)) (cf (x * y) k) := by
  obtain ⟨r, hr⟩ := endpoints_nonempty B
  exact (convergent_convolution_coefficients (endpoint_pos hr)
    (cf_converges x hr) (cf_converges y hr) k).hasSum

private theorem series_assoc (x y z : Series D B) : x * y * z = x * (y * z) := by
  apply cf_inj
  funext k
  obtain ⟨r, hr⟩ := endpoints_nonempty B
  have hs := summable_triple (endpoint_pos hr) (cf_converges x hr) (cf_converges y hr)
    (cf_converges z hr) k
  simp only [cf_mul, ← tsum_mul_right, ← tsum_mul_left]
  rw [hs.tsum_comm]
  apply tsum_congr
  intro i
  rw [← (Equiv.subRight i).tsum_eq (fun j ↦ cf x i * (cf y j * cf z (k - i - j)))]
  apply tsum_congr
  intro j
  simp only [Equiv.subRight_apply, mul_assoc, sub_sub_sub_cancel_right]

private def monoTerm (D : CoeffField v) (B : Band) (i : exponents v.p)
    (a : D.L) (ha : Valued.v a ≤ 1) : Series D B := by
  let f := fun j : exponents v.p ↦ if j = i then a else 0
  have h : Expands D f B := by
    refine expands_iff_endpoints.mpr ⟨fun j ↦ ?_, fun r _ c ↦ ?_⟩
    · cases B with
      | mixed => trivial
      | integral =>
        show Valued.v (f j) ≤ 1
        simp only [f]
        split
        · exact ha
        · rw [map_zero]
          exact zero_le_one
    · exact (Set.finite_singleton i).subset fun j hj ↦
        Classical.byContradiction fun hn ↦ hj.1 (ite_eq_right hn)
  exact (⟨f, h⟩ : ↥(families D B))

private theorem cf_mono (i j : exponents v.p) (a : D.L) (ha : Valued.v a ≤ 1) :
    cf (monoTerm D B i a ha) j = if j = i then a else 0 := rfl

private instance seriesOne : One (Series D B) := ⟨monoTerm D B 0 1 (map_one _).le⟩

private theorem cf_one (i : exponents v.p) :
    cf (1 : Series D B) i = if i = 0 then 1 else 0 := rfl

private theorem series_comm (x y : Series D B) : x * y = y * x := by
  apply cf_inj
  funext k
  rw [cf_mul, cf_mul, ← (Equiv.subLeft k).tsum_eq (fun j ↦ cf y j * cf x (k - j))]
  exact tsum_congr fun i ↦ by rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

private theorem series_one_mul (x : Series D B) : 1 * x = x := by
  apply cf_inj
  funext k
  simp only [cf_mul, cf_one, ite_mul, zero_mul, one_mul, tsum_ite_eq, sub_zero]

private theorem series_distrib (x y z : Series D B) : x * (y + z) = x * y + x * z := by
  apply cf_inj
  funext k
  rw [map_add, Pi.add_apply]
  apply (cf_sum x (y + z) k).unique
  simpa only [map_add, Pi.add_apply, mul_add] using (cf_sum x y k).add (cf_sum x z k)

private instance seriesRing : CommRing (Series D B) where
  mul_assoc := series_assoc
  mul_comm := series_comm
  one_mul := series_one_mul
  mul_one x := (series_comm x 1).trans (series_one_mul x)
  left_distrib := series_distrib
  right_distrib x y z := by rw [series_comm, series_distrib, series_comm z x, series_comm z y]
  zero_mul x := cf_inj (by funext k; simp only [cf_mul, map_zero, Pi.zero_apply,
    zero_mul, tsum_zero])
  mul_zero x := cf_inj (by funext k; simp only [cf_mul, map_zero, Pi.zero_apply,
    mul_zero, tsum_zero])

/-- Multiplicativity on the concrete families, needed before the uniform Tate test
can be formed. The least exponents attaining the two maxima give the unique
dominant summand of their product at the sum of those exponents. -/
private theorem series_gauss_mul {r : ℚ} (h : r ∈ endpoints B) (x y : Series D B) :
    gaussValue r (cf (x * y)) = gaussValue r (cf x) * gaussValue r (cf y) := by
  have hr := endpoint_pos h
  have hc := fun z : Series D B ↦ cf_converges z h
  let nx := gaussValue r (cf x)
  let ny := gaussValue r (cf y)
  have hx := (gaussValue_spec _ (hc x)).1
  have hy := (gaussValue_spec _ (hc y)).1
  have hx0 : 0 ≤ nx := (termNorm_nonneg r 0 (cf x 0)).trans (hx 0)
  have hy0 : 0 ≤ ny := (termNorm_nonneg r 0 (cf y 0)).trans (hy 0)
  refine le_antisymm ((gaussValue_spec _ (hc (x * y))).2 _ |>.mpr fun k ↦ ?_) ?_
  · refine termNorm_sum_le hr k (mul_nonneg hx0 hy0) (cf_sum x y k) fun i ↦ ?_
    rw [termNorm_convolution_mul r i]
    exact mul_le_mul (hx i) (hy (k - i)) (termNorm_nonneg r _ _) hx0
  · rcases eq_or_ne x 0 with rfl | hxne
    · simp only [map_zero, zero_mul, gaussValue_zero, le_refl]
    rcases eq_or_ne y 0 with rfl | hyne
    · simp only [map_zero, mul_zero, gaussValue_zero, le_refl]
    obtain ⟨i, hi, hix, hil⟩ := exists_leading_term r (cf x) (hc x)
      (fun h ↦ hxne (cf_inj (h.trans (map_zero cf).symm)))
    obtain ⟨j, hj, hjy, hjl⟩ := exists_leading_term r (cf y) (hc y)
      (fun h ↦ hyne (cf_inj (h.trans (map_zero cf).symm)))
    have hxi : nx = termNorm (D := D) r i (cf x i) :=
      le_antisymm ((gaussValue_spec _ (hc x)).2 _ |>.mpr hix) (hx i)
    have hyj : ny = termNorm (D := D) r j (cf y j) :=
      le_antisymm ((gaussValue_spec _ (hc y)).2 _ |>.mpr hjy) (hy j)
    have hleadNe : cf x i * cf y (i + j - i) ≠ 0 := by
      rw [add_sub_cancel_left]
      exact mul_ne_zero hi hj
    have hlead := termNorm_sum_lead hr (i + j) i hleadNe (cf_sum x y (i + j)) ?_
    · rw [add_sub_cancel_left, termNorm_mul, ← hxi, ← hyj] at hlead
      exact hlead ▸ (gaussValue_spec _ (hc (x * y))).1 (i + j)
    · intro k hk
      simp only [add_sub_cancel_left]
      rw [termNorm_convolution_mul r k]
      rw [termNorm_mul]
      rcases lt_or_gt_of_ne hk with hki | hik
      · exact (mul_le_mul_of_nonneg_left (hjy (i + j - k)) (termNorm_nonneg r _ _)).trans_lt
          (mul_lt_mul_of_pos_right (hil k hki) (termNorm_pos r j hj))
      · have hjk : i + j - k < j :=
          sub_lt_iff_lt_add.mpr (add_lt_add_left hik j |>.trans_eq (add_comm k j))
        exact (mul_le_mul_of_nonneg_right (hix k) (termNorm_nonneg r _ _)).trans_lt
          (mul_lt_mul_of_pos_left (hjl _ hjk) (termNorm_pos r i hi))

private def bandNorm (x : Series D B) : ℝ :=
  (endpoints B).sup' (endpoints_nonempty B) fun r ↦ gaussValue r (cf x)

private theorem gauss_le_band (x : Series D B) {r : ℚ} (h : r ∈ endpoints B) :
    gaussValue r (cf x) ≤ bandNorm x :=
  Finset.le_sup' (fun s ↦ gaussValue s (cf x)) h

private theorem term_le_band (x : Series D B) {r : ℚ} (h : r ∈ endpoints B)
    (i : exponents v.p) : termNorm (D := D) r i (cf x i) ≤ bandNorm x :=
  ((gaussValue_spec r (cf_converges x h)).1 i).trans (gauss_le_band x h)

private theorem band_le (x : Series D B) {c : ℝ} :
    bandNorm x ≤ c ↔ ∀ r ∈ endpoints B, ∀ i, termNorm (D := D) r i (cf x i) ≤ c := by
  refine ⟨fun h _ hr i ↦ (term_le_band x hr i).trans h, fun h ↦ ?_⟩
  exact Finset.sup'_le _ _ fun r hr ↦ ((gaussValue_spec r (cf_converges x hr)).2 c).mpr (h r hr)

private theorem series_gauss_nonneg (x : Series D B) {r : ℚ} (h : r ∈ endpoints B) :
    0 ≤ gaussValue r (cf x) :=
  (termNorm_nonneg r 0 _).trans ((gaussValue_spec r (cf_converges x h)).1 0)

private theorem band_nonneg (x : Series D B) : 0 ≤ bandNorm x := by
  obtain ⟨r, hr⟩ := endpoints_nonempty B
  exact (series_gauss_nonneg x hr).trans (gauss_le_band x hr)

private theorem band_add (x y : Series D B) :
    bandNorm (x + y) ≤ max (bandNorm x) (bandNorm y) := by
  refine (band_le _).mpr fun r hr i ↦ ?_
  rw [map_add, Pi.add_apply]
  exact (termNorm_add_le_max (endpoint_pos hr) i _ _).trans
    (max_le_max (term_le_band x hr i) (term_le_band y hr i))

private def seriesNorm (D : CoeffField v) (B : Band) : RingNorm (Series D B) where
  toFun := bandNorm
  map_zero' := by rw [bandNorm, map_zero]; simp only [gaussValue_zero, Finset.sup'_const]
  add_le' x y := (band_add x y).trans (max_le_add_of_nonneg (band_nonneg x) (band_nonneg y))
  neg' x := by
    have h (y : Series D B) : bandNorm (-y) ≤ bandNorm y := by
      refine (band_le _).mpr fun r hr i ↦ ?_
      rw [map_neg, Pi.neg_apply]
      exact (termNorm_mono_valuation (endpoint_pos hr) i (Valuation.map_neg _ _).le).trans
        (term_le_band y hr i)
    exact le_antisymm (h x) (by simpa only [neg_neg] using h (-x))
  mul_le' x y := by
    apply Finset.sup'_le
    intro r hr
    rw [series_gauss_mul hr]
    exact mul_le_mul (gauss_le_band x hr) (gauss_le_band y hr) (series_gauss_nonneg y hr)
      (band_nonneg x)
  eq_zero_of_map_eq_zero' x hx := by
    obtain ⟨r, hr⟩ := endpoints_nonempty B
    apply cf_inj
    rw [map_zero]
    funext i
    by_contra hn
    exact (termNorm_pos r i hn).not_ge ((term_le_band x hr i).trans_eq hx)

private instance seriesNormed : NormedCommRing (Series D B) where
  __ := (seriesNorm D B).toNormedRing
  mul_comm := mul_comm

private instance seriesUltra : IsUltrametricDist (Series D B) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm band_add

private theorem norm_eq_band (x : Series D B) : ‖x‖ = bandNorm x := rfl

private theorem series_pow : IsPowMul (‖·‖ : Series D B → ℝ) := by
  intro x n hn
  have hp (r : ℚ) (hr : r ∈ endpoints B) :
      gaussValue r (cf (x ^ n)) = gaussValue r (cf x) ^ n := by
    induction n, hn using Nat.le_induction with
    | base => rw [pow_one, pow_one]
    | succ n _ ih => rw [pow_succ, series_gauss_mul hr, ih, pow_succ]
  simp only [norm_eq_band]
  refine le_antisymm (Finset.sup'_le _ _ fun r hr ↦ ?_) ?_
  · rw [hp r hr]
    exact pow_le_pow_left₀ (series_gauss_nonneg x hr) (gauss_le_band x hr) n
  · obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup' (endpoints_nonempty B)
      (fun s ↦ gaussValue s (cf x))
    rw [show bandNorm x = gaussValue r (cf x) from he, ← hp r hr]
    exact gauss_le_band _ hr

private theorem series_topology (U : Set (Series D B)) :
    U ∈ nhds (0 : Series D B) ↔ ∃ c : ℚ, ∀ x, B.bound D (cf x) c → x ∈ U := by
  have hb (x : Series D B) (c : ℚ) :
      ‖x‖ ≤ (v.p : ℝ) ^ (c : ℝ) ↔ B.bound D (cf x) c := by
    simp only [norm_eq_band, band_le, termNorm_le_rpow, bound_iff_endpoints, BoundedAt]
  have hbase := gauss_base_gt_one (v := v)
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hu⟩
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hbase)
    refine ⟨-(m : ℚ), fun x hx ↦ hu (mem_ball_zero_iff.mpr (((hb x _).mpr hx).trans_lt ?_))⟩
    simpa only [Rat.cast_neg, Rat.cast_natCast, Real.rpow_neg (zero_lt_one.trans hbase).le,
      Real.rpow_natCast, inv_pow] using hm
  · rintro ⟨c, hc⟩
    exact ⟨_, Real.rpow_pos_of_pos (zero_lt_one.trans hbase) (c : ℝ), fun x hx ↦
      hc x ((hb x c).mp (mem_ball_zero_iff.mp hx).le)⟩

private def coefficient (i : exponents v.p) : Series D B →+ D.L where
  toFun x := cf x i
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

private theorem cf_uniformContinuous (i : exponents v.p) :
    UniformContinuous (fun x : Series D B ↦ cf x i) := by
  apply uniformContinuous_of_continuousAt_zero (coefficient (D := D) (B := B) i)
  rw [ContinuousAt, map_zero]
  let vD := (Valued.v : Valuation D.L (WithZero (Multiplicative ℤ)))
  refine (Valued.hasBasis_nhds_zero D.L (WithZero (Multiplicative ℤ))).tendsto_right_iff.mpr ?_
  intro γ _
  obtain ⟨t, ht0, ht'⟩ := exists_ball_radius vD γ
  obtain ⟨r, hr⟩ := endpoints_nonempty B
  filter_upwards [Metric.ball_mem_nhds (0 : Series D B) (termNorm_pos r i ht0)] with x hx
  rw [← ht']
  exact vD.restrict_lt_iff.mpr (termNorm_valuation_lt (endpoint_pos hr) i
    ((term_le_band x hr i).trans_lt (mem_ball_zero_iff.mp hx)))

private theorem limit_term_le {r : ℚ} (hr : 0 < r) (i : exponents v.p)
    {u : ℕ → D.L} {b : D.L} (hu : Tendsto u atTop (nhds b))
    {c : ℝ} (hc : ∀ᶠ n in atTop, termNorm (D := D) r i (u n) ≤ c) :
    termNorm (D := D) r i b ≤ c := by
  by_contra! h
  have hlt : ∀ᶠ n in atTop, Valued.v.restrict (u n) < Valued.v.restrict b :=
    hc.mono fun _ hn ↦ Valued.v.restrict_lt_iff.mpr (termNorm_valuation_lt hr i (hn.trans_lt h))
  exact (lt_irrefl (Valued.v.restrict b))
    ((Valued.isClosed_ball D.L (Valued.v.restrict b)).mem_of_tendsto hu hlt)

/-- A Cauchy bound passes to each coefficient limit uniformly in both the
exponent and the endpoint, since valuation balls are closed. -/
private theorem cauchy_limit_bound {u : ℕ → Series D B} (hu : CauchySeq u)
    {a : exponents v.p → D.L} (ha : ∀ i, Tendsto (fun n ↦ cf (u n) i) atTop (nhds (a i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ r ∈ endpoints B, ∀ i,
      termNorm (D := D) r i (a i - cf (u m) i) ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  filter_upwards [eventually_ge_atTop N] with m hm
  intro r hr i
  refine limit_term_le (endpoint_pos hr) i ((ha i).sub tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hd := hN n hn m hm
  rw [dist_eq_norm, norm_eq_band] at hd
  simpa only [map_sub, Pi.sub_apply] using (term_le_band (u n - u m) hr i).trans hd.le

private theorem cauchy_limit_expands {u : ℕ → Series D B} (hu : CauchySeq u)
    {a : exponents v.p → D.L} (ha : ∀ i, Tendsto (fun n ↦ cf (u n) i) atTop (nhds (a i))) :
    Expands D a B := by
  refine expands_iff_endpoints.mpr ⟨fun i ↦ ?_, fun r hr c ↦ ?_⟩
  · cases B with
    | mixed => trivial
    | integral =>
      exact (Valued.isClosed_integer D.L).mem_of_tendsto (ha i)
        (Eventually.of_forall fun n ↦ (cf_spec (u n)).1 i)
  · have hp := Real.rpow_pos_of_pos (zero_lt_one.trans (gauss_base_gt_one (v := v))) (-(c : ℝ))
    obtain ⟨m, hm⟩ := (cauchy_limit_bound hu ha (half_pos hp)).exists
    have hf := cf_converges (u m) hr c
    rw [finite_large_iff] at hf ⊢
    apply hf.subset
    intro i hi
    have h := termNorm_add_le_max (D := D) (endpoint_pos hr) i (a i - cf (u m) i) (cf (u m) i)
    rw [sub_add_cancel] at h
    exact (le_max_iff.mp (le_trans hi h)).resolve_left
      ((hm r hr i).trans_lt (half_lt_self hp)).not_ge

private instance seriesComplete : CompleteSpace (Series D B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h (i : exponents v.p) : ∃ b, Tendsto (fun n ↦ cf (u n) i) atTop (nhds b) :=
    cauchySeq_tendsto_of_complete ((cf_uniformContinuous i).comp_cauchySeq hu)
  choose a ha using h
  let x : Series D B := (⟨a, cauchy_limit_expands hu ha⟩ : ↥(families D B))
  have hx : cf x = a := rfl
  refine ⟨x, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [cauchy_limit_bound hu ha (half_pos hε)] with m hm
  rw [dist_comm, dist_eq_norm, norm_eq_band]
  refine lt_of_le_of_lt ((band_le _).mpr fun r hr i ↦ ?_) (half_lt_self hε)
  rw [map_sub, Pi.sub_apply, hx]
  exact hm r hr i

private theorem cf_mono_mul (i j k : exponents v.p) (a b : D.L)
    (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) :
    cf (monoTerm D B i a ha * monoTerm D B j b hb) k =
      if k = j + i then a * b else 0 := by
  simp only [cf_mul, cf_mono, ite_mul, zero_mul, tsum_ite_eq]
  simp only [mul_ite, mul_zero, sub_eq_iff_eq_add]

private theorem mono_bound (i : exponents v.p) (a : D.L) (ha : Valued.v a ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ r ∈ endpoints B, termNorm (D := D) r i a ≤ c) :
    ‖monoTerm D B i a ha‖ ≤ c := by
  rw [norm_eq_band]
  refine (band_le _).mpr fun r hr j ↦ ?_
  rw [cf_mono]
  split
  · rename_i he
    subst j
    exact h r hr
  · rw [termNorm_zero]
    exact hc

/-- The monomials with exponents 1 and −1 are inverses on either kind of band. -/
private theorem small_unit (D : CoeffField v) (B : Band) :
    ∃ x : Series D B, IsUnit x ∧ ‖x‖ < 1 := by
  let i := rootIndex v.p 0
  refine ⟨monoTerm D B i 1 (map_one _).le, isUnit_iff_exists_inv.mpr
    ⟨monoTerm D B (-i) 1 (map_one _).le, cf_inj ?_⟩, ?_⟩
  · funext k
    rw [cf_mono_mul, neg_add_cancel, one_mul, cf_one]
  · have hp := gauss_base_gt_one (v := v)
    refine lt_of_le_of_lt (mono_bound _ _ _ (Real.rpow_pos_of_pos (zero_lt_one.trans hp)
      (-1 : ℝ)).le ?_) (Real.rpow_lt_one_of_one_lt_of_neg hp neg_one_lt_zero)
    intro r _
    simp only [termNorm_of_ne _ _ one_ne_zero, weight, i, rootIndex, pow_zero, inv_one, ord,
      map_one, WithZero.log_one, Int.cast_zero, neg_zero, zero_div, mul_zero, add_zero,
      Rat.cast_one, le_refl]

private def baseMap (D : CoeffField v) : 𝓞 H →+* D.L :=
  (algebraMap (v.w.adicCompletion H) D.L).comp (algebraMap (𝓞 H) (v.w.adicCompletion H))

private theorem baseMap_integral (D : CoeffField v) (b : 𝓞 H) : Valued.v (baseMap D b) ≤ 1 := by
  rw [baseMap, RingHom.comp_apply, D.extends_val]
  exact pow_le_one₀ zero_le (HeightOneSpectrum.coe_algebraMap_mem _ H v.w b)

private def seriesMap (D : CoeffField v) (B : Band) : 𝓞 H →+* Series D B where
  toFun b := monoTerm D B 0 (baseMap D b) (baseMap_integral D b)
  map_zero' := cf_inj (by
    funext i
    simp only [cf_mono, map_zero, ite_self, Pi.zero_apply])
  map_one' := cf_inj (by
    funext i
    simp only [cf_mono, map_one, cf_one])
  map_add' x y := cf_inj (by
    funext i
    simp only [cf_mono, map_add, Pi.add_apply]
    split <;> simp only [add_zero])
  map_mul' x y := cf_inj (by
    funext i
    simp only [cf_mono, cf_mono_mul, map_mul, add_zero])

private theorem seriesMap_bound (D : CoeffField v) (B : Band) (b : 𝓞 H) :
    ‖seriesMap D B b‖ ≤ 1 := by
  refine mono_bound 0 _ (baseMap_integral D b) zero_le_one fun r hr ↦ ?_
  have ht := termNorm_mono_valuation (D := D) (endpoint_pos hr) 0
    ((baseMap_integral D b).trans_eq (map_one Valued.v).symm)
  exact ht.trans_eq (termNorm_one _)

end

/-- Paper: Complete IV.1.4.2, p. 386. These Laurent rings exist on every band,
also over each finite extension with the adjusted weights. -/
theorem laurentChart_nonempty (D : CoeffField v) (B : Band) :
    Nonempty (LaurentChart D B) := by
  obtain ⟨t, ht, hlt⟩ := small_unit D B
  let : Huber.IsTateRing (Series D B) := Huber.IsTateRing.of_isUnit_norm_lt_one ht hlt
  let : Huber.IsUniform (Series D B) :=
    Huber.IsUniform.of_isPowMul (Huber.IsPseudoUniformizer.of_norm_lt_one ht hlt) series_pow
  let T : UniformTateTest (𝓞 H) :=
    { carrier := Series D B
      plus := Huber.powerBoundedSubring _
      isOpen_plus := Huber.isOpen_powerBoundedSubring _
      le_powerBounded := le_rfl
      isIntegrallyClosed_plus := fun _ hx ↦ Huber.mem_powerBoundedSubring.mpr
        (Huber.isPowerBounded_of_isIntegral hx)
      algebraMapB := seriesMap D B
      map_mem_plus := fun b ↦ Huber.mem_powerBoundedSubring.mpr
        (Huber.IsPowerBounded.of_norm_le_one (seriesMap_bound D B b)) }
  refine ⟨{ test := T
            plus := rfl
            coeff := cf
            unique := cf_inj
            range := ?_
            one := ?_
            constants := ?_
            convolution := cf_sum
            topology := series_topology }⟩
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      exact cf_spec x
    · intro ha
      exact ⟨(⟨a, ha⟩ : ↥(families D B)), rfl⟩
  · intro i
    simpa only [Subtype.ext_iff, ZeroMemClass.coe_zero] using cf_one (D := D) (B := B) i
  · intro b i
    simpa only [Subtype.ext_iff, ZeroMemClass.coe_zero] using!
      cf_mono (B := B) 0 i _ (baseMap_integral D b)

/-- Paper: Complete IV.1.4.2, p. 386. At each endpoint the Gauss norm is
multiplicative. Its closed balls have precisely the specified weight bounds.
In particular the maximum of the endpoint norms is power multiplicative. -/
theorem LaurentChart.gauss (r : ℚ)
    (hr : match B with
      | .integral N _ => r = N
      | .mixed a b _ _ => r = a ∨ r = b) :
    ∃ n : MulRingNorm A.test.carrier, Continuous n ∧
      ∀ x (c : ℚ), n x ≤ (v.p : ℝ) ^ (c : ℝ) ↔ BoundedAt D r c (A.coeff x) := by
  have hrmem : r ∈ endpoints B := by
    cases B <;> simpa only [endpoints, Finset.mem_insert, Finset.mem_singleton] using hr
  have hc (x : A.test.carrier) : Converges D r (A.coeff x) :=
    (expands_iff_endpoints.mp (A.expands x)).2 r hrmem
  let n := gaussRingNorm A r (endpoint_pos hrmem) hc
  have hbounds (x : A.test.carrier) (c : ℚ) :
      n x ≤ (v.p : ℝ) ^ (c : ℝ) ↔ BoundedAt D r c (A.coeff x) := by
    show gaussValue r (A.coeff x) ≤ _ ↔ _
    simp only [(gaussValue_spec r (hc x)).2, termNorm_le_rpow, BoundedAt]
  refine ⟨n, continuous_iff_continuousAt.mpr fun x ↦ ?_, hbounds⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hbase := gauss_base_gt_one (v := v)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hbase)
  let c : ℚ := -(m : ℚ)
  have hsmall : (v.p : ℝ) ^ (c : ℝ) < ε := by
    simpa only [c, Rat.cast_neg, Rat.cast_natCast, Real.rpow_neg (zero_lt_one.trans hbase).le,
      Real.rpow_natCast, inv_pow] using hm
  have hmem : {z | B.bound D (A.coeff z) c} ∈ nhds (0 : A.test.carrier) :=
    (A.topology _).mpr ⟨c, fun _ h ↦ h⟩
  have hshift : (fun y : A.test.carrier ↦ y - x) ⁻¹' {z | B.bound D (A.coeff z) c} ∈ nhds x := by
    have hd : Continuous (fun y : A.test.carrier ↦ y - x) := continuous_id.sub continuous_const
    apply hd.continuousAt.preimage_mem_nhds
    rwa [sub_self]
  filter_upwards [hshift] with y hy
  rw [Real.dist_eq]
  refine (abs_sub_map_le_sub n y x).trans_lt ((hbounds (y - x) c).mpr ?_ |>.trans_lt hsmall)
  exact bound_iff_endpoints.mp hy r hrmem

section

open Filter

universe w

variable {H : Type w} [Field H] [NumberField H] {v : ChartPlace H} {D : CoeffField v}
  {B : Band}

/- Strong Noetherianity via division. We use the abstract form of Kedlaya's
Gröbner basis argument in TauCeti. On the closed subring with integral
coefficients the left endpoint controls the norm. Division there suffices
because evaluating one more restricted variable gives the full band ring. -/
private def integralSeries (D : CoeffField v) (B : Band) : Subring (Series D B) where
  carrier := {x | ∀ i, Valued.v (cf x i) ≤ 1}
  zero_mem' := fun i ↦ by rw [map_zero, Pi.zero_apply, map_zero]; exact zero_le_one
  one_mem' := fun i ↦ by
    rw [cf_one]
    split
    · exact (map_one _).le
    · rw [map_zero]; exact zero_le_one
  add_mem' := fun {x y} hx hy i ↦ by
    rw [map_add, Pi.add_apply]
    exact (Valued.v.map_add _ _).trans (max_le (hx i) (hy i))
  neg_mem' := fun {x} hx i ↦ by rw [map_neg, Pi.neg_apply, Valuation.map_neg]; exact hx i
  mul_mem' := fun {x y} hx hy k ↦ by
    refine (Valued.isClosed_integer D.L).mem_of_tendsto (cf_sum x y k)
      (Eventually.of_forall fun s ↦ ?_)
    exact Valued.v.integer.sum_mem fun i _ ↦ Valued.v.integer.mul_mem (hx i) (hy _)

private instance intComplete : CompleteSpace (integralSeries D B) := by
  have h : IsClosed (integralSeries D B : Set (Series D B)) := by
    have he : (integralSeries D B : Set (Series D B)) =
        ⋂ i, {x : Series D B | Valued.v (cf x i) ≤ 1} :=
      Set.ext fun x ↦ by rw [Set.mem_iInter]; rfl
    rw [he]
    exact isClosed_iInter fun i ↦
      (Valued.isClosed_integer D.L).preimage (cf_uniformContinuous i).continuous
  exact h.completeSpace_coe

private instance intUltra : IsUltrametricDist (integralSeries D B) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦
    band_add x.val y.val

private def leftEnd (B : Band) : ℚ := (endpoints B).min' (endpoints_nonempty B)

private theorem left_mem (B : Band) : leftEnd B ∈ endpoints B := Finset.min'_mem _ _

private theorem left_pos (B : Band) : 0 < leftEnd B := endpoint_pos (left_mem B)

private theorem int_norm (x : integralSeries D B) :
    ‖x‖ = gaussValue (leftEnd B) (cf x.val) := by
  refine le_antisymm ((band_le x.val).mpr fun r hr i ↦ ?_) (gauss_le_band x.val (left_mem B))
  refine le_trans ?_ ((gaussValue_spec _ (cf_converges x.val (left_mem B))).1 i)
  rcases eq_or_ne (cf x.val i) 0 with hi | hi
  · rw [hi, termNorm_zero, termNorm_zero]
  rw [termNorm_of_ne _ _ hi, termNorm_of_ne _ _ hi, Real.rpow_le_rpow_left_iff gauss_base_gt_one,
    neg_le_neg_iff, Rat.cast_le]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Finset.min'_le _ _ hr)
    ((integral_iff _ _ hi).mp (x.property i))) _

private instance intNormMul : NormMulClass (integralSeries D B) :=
  ⟨fun x y ↦ by rw [int_norm, int_norm, int_norm, Subring.coe_mul, series_gauss_mul (left_mem B)]⟩

private def ic : integralSeries D B →+ (exponents v.p → D.L) :=
  cf.comp (integralSeries D B).subtype.toAddMonoidHom

private theorem ic_inj : Function.Injective (ic (D := D) (B := B)) :=
  fun _ _ h ↦ Subtype.ext (cf_inj h)

private def sizeAt (x : integralSeries D B) (i : exponents v.p) :=
  termNorm (D := D) (leftEnd B) i (ic x i)

private theorem size_le (x : integralSeries D B) (i : exponents v.p) : sizeAt x i ≤ ‖x‖ :=
  term_le_band x.val (left_mem B) i

private theorem size_finite {r : ℚ} {a : exponents v.p → D.L} (ha : Converges D r a)
    {c : ℝ} (hc : 0 < c) : {i | c < termNorm (D := D) r i (a i)}.Finite := by
  have hbase := gauss_base_gt_one (v := v)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc (inv_lt_one_of_one_lt₀ hbase)
  have hf := ha m
  rw [finite_large_iff] at hf
  have hh : (v.p : ℝ) ^ (-((m : ℚ) : ℝ)) < c := by
    simpa only [Rat.cast_natCast, Real.rpow_neg (zero_lt_one.trans hbase).le, Real.rpow_natCast,
      inv_pow] using hm
  exact hf.subset fun i hi ↦ hh.le.trans (le_of_lt hi)

private theorem finite_large_terms (x : integralSeries D B) {c : ℝ} (hc : 0 < c) :
    {i | c < sizeAt x i}.Finite :=
  size_finite (cf_converges x.val (left_mem B)) hc

private theorem lead_exists (x : integralSeries D B) (hx : x ≠ 0) :
    ∃ i, ic x i ≠ 0 ∧ sizeAt x i = ‖x‖ ∧ ∀ j, j < i → sizeAt x j < ‖x‖ := by
  have hc := cf_converges x.val (left_mem B)
  obtain ⟨i, hi, hmax, hmin⟩ := exists_leading_term _ (ic x) hc
    (fun e ↦ hx (ic_inj (e.trans (map_zero ic).symm)))
  have he : sizeAt x i = ‖x‖ := le_antisymm (size_le x i)
    ((int_norm x).trans_le (((gaussValue_spec _ hc).2 _).mpr hmax))
  exact ⟨i, hi, he, fun j hj ↦ (hmin j hj).trans_eq he⟩

open Classical in
private def lead (x : integralSeries D B) : exponents v.p :=
  if h : x ≠ 0 then (lead_exists x h).choose else 0

private theorem lead_spec {x : integralSeries D B} (hx : x ≠ 0) :
    ic x (lead x) ≠ 0 ∧ sizeAt x (lead x) = ‖x‖ ∧ ∀ j, j < lead x → sizeAt x j < ‖x‖ := by
  rw [lead, dite_eq_left hx]
  exact (lead_exists x hx).choose_spec

/-- The order in units of the upstairs uniformizer of the first dominant
coefficient. The order is nonnegative on the integral subring. -/
private def degree (x : integralSeries D B) : ℕ :=
  (-(WithZero.log (Valued.v (ic x (lead x))) : ℤ)).toNat

private theorem val_eq_of_close {a b : D.L} (h : Valued.v (a - b) < Valued.v a) :
    Valued.v b = Valued.v a := by
  have he := Valued.v.map_add_eq_of_lt_left (x := a) (y := -(a - b))
    (by rw [Valuation.map_neg]; exact h)
  rwa [← sub_eq_add_neg, sub_sub_cancel] at he

private theorem lead_same {x y : integralSeries D B} (hx : x ≠ 0)
    (h : ‖x - y‖ < ‖x‖) : Valued.v (ic y (lead x)) = Valued.v (ic x (lead x)) ∧
      sizeAt y (lead x) = ‖x‖ := by
  have ht := (size_le (x - y) (lead x)).trans_lt h
  have he := (lead_spec hx).2.1
  rw [← he] at ht
  simp only [sizeAt, map_sub, Pi.sub_apply] at ht
  have hv := val_eq_of_close (termNorm_valuation_lt (left_pos B) _ ht)
  exact ⟨hv, (le_antisymm (termNorm_mono_valuation (left_pos B) _ hv.le)
    (termNorm_mono_valuation (left_pos B) _ hv.ge)).trans he⟩

private theorem degree_stable (x y : integralSeries D B) (h : ‖x - y‖ < ‖x‖) :
    degree y = degree x := by
  have hx := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have he := IsUltrametricDist.norm_eq_of_norm_sub_lt_left h
  have hy : y ≠ 0 := norm_pos_iff.mp (he ▸ norm_pos_iff.mpr hx)
  obtain ⟨hv, h₁⟩ := lead_same hx h
  have h₂ := (lead_same hy ((norm_sub_rev _ _).trans_lt (h.trans_eq he))).2
  have hl : lead y = lead x := le_antisymm
    (le_of_not_gt fun e ↦ ((lead_spec hy).2.2 _ e).ne (h₁.trans he))
    (le_of_not_gt fun e ↦ ((lead_spec hx).2.2 _ e).ne (h₂.trans he.symm))
  rw [degree, degree, hl, hv]

private theorem degree_lt {x y : integralSeries D B} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : Valued.v (ic x (lead x)) < Valued.v (ic y (lead y))) :
    degree y < degree x := by
  have h₁ := Valued.v.ne_zero_iff.mpr (lead_spec hx).1
  have h₂ := Valued.v.ne_zero_iff.mpr (lead_spec hy).1
  have hlt := (WithZero.log_lt_log h₁ h₂).mpr hv
  have hle := (WithZero.log_le_log h₂ one_ne_zero).mpr (y.property (lead y))
  rw [WithZero.log_one] at hle
  simp only [degree]
  omega

/-- Away from the first dominant term, all terms of nearly maximal size
are separated from it by a fixed positive distance to the right. -/
private theorem lead_gap {x : integralSeries D B} (hx : x ≠ 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ δ : ℚ, 0 < δ ∧ ∀ i, i ≠ lead x →
      sizeAt x i ≤ θ * ‖x‖ ∨ (lead x).val + δ ≤ i.val := by
  have hx' := norm_pos_iff.mpr hx
  have hf := finite_large_terms x (half_pos hx')
  obtain ⟨a, ha, hle⟩ : ∃ a, ‖x‖ / 2 ≤ a ∧ a < ‖x‖ ∧
      ∀ i, i < lead x → sizeAt x i ≤ a := by
    let S := {i | ‖x‖ / 2 < sizeAt x i ∧ i < lead x}
    have hs : S.Finite := hf.subset fun i hi ↦ hi.1
    by_cases h : hs.toFinset.Nonempty
    · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image _ (sizeAt x) h
      obtain ⟨h₁, h₂⟩ := hs.mem_toFinset.mp hi
      exact ⟨_, h₁.le, (lead_spec hx).2.2 _ h₂, fun j hj ↦
        (le_or_gt (sizeAt x j) (‖x‖ / 2)).elim (fun e ↦ e.trans h₁.le)
          fun e ↦ hm _ (hs.mem_toFinset.mpr ⟨e, hj⟩)⟩
    · exact ⟨_, le_rfl, half_lt_self hx', fun i hi ↦ le_of_not_gt fun e ↦
        h ⟨i, hs.mem_toFinset.mpr ⟨e, hi⟩⟩⟩
  refine ⟨a / ‖x‖, div_pos ((half_pos hx').trans_le ha) hx', (div_lt_one hx').mpr hle.1, ?_⟩
  rw [div_mul_cancel₀ _ hx'.ne']
  let S := {i | a < sizeAt x i ∧ i ≠ lead x}
  have hs : S.Finite := hf.subset fun i hi ↦ ha.trans_lt hi.1
  by_cases h : hs.toFinset.Nonempty
  · obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ Subtype.val h
    obtain ⟨h₁, h₂⟩ := hs.mem_toFinset.mp hi
    have hlt : lead x < i := lt_of_not_ge fun e ↦ h₁.not_ge (hle.2 _ (lt_of_le_of_ne e h₂))
    refine ⟨i.val - (lead x).val, sub_pos.mpr hlt, fun j hj ↦ or_iff_not_imp_left.mpr fun e ↦ ?_⟩
    rw [add_sub_cancel]
    exact hm j (hs.mem_toFinset.mpr ⟨lt_of_not_ge e, hj⟩)
  · exact ⟨1, one_pos, fun i hi ↦ Or.inl (le_of_not_gt fun e ↦
      h ⟨i, hs.mem_toFinset.mpr ⟨e, hi⟩⟩)⟩

/-- A term above the cutoff whose coefficient is divisible in the valuation
ring by the leading coefficient of the divisor. -/
private def reducibleAt (x y : integralSeries D B) (c : ℝ) (i : exponents v.p) : Prop :=
  c < sizeAt y i ∧ Valued.v (ic y i) ≤ Valued.v (ic x (lead x))

open Classical in
private theorem cancellation {x : integralSeries D B} (hx : x ≠ 0)
    (y : integralSeries D B) {c : ℝ} (hc : 0 < c) :
    ∃ q : integralSeries D B, ∀ j,
      ic q j * ic x (lead x) = if reducibleAt x y c (j + lead x) then
        ic y (j + lead x) else 0 := by
  classical
  let a := fun j ↦ if reducibleAt x y c (j + lead x) then
    ic y (j + lead x) / ic x (lead x) else 0
  have ha (j) : Valued.v (a j) ≤ 1 := by
    simp only [a]
    split
    · rename_i h
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ h.2 zero_le
    · rw [map_zero]
      exact zero_le_one
  have hf : (Function.support a).Finite := by
    apply ((finite_large_terms y hc).preimage (Equiv.addRight (lead x)).injective.injOn).subset
    intro i hi
    exact (Classical.byContradiction (fun h ↦ hi (ite_eq_right h)) :
      reducibleAt x y c (i + lead x)).1
  have he : Expands D a B := by
    refine expands_iff_endpoints.mpr ⟨fun i ↦ ?_, fun _ _ _ ↦ hf.subset fun _ h ↦ h.1⟩
    cases B with
    | integral => exact ha i
    | mixed => trivial
  let q : Series D B := (⟨a, he⟩ : ↥(families D B))
  refine ⟨⟨q, ha⟩, fun j ↦ ?_⟩
  show a j * _ = _
  simp only [a, ite_mul, div_mul_cancel₀ _ (lead_spec hx).1, zero_mul]

open Classical in
/-- Below the new exponent bound, each product coefficient agrees up to
the cutoff with the term chosen for cancellation. Thus no coefficient of
the remainder there can still require division. -/
private theorem cancellation_remainder {x y q : integralSeries D B}
    {c : ℝ} {k : exponents v.p}
    (hsmall : termNorm (D := D) (leftEnd B) k (ic (q * x) k -
      (if reducibleAt x y c k then ic y k else 0)) ≤ c) :
    ¬reducibleAt x (y - q * x) c k := by
  intro hk
  by_cases h : reducibleAt x y c k
  · rw [ite_eq_left h] at hsmall
    have he : ic (y - q * x) k = -(ic (q * x) k - ic y k) := by
      rw [map_sub, Pi.sub_apply, neg_sub]
    exact hk.1.not_ge ((termNorm_mono_valuation (left_pos B) k
      (show Valued.v (ic (y - q * x) k) ≤ Valued.v (ic (q * x) k - ic y k) by
        rw [he, Valuation.map_neg])).trans hsmall)
  rw [ite_eq_right h, sub_zero] at hsmall
  have hv : Valued.v (ic y k) = Valued.v (ic (y - q * x) k) := by
    apply val_eq_of_close
    have hdiff : ic (y - q * x) k - ic y k = -ic (q * x) k := by
      rw [map_sub, Pi.sub_apply, sub_right_comm, sub_self, zero_sub]
    rw [hdiff, Valuation.map_neg]
    exact termNorm_valuation_lt (left_pos B) k (hsmall.trans_lt hk.1)
  exact h ⟨hk.1.trans_le (termNorm_mono_valuation (left_pos B) _ hv.ge), hv.trans_le hk.2⟩

/-- Subtract all divisible terms above the cutoff simultaneously. Each
contribution from a nonleading term of the divisor is either small or
moves the exponent at least δ to the right. -/
private theorem shift_reduction {x : integralSeries D B} (hx : x ≠ 0)
    {θ M : ℝ} (ht : 0 < θ) (hM : 0 < M) {δ : ℚ}
    (gap : ∀ i, i ≠ lead x → sizeAt x i ≤ θ * ‖x‖ ∨ (lead x).val + δ ≤ i.val)
    (y : integralSeries D B) (hy : ‖y‖ ≤ M) {L : ℚ}
    (hL : ∀ i, reducibleAt x y (θ * M) i → L ≤ i.val) :
    ∃ q : integralSeries D B, ‖y - q * x‖ ≤ M ∧
      ∀ i, reducibleAt x (y - q * x) (θ * M) i → L + δ ≤ i.val := by
  classical
  obtain ⟨q, hq⟩ := cancellation hx y (mul_pos ht hM)
  have hq' (j) : sizeAt q j * ‖x‖ ≤ M := by
    rw [← (lead_spec hx).2.1, sizeAt, sizeAt, ← termNorm_mul, hq]
    split
    · exact (size_le y _).trans hy
    · rw [termNorm_zero]; exact hM.le
  refine ⟨q, (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hy ?_), ?_⟩
  · rw [norm_mul, ← le_div_iff₀ (norm_pos_iff.mpr hx), int_norm q]
    exact ((gaussValue_spec _ (cf_converges q.val (left_mem B))).2 _).mpr
      fun j ↦ (le_div_iff₀ (norm_pos_iff.mpr hx)).mpr (hq' j)
  intro k hk
  by_contra! hbad
  let i := k - lead x
  have hs : HasSum (fun j ↦ ic q j * ic x (k - j)) (ic (q * x) k) := cf_sum q.val x.val k
  have herr := hs.sub (hasSum_ite_eq i (ic q i * ic x (lead x)))
  have hsmall : termNorm (D := D) (leftEnd B) k
      (ic (q * x) k - ic q i * ic x (lead x)) ≤ θ * M := by
    refine termNorm_sum_le (left_pos B) k (mul_pos ht hM).le herr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      simp only [i, sub_sub_cancel, ite_true, sub_self, termNorm_zero, (mul_pos ht hM).le]
    rw [ite_eq_right hj, sub_zero, termNorm_convolution_mul _ j]
    by_cases hj' : reducibleAt x y (θ * M) (j + lead x)
    · have hne : k - j ≠ lead x := fun e ↦ hj (by dsimp only [i]; rw [← e, sub_sub_cancel])
      have hg := (gap _ hne).resolve_right (by
        have hh := hL _ hj'
        rw [AddSubgroup.coe_add] at hh
        rw [AddSubgroup.coe_sub]
        linarith)
      exact (mul_le_mul_of_nonneg_left hg (termNorm_nonneg _ _ _)).trans
        ((mul_left_comm _ θ _).le.trans (mul_le_mul_of_nonneg_left (hq' j) ht.le))
    · have he := hq j
      rw [ite_eq_right hj'] at he
      rw [(mul_eq_zero.mp he).resolve_right (lead_spec hx).1, termNorm_zero, zero_mul]
      exact (mul_pos ht hM).le
  rw [hq, show i + lead x = k from sub_add_cancel _ _] at hsmall
  exact cancellation_remainder hsmall hk

private theorem large_exponent_bound {c : ℝ} (hc : 0 < c) (D : CoeffField v) (B : Band) :
    ∃ U : ℚ, ∀ (y : integralSeries D B) i, c < sizeAt y i → i.val < U := by
  have hbase := gauss_base_gt_one (v := v)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc (inv_lt_one_of_one_lt₀ hbase)
  have hh : (v.p : ℝ) ^ ((-(m : ℚ)) : ℝ) < c := by
    simpa only [Rat.cast_neg, Rat.cast_natCast, Real.rpow_neg (zero_lt_one.trans hbase).le,
      Real.rpow_natCast, inv_pow] using hm
  rw [← Rat.cast_neg] at hh
  refine ⟨m, fun y i hi ↦ lt_of_not_ge fun h ↦ hi.not_ge (le_trans ?_ hh.le)⟩
  refine (termNorm_le_rpow (D := D) (leftEnd B) i (ic y i) (-(m : ℚ))).mpr ?_
  intro hne
  rw [neg_neg]
  exact h.trans (le_add_of_nonneg_right (mul_nonneg (left_pos B).le
    ((integral_iff _ _ hne).mp (y.property i))))

/-- Integrality bounds the exponents of all terms above the cutoff from
above. Iterating the shift therefore either reduces the degree or contracts
the norm by the factor θ depending only on the divisor. -/
private theorem reduce_all {x : integralSeries D B} (hx : x ≠ 0)
    {θ : ℝ} (ht : 0 < θ) {δ : ℚ} (hd : 0 < δ)
    (gap : ∀ i, i ≠ lead x → sizeAt x i ≤ θ * ‖x‖ ∨ (lead x).val + δ ≤ i.val)
    (y : integralSeries D B) (hy : y ≠ 0) :
    ∃ q : integralSeries D B, ‖y - q * x‖ ≤ ‖y‖ ∧
      (θ * ‖y‖ < ‖y - q * x‖ → degree (y - q * x) < degree x) := by
  have hp := norm_pos_iff.mpr hy
  have hc := mul_pos ht hp
  obtain ⟨U, hu⟩ := large_exponent_bound hc D B
  obtain ⟨L, hl⟩ := ((finite_large_terms y hc).image Subtype.val).bddBelow
  have hiter (n : ℕ) : ∃ q : integralSeries D B, ‖y - q * x‖ ≤ ‖y‖ ∧
      ∀ i, reducibleAt x (y - q * x) (θ * ‖y‖) i → L + n * δ ≤ i.val := by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [zero_mul, sub_zero, le_refl, Nat.cast_zero, add_zero, true_and]
      exact fun i hi ↦ hl ⟨i, hi.1, rfl⟩
    | succ n ih =>
      obtain ⟨z, hz, hL⟩ := ih
      obtain ⟨q, hq, hq'⟩ := shift_reduction hx ht hp gap _ hz hL
      refine ⟨z + q, ?_⟩
      rw [add_mul, ← sub_sub, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ⟨hq, hq'⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((U - L) / δ)
  have hn' := (div_lt_iff₀ hd).mp hn
  obtain ⟨q, hq, hq'⟩ := hiter n
  refine ⟨q, hq, fun h ↦ ?_⟩
  have hw := norm_pos_iff.mp (hc.trans h)
  have hs := h.trans_eq (lead_spec hw).2.1.symm
  apply degree_lt hx hw
  apply lt_of_not_ge
  intro he
  have h₁ := hq' _ ⟨hs, he⟩
  have h₂ := hu _ _ hs
  linarith

/-- On any dividend admitting no division, the contraction alternative
persists. Completeness then expresses it as an exact multiple. -/
private theorem int_division (x y : integralSeries D B) (hx : x ≠ 0) :
    ∃ z w, y = z * x + w ∧ ‖w‖ ≤ ‖y‖ ∧ (w = 0 ∨ degree w < degree x) := by
  obtain ⟨θ, ht, ht', δ, hd, gap⟩ := lead_gap hx
  let S := {a : integralSeries D B | ¬∃ z w, a = z * x + w ∧ ‖w‖ ≤ ‖a‖ ∧
    (w = 0 ∨ degree w < degree x)}
  classical
  have hs : S ⊆ (Ideal.span (({x} : Finset (integralSeries D B)) :
      Set (integralSeries D B)) : Set (integralSeries D B)) := by
    refine TauCeti.subset_idealSpan_of_approx ht' fun a ha ↦ ?_
    have hn : a ≠ 0 := fun e ↦ ha ⟨0, 0, by rw [zero_mul, zero_add, e],
      by rw [e], Or.inl rfl⟩
    obtain ⟨q, hq, hq'⟩ := reduce_all hx ht hd gap a hn
    refine ⟨fun _ ↦ q, fun b hb ↦ ?_, ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hb, ← norm_mul, ← sub_sub_cancel a (q * x)]
      exact (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le le_rfl hq)
    · rw [Finset.sum_singleton]
      rintro ⟨z, w, he, hw, hdeg⟩
      exact ha ⟨q + z, w, by rw [add_mul, add_assoc, ← he, add_sub_cancel], hw.trans hq, hdeg⟩
    · rw [Finset.sum_singleton]
      exact le_of_not_gt fun h ↦ ha ⟨q, _, (add_sub_cancel _ _).symm, hq, Or.inr (hq' h)⟩
  by_contra hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (by simpa only [Finset.coe_singleton, SetLike.mem_coe] using hs hy)
  exact hy ⟨z, 0, by rw [hz, add_zero], by simp, Or.inl rfl⟩

private theorem int_noetherian {σ : Type*} [Finite σ] (c : σ → ℝ) [∀ i, Fact (0 < c i)] :
    IsNoetherianRing (MvPowerSeries.IsRestricted.subring (R := integralSeries D B) c) :=
  TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring_of_division
    degree degree_stable int_division

/-- On a mixed band, every nonintegral coefficient is a unit times a power
of the inverse upstairs uniformizer. On an integral band the exponent is zero. -/
private theorem denominator (D : CoeffField v) (B : Band) :
    ∃ b : D.L, b ≠ 0 ∧ integralCoefficient b B ∧
      ∀ a : D.L, integralCoefficient a B → ∃ (d : D.L) (n : ℕ),
        Valued.v d ≤ 1 ∧ (n = 0 ∨ Valued.v d = 1) ∧ a = d * b ^ n := by
  cases B with
  | integral =>
    exact ⟨1, one_ne_zero, (map_one _).le, fun a ha ↦
      ⟨a, 0, ha, Or.inl rfl, by rw [pow_zero, mul_one]⟩⟩
  | mixed =>
    have hπ : D.uniformizer ≠ 0 := Valued.v.ne_zero_iff.mp (by rw [D.normalized]; simp)
    refine ⟨D.uniformizer⁻¹, inv_ne_zero hπ, trivial, fun a _ ↦ ?_⟩
    rcases le_or_gt (Valued.v a) 1 with h | h
    · exact ⟨a, 0, h, Or.inl rfl, by rw [pow_zero, mul_one]⟩
    have ha := zero_lt_one.trans h
    let n := (WithZero.log (Valued.v a) : ℤ).toNat
    have hn : (n : ℤ) = WithZero.log (Valued.v a) := by
      have hh := (WithZero.log_lt_log one_ne_zero ha.ne').mpr h
      rw [WithZero.log_one] at hh
      exact Int.toNat_of_nonneg hh.le
    have he : Valued.v (a * D.uniformizer ^ n) = 1 := by
      rw [map_mul, map_pow, D.normalized, ← WithZero.exp_log ha.ne',
        ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, hn, mul_neg_one,
        add_neg_cancel, WithZero.exp_zero]
    exact ⟨_, n, he.le, Or.inr he, by rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n hπ)]⟩

private theorem scalar_series (B : Band) (b : D.L) (hb : integralCoefficient b B) :
    ∃ u : Series D B, ∀ i, cf u i = if i = 0 then b else 0 := by
  let a := fun i : exponents v.p ↦ if i = 0 then b else 0
  have ha : Expands D a B := by
    refine expands_iff_endpoints.mpr ⟨fun i ↦ ?_, fun r _ c ↦ ?_⟩
    · by_cases hi : i = 0
      · simpa only [a, ite_eq_left hi] using hb
      · cases B <;> simp only [a, ite_eq_right hi, integralCoefficient, map_zero, zero_le_one]
    · exact (Set.finite_singleton 0).subset fun i hi ↦
        Classical.byContradiction fun h ↦ hi.1 (ite_eq_right h)
  exact ⟨(⟨a, ha⟩ : ↥(families D B)), fun i ↦ rfl⟩

private theorem scalar_mul_cf {b : D.L} {u : Series D B}
    (hu : ∀ i, cf u i = if i = 0 then b else 0) (n : ℕ) (x : Series D B) (i : exponents v.p) :
    cf (x * u ^ n) i = cf x i * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ u, cf_mul]
    simp only [hu, ite_mul, zero_mul, tsum_ite_eq, sub_zero, ih, pow_succ]
    ring

private theorem mono_mem (B : Band) (i : exponents v.p) {d : D.L} (hd : Valued.v d ≤ 1) :
    monoTerm D B i d hd ∈ integralSeries D B := by
  intro j
  rw [cf_mono]
  split
  · exact hd
  · rw [map_zero]; exact zero_le_one

private theorem term_scalar_pow (r : ℚ) (i : exponents v.p) (a b : D.L) (n : ℕ) :
    termNorm (D := D) r i (a * b ^ n) =
      termNorm (D := D) r i a * termNorm (D := D) r 0 b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc, ← ih]
    simpa only [add_zero] using termNorm_mul r i 0 (a * b ^ n) b

private def peak (D : CoeffField v) (B : Band) (i : exponents v.p) (a : D.L) :=
  (endpoints B).sup' (endpoints_nonempty B) fun r ↦ termNorm (D := D) r i a

private theorem peak_le (x : Series D B) (i : exponents v.p) : peak D B i (cf x i) ≤ ‖x‖ :=
  Finset.sup'_le _ _ fun _ hr ↦ term_le_band x hr i

/-- Lifting a Laurent monomial to a polynomial in the extra variable
preserves the endpoint bound. For a positive power the integral factor
has unit coefficient, so its norm is independent of the endpoint. -/
private theorem peak_factor (i : exponents v.p) {d : D.L} (hd : Valued.v d ≤ 1)
    (n : ℕ) (hn : n = 0 ∨ Valued.v d = 1) (b : D.L) :
    ‖monoTerm D B i d hd‖ * peak D B 0 b ^ n ≤ peak D B i (d * b ^ n) := by
  obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup' (endpoints_nonempty B)
    (fun s ↦ termNorm (D := D) s 0 b)
  have hmono : ‖monoTerm D B i d hd‖ ≤ peak D B i d :=
    mono_bound _ _ _ ((termNorm_nonneg r i d).trans
      (Finset.le_sup' (fun s ↦ termNorm (D := D) s i d) hr))
      fun s hs ↦ Finset.le_sup' (fun t ↦ termNorm (D := D) t i d) hs
  rcases hn with rfl | hn
  · rwa [pow_zero, pow_zero, mul_one, mul_one]
  have hd0 : d ≠ 0 := Valued.v.ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hconst (s : ℚ) : termNorm (D := D) s i d = termNorm (D := D) r i d := by
    simp only [termNorm_of_ne _ _ hd0, weight, ord, hn, WithZero.log_one,
      Int.cast_zero, neg_zero, zero_div, mul_zero]
  have he' : peak D B i d = termNorm (D := D) r i d :=
    Finset.sup'_eq_of_forall _ _ fun s _ ↦ hconst s
  rw [he'] at hmono
  rw [show peak D B 0 b = _ from he]
  refine le_trans ?_ (Finset.le_sup' (fun s ↦ termNorm (D := D) s i (d * b ^ n)) hr)
  rw [term_scalar_pow]
  exact mul_le_mul_of_nonneg_right hmono (pow_nonneg (termNorm_nonneg _ _ _) _)

open MvPowerSeries in
private theorem lift_monomial {b : D.L} {u : Series D B}
    (hu : ∀ i, cf u i = if i = 0 then b else 0) (c : Fin 1 → ℝ)
    [∀ i, Fact (0 < c i)] (hc : c 0 = peak D B 0 b)
    (hφ : ∀ x, ‖(integralSeries D B).subtype x‖ ≤ ‖x‖)
    (h : ∀ i, ‖u‖ ≤ c i) (i : exponents v.p) {d : D.L} (hd : Valued.v d ≤ 1)
    (n : ℕ) (hn : n = 0 ∨ Valued.v d = 1) :
    ∃ f : IsRestricted.subring (R := integralSeries D B) c,
      (∀ j, cf (restrictedEval₂ (integralSeries D B).subtype (fun _ ↦ u)
        hφ h f) j = if j = i then d * b ^ n else 0) ∧
      ‖f‖ ≤ peak D B i (d * b ^ n) := by
  let a : integralSeries D B := ⟨_, mono_mem B i hd⟩
  refine ⟨⟨monomial (Finsupp.single 0 n) a, isRestricted_monomial _ _ _⟩, fun j ↦ ?_, ?_⟩
  · rw [restrictedEval₂_monomial _ (fun _ ↦ u) hφ h, Fin.prod_univ_one,
      Finsupp.single_eq_same, scalar_mul_cf hu]
    simp only [a, Subring.subtype_apply, cf_mono, ite_mul, zero_mul]
  · rw [norm_monomial, Finsupp.prod_single_index (by simp), hc]
    exact peak_factor i hd n hn b

/-- The lifted monomials form a summable family. Its sum gives a preimage
with norm at most that of the original series. -/
private theorem sum_lifts {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
    (ψ : R →+* Series D B) (hψ : Continuous ψ) (x : Series D B)
    (hl : ∀ i, ∃ f, (∀ j, cf (ψ f) j = if j = i then cf x i else 0) ∧
      ‖f‖ ≤ peak D B i (cf x i)) :
    ∃ f, ψ f = x ∧ ‖f‖ ≤ ‖x‖ := by
  choose f hf hn using hl
  have hsum : Summable f := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hfin := (endpoints B).finite_toSet.biUnion
      (fun r hr ↦ size_finite (cf_converges x hr) (half_pos hε))
    apply hfin.subset
    intro i hi
    have he : ε ≤ ‖f i‖ := le_of_not_gt fun h ↦
      hi (by simpa only [Set.mem_ofPred_eq, dist_zero_right] using h)
    obtain ⟨r, hr, hh⟩ := (Finset.lt_sup'_iff (endpoints_nonempty B)
      (f := fun r ↦ termNorm (D := D) r i (cf x i))).mp
        ((half_lt_self hε).trans_le (he.trans (hn i)))
    exact Set.mem_biUnion hr hh
  refine ⟨∑' i, f i, cf_inj ?_, IsUltrametricDist.norm_tsum_le_of_forall_le
    fun i ↦ (hn i).trans (peak_le x i)⟩
  funext j
  have hs : HasSum (fun i ↦ cf (ψ (f i)) j) (cf (ψ (∑' i, f i)) j) :=
    (hsum.hasSum.map ψ hψ).map (coefficient j) (cf_uniformContinuous j).continuous
  rw [← hs.tsum_eq]
  simp only [hf, tsum_ite_eq']

open MvPowerSeries in
private theorem noetherian_of_generator {b : D.L} {u : Series D B}
    (hu : ∀ i, cf u i = if i = 0 then b else 0)
    (hd : ∀ a : D.L, integralCoefficient a B → ∃ (d : D.L) (n : ℕ),
        Valued.v d ≤ 1 ∧ (n = 0 ∨ Valued.v d = 1) ∧ a = d * b ^ n)
    (c : Fin 1 → ℝ) [∀ i, Fact (0 < c i)] (hc : c 0 = peak D B 0 b)
    (h : ∀ i, ‖u‖ ≤ c i) {n : ℕ} (d : Fin n → ℝ) [∀ i, Fact (0 < d i)] :
    IsNoetherianRing (IsRestricted.subring (R := Series D B) d) := by
  have hφ : ∀ x, ‖(integralSeries D B).subtype x‖ ≤ ‖x‖ := fun _ ↦ le_rfl
  let ψ := restrictedEval₂ (integralSeries D B).subtype (fun _ ↦ u) hφ h
  have hψ : ∀ f, ‖ψ f‖ ≤ ‖f‖ := norm_restrictedEval₂_le _ _ hφ h
  have : IsNoetherianRing (IsRestricted.subring (R := integralSeries D B) (Sum.elim d c)) :=
    int_noetherian _
  refine TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring_of_surjective_of_sumElim
    (c := d) (d := c) ψ (C := 1) (C' := 1) (fun f ↦ by rw [one_mul]; exact hψ f) ?_
  intro x
  rw [one_mul]
  refine sum_lifts ψ (continuous_restrictedEval₂ _ _ hφ h) x fun i ↦ ?_
  obtain ⟨a, m, ha, hm, he⟩ := hd _ ((expands_iff_endpoints.mp (cf_spec x)).1 i)
  rw [he]
  exact lift_monomial hu c hc hφ h i ha m hm

open MvPowerSeries in
private theorem noetherian_series (D : CoeffField v) (B : Band) (n : ℕ) :
    IsNoetherianRing (IsRestricted.subring (R := Series D B) (fun _ : Fin n ↦ (1 : ℝ))) := by
  obtain ⟨b, hb, hbi, hd⟩ := denominator D B
  obtain ⟨u, hu⟩ := scalar_series B b hbi
  let c : Fin 1 → ℝ := fun _ ↦ peak D B 0 b
  have hp : 0 < peak D B 0 b := (termNorm_pos (leftEnd B) 0 hb).trans_le
    (Finset.le_sup' (fun s ↦ termNorm (D := D) s 0 b) (left_mem B))
  refine @noetherian_of_generator _ _ _ _ D B b u hu hd c (fun _ ↦ ⟨hp⟩) rfl ?_ n
    (fun _ ↦ 1) (fun _ ↦ ⟨one_pos⟩)
  · intro i
    rw [norm_eq_band]
    refine (band_le u).mpr fun r hr k ↦ ?_
    rw [hu]
    split
    · rename_i he
      subst k
      exact Finset.le_sup' (fun s ↦ termNorm (D := D) s 0 b) hr
    · rw [termNorm_zero]; exact hp.le

/-- The chart axioms identify any presentation with the concrete families,
including their topology and multiplication. -/
private theorem model_equiv (A : LaurentChart D B) :
    ∃ e : A.test.carrier ≃+* Series D B, Continuous e ∧ Continuous e.symm := by
  let f : A.test.carrier → Series D B := fun x ↦ (⟨A.coeff x, A.expands x⟩ : ↥(families D B))
  have hf (x) : cf (f x) = A.coeff x := rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h ↦ A.unique (congrArg cf h), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (A.range _).mpr (cf_spec y)
    exact ⟨x, cf_inj hx⟩
  let e : A.test.carrier ≃+* Series D B :=
    { Equiv.ofBijective f hbij with
      map_add' := fun x y ↦ cf_inj (by
        show cf (f (x + y)) = cf (f x + f y)
        rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun x y ↦ cf_inj (by
        show cf (f (x * y)) = cf (f x * f y)
        funext i
        rw [hf]
        exact (A.convolution x y i).unique (cf_sum (f x) (f y) i)) }
  have he (x) : cf (e x) = A.coeff x := hf x
  refine ⟨e, continuous_of_continuousAt_zero e ?_, continuous_of_continuousAt_zero e.symm ?_⟩
  · rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨c, hc⟩ := (series_topology U).mp hU
    exact (A.topology _).mpr ⟨c, fun x hx ↦ hc (e x) (by rwa [he])⟩
  · rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨c, hc⟩ := (A.topology U).mp hU
    exact (series_topology _).mpr ⟨c, fun x hx ↦ hc (e.symm x) (by rwa [← he, e.apply_symm_apply])⟩

/-- The restricted-series assertion transports across a continuous ring equivalence. -/
private theorem strongly_noetherian_of_model (A : LaurentChart D B) (n : ℕ)
    {S : Type*} [CommRing S] [TopologicalSpace S]
    (e : A.test.carrier ≃+* S) (he : Continuous e) (he' : Continuous e.symm)
    (R : Subring (MvPowerSeries (Fin n) S))
    (hR : ∀ f, f ∈ R ↔ Tendsto (fun i ↦ MvPowerSeries.coeff i f) cofinite (nhds 0))
    (hN : IsNoetherianRing R) :
    ∃ Q : Subring (MvPowerSeries (Fin n) A.test.carrier),
      (∀ f, f ∈ Q ↔ Tendsto (fun i ↦ MvPowerSeries.coeff i f) cofinite (nhds 0)) ∧
        IsNoetherianRing Q := by
  let E : MvPowerSeries (Fin n) A.test.carrier ≃+* MvPowerSeries (Fin n) S :=
    { MvPowerSeries.map e.toRingHom with
      invFun := MvPowerSeries.map e.symm.toRingHom
      left_inv := fun f ↦ MvPowerSeries.ext fun i ↦ by
        show MvPowerSeries.coeff i (MvPowerSeries.map e.symm.toRingHom
          (MvPowerSeries.map e.toRingHom f)) = _
        rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
        exact e.symm_apply_apply _
      right_inv := fun f ↦ MvPowerSeries.ext fun i ↦ by
        show MvPowerSeries.coeff i (MvPowerSeries.map e.toRingHom
          (MvPowerSeries.map e.symm.toRingHom f)) = _
        rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
        exact e.apply_symm_apply _ }
  refine ⟨R.map E.symm.toRingHom, ?_,
    isNoetherianRing_of_ringEquiv _ (RingEquiv.subringMap (s := R) E.symm)⟩
  intro f
  have hmap : R.map E.symm.toRingHom = R.comap E.toRingHom :=
    Subring.map_equiv_eq_comap_symm E.symm R
  rw [hmap, Subring.mem_comap, hR]
  show (Tendsto (fun i ↦ MvPowerSeries.coeff i (MvPowerSeries.map e.toRingHom f))
    cofinite (nhds 0)) ↔ _
  simp only [MvPowerSeries.coeff_map]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
      RingEquiv.symm_apply_apply, map_zero] using (he'.tendsto 0).comp h
  · simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
      map_zero] using (he.tendsto 0).comp h

end

/-- Paper: Complete IV.1.4.2, p. 386. Strong noetherianity stated for the
rings of restricted power series, with arbitrary finite variable set Fin n.
The coefficients tend to zero in the displayed chart topology. -/
theorem LaurentChart.strongly_noetherian (n : ℕ) :
    ∃ R : Subring (MvPowerSeries (Fin n) A.test.carrier),
      (∀ f, f ∈ R ↔ Filter.Tendsto (fun i ↦ MvPowerSeries.coeff i f)
        Filter.cofinite (nhds 0)) ∧ IsNoetherianRing R := by
  obtain ⟨e, he, he'⟩ := model_equiv A
  refine strongly_noetherian_of_model A n e he he' _ ?_ (noetherian_series D B n)
  intro f
  rw [MvPowerSeries.IsRestricted.mem_subring, MvPowerSeries.IsRestricted]
  simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one]
  exact tendsto_zero_iff_norm_tendsto_zero.symm

/-- Paper: Complete IV.1.4.2.2, p. 387. The annulus is a domain even after
finite extension of the coefficient field. -/
theorem LaurentChart.domain : IsDomain A.test.carrier := by
  obtain ⟨n, _⟩ : ∃ n : MulRingNorm A.test.carrier, Continuous n := by
    cases B with
    | integral N _ =>
      obtain ⟨n, hn, _⟩ := A.gauss N rfl
      exact ⟨n, hn⟩
    | mixed l _ _ _ =>
      obtain ⟨n, hn, _⟩ := A.gauss l (Or.inl rfl)
      exact ⟨n, hn⟩
  have : Nontrivial A.test.carrier := ⟨0, 1, fun h ↦
    zero_ne_one ((map_zero n).symm.trans ((congrArg n h).trans (map_one n)))⟩
  have : NoZeroDivisors A.test.carrier := by
    constructor
    intro x y h
    by_contra! hne
    have hn := mul_ne_zero (n.toAbsoluteValue.ne_zero hne.1) (n.toAbsoluteValue.ne_zero hne.2)
    exact hn ((map_mul n.toAbsoluteValue x y).symm.trans
      ((congrArg n.toAbsoluteValue h).trans (map_zero _)))
  exact NoZeroDivisors.to_isDomain _

/-- The image of a constant from the ring of integers of the coefficient field. -/
theorem LaurentChart.exists_constant (b : D.L) (hb : Valued.v b ≤ 1) :
    ∃! x, ∀ i, A.coeff x i = if i.val = 0 then b else 0 := by
  let a : exponents v.p → D.L := fun i ↦ if i.val = 0 then b else 0
  have hc (r : ℚ) : Converges D r a := by
    intro c
    apply (Set.finite_singleton (0 : exponents v.p)).subset
    intro i hi
    exact Subtype.ext (Classical.byContradiction (fun h ↦ hi.1 (ite_eq_right h)))
  have ha : Expands D a B := by
    cases B with
    | mixed => exact ⟨hc _, hc _⟩
    | integral =>
      refine ⟨fun i ↦ ?_, hc _⟩
      dsimp only [a]
      split
      · exact hb
      · rw [map_zero]
        exact zero_le_one
  obtain ⟨x, hx, hu⟩ := A.existsUnique_of_expands a ha
  exact ⟨x, congrFun hx, fun y hy ↦ hu y (funext hy)⟩

theorem CoeffField.uniformizer_integral (D : CoeffField v) :
    Valued.v D.uniformizer ≤ 1 := by
  rw [D.normalized, WithZero.exp_le_one_iff]
  decide

/-- The upstairs uniformizer, as a function on the chart. -/
def LaurentChart.uniformizer : A.test.carrier :=
  (A.exists_constant D.uniformizer D.uniformizer_integral).exists.choose

/-- The coefficients of the upstairs uniformizer. -/
theorem LaurentChart.uniformizer_coeff (i : exponents v.p) :
    A.coeff A.uniformizer i = if i.val = 0 then D.uniformizer else 0 := by
  exact (A.exists_constant D.uniformizer D.uniformizer_integral).exists.choose_spec i

section

universe w

variable {H : Type w} [Field H] [NumberField H] {v : ChartPlace H} {D : CoeffField v}

private theorem weight_pow (r : ℚ) (i : exponents v.p) (b : D.L) (n : ℕ) :
    weight D r (n • i) (b ^ n) = (n : ℚ) * weight D r i b := by
  simp only [weight, ord, map_pow, WithZero.log_pow, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast, AddSubgroupClass.coe_nsmul]
  ring

/-- A geometric Laurent series converges precisely at the endpoints where its
generating monomial has positive weight. -/
private theorem geometricCoefficients (i : exponents v.p) (hi : i ≠ 0) (b : D.L) (hb : b ≠ 0) :
    ∃ a : exponents v.p → D.L,
      (Valued.v b ≤ 1 → ∀ j, Valued.v (a j) ≤ 1) ∧
      ∀ r, Converges D r a ↔ 0 < weight D r i b := by
  have hival : i.val ≠ 0 := fun h ↦ hi (Subtype.ext h)
  let f : ℕ → exponents v.p := fun n ↦ n • i
  have hf : Function.Injective f := by
    intro m n h
    have h' : (m : ℚ) * i.val = (n : ℚ) * i.val := by
      simpa only [f, AddSubgroupClass.coe_nsmul, nsmul_eq_mul] using congrArg Subtype.val h
    exact_mod_cast mul_right_cancel₀ hival h'
  let a : exponents v.p → D.L := Function.extend f (fun n ↦ b ^ n) 0
  have ha (n : ℕ) : a (f n) = b ^ n := hf.extend_apply _ _ _
  have hz (j) (hj : j ∉ Set.range f) : a j = 0 :=
    Function.extend_apply' _ _ _ hj
  refine ⟨a, ?_, fun r ↦ ?_⟩
  · intro hb' j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨n, rfl⟩ := hj
      rw [ha, map_pow]
      exact pow_le_one₀ zero_le hb'
    · rw [hz j hj, map_zero]
      exact zero_le_one
  · refine ⟨fun hc ↦ ?_, fun hp c ↦ ?_⟩
    · by_contra! hn
      have hsub : Set.range f ⊆ {j | a j ≠ 0 ∧ weight D r j (a j) ≤ 0} := by
        rintro _ ⟨n, rfl⟩
        rw [Set.mem_ofPred_eq, ha, weight_pow]
        exact ⟨pow_ne_zero _ hb, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn⟩
      exact (Set.infinite_range_of_injective hf) ((hc 0).subset hsub)
    · obtain ⟨k, hk⟩ := exists_nat_gt (c / weight D r i b)
      have hkc : c < (k : ℚ) * weight D r i b := (div_lt_iff₀ hp).mp hk
      apply (((Finset.range k).finite_toSet).image f).subset
      intro j hj
      rw [Set.mem_ofPred_eq] at hj
      have hj' : j ∈ Set.range f := by
        by_contra hnot
        exact hj.1 (hz j hnot)
      obtain ⟨n, rfl⟩ := hj'
      rw [ha, weight_pow] at hj
      refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
      by_contra! hkn
      exact (hkc.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hp.le)).not_ge hj.2

private theorem restriction_weight_nonneg {B C : Band}
    (h : ∀ a, Expands D a B → Expands D a C) (i : exponents v.p) (b : D.L)
    (hb : b ≠ 0) (hbint : integralCoefficient b B)
    (hB : ∀ r ∈ endpoints B, 0 ≤ weight D r i b) :
    ∀ r ∈ endpoints C, 0 ≤ weight D r i b := by
  intro r hr
  by_contra! hn
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (-weight D r i b))
  have hk' := (div_lt_iff₀ (neg_pos.mpr hn)).mp hk
  let j := k • i + rootIndex v.p 0
  have hw (s : ℚ) : weight D s j (b ^ k) = (k : ℚ) * weight D s i b + 1 := by
    rw [← weight_pow]
    simp only [j, weight, AddSubgroup.coe_add, rootIndex, pow_zero, inv_one]
    ring
  have hB' (s : ℚ) (hs : s ∈ endpoints B) : 0 < weight D s j (b ^ k) := by
    rw [hw]
    linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℚ) ≤ k) (hB s hs)]
  have hC' : weight D r j (b ^ k) < 0 := by
    rw [hw]
    linarith
  have hj : j ≠ 0 := by
    intro hj
    have hrpos := endpoint_pos hr
    have hord : ord D (b ^ k) < 0 := by
      rw [hj, weight] at hC'
      by_contra! hnord
      rw [ZeroMemClass.coe_zero, zero_add] at hC'
      exact hC'.not_ge (mul_nonneg hrpos.le hnord)
    have hneg (s : ℚ) (hs : s ∈ endpoints B) : False := by
      have hs' := hB' s hs
      rw [hj, weight, ZeroMemClass.coe_zero, zero_add] at hs'
      exact (mul_neg_of_pos_of_neg (endpoint_pos hs) hord).not_gt hs'
    cases B with
    | integral N _ => exact hneg N (Finset.mem_singleton_self _)
    | mixed l r _ _ => exact hneg l (Finset.mem_insert_self _ _)
  obtain ⟨a, hint, hconv⟩ := geometricCoefficients j hj (b ^ k) (pow_ne_zero _ hb)
  have ha : Expands D a B := by
    refine expands_iff_endpoints.mpr ⟨?_, fun s hs ↦ (hconv s).mpr (hB' s hs)⟩
    cases B with
    | integral => exact hint (by rw [map_pow]; exact pow_le_one₀ zero_le hbint)
    | mixed => intro _; trivial
  exact hC'.not_gt ((hconv r).mp ((expands_iff_endpoints.mp (h a ha)).2 r hr))

private theorem restriction_bound {B C : Band}
    (h : ∀ a, Expands D a B → Expands D a C) {a : exponents v.p → D.L}
    (ha : Expands D a B) (n : ℕ) (hb : B.bound D a (-(n : ℚ))) :
    C.bound D a (-(n : ℚ)) := by
  apply bound_iff_endpoints.mpr
  intro r hr i hi
  let j := i - n • rootIndex v.p 0
  have hw (s : ℚ) : weight D s j (a i) = weight D s i (a i) - (n : ℚ) := by
    simp only [j, weight, AddSubgroup.coe_sub, AddSubgroupClass.coe_nsmul, rootIndex, pow_zero,
      inv_one, nsmul_eq_mul, mul_one]
    ring
  have hbint := (expands_iff_endpoints.mp ha).1 i
  have hB (s : ℚ) (hs : s ∈ endpoints B) : 0 ≤ weight D s j (a i) := by
    rw [hw, sub_nonneg]
    simpa only [neg_neg] using bound_iff_endpoints.mp hb s hs i hi
  simpa only [hw, sub_nonneg, neg_neg] using restriction_weight_nonneg h j (a i) hi hbint hB r hr

end

/-- Paper: Complete IV.1.4.2, p. 386. Restriction on functions is the
continuous homomorphism retaining every Laurent coefficient. -/
theorem LaurentChart.restriction {C : Band} (Z : LaurentChart D C)
    (h : ∀ a, Expands D a B → Expands D a C) :
    ∃! f : A.test ⟶ Z.test, ∀ x, Z.coeff (f.toRingHom x) = A.coeff x := by
  have hex (x : A.test.carrier) := (Z.range _).mpr (h _ (A.expands x))
  let f := fun x ↦ (hex x).choose
  have hf (x) : Z.coeff (f x) = A.coeff x := (hex x).choose_spec
  let F : A.test.carrier →+* Z.test.carrier :=
    { toFun := f
      map_zero' := Z.unique ((hf 0).trans ((map_zero A.coeff).trans (map_zero Z.coeff).symm))
      map_one' := Z.ext fun i ↦ by rw [congrFun (hf 1) i, A.one, Z.one]
      map_add' := fun x y ↦ Z.unique (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun x y ↦ Z.ext fun i ↦ by
        rw [congrFun (hf (x * y)) i]
        have hs := Z.convolution (f x) (f y) i
        rw [hf, hf] at hs
        exact (A.convolution x y i).unique hs }
  have hF : Continuous F := by
    apply continuous_of_continuousAt_zero F
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨c, hc⟩ := (Z.topology U).mp hU
    obtain ⟨n, hn⟩ := exists_nat_gt (-c)
    apply (A.topology _).mpr
    refine ⟨-(n : ℚ), fun x hx ↦ hc (F x) ?_⟩
    have hbound := restriction_bound h (A.expands x) n hx
    rw [show Z.coeff (F x) = A.coeff x from hf x]
    exact bound_iff_endpoints.mpr fun r hr i hi ↦
      hn.le.trans (by simpa only [neg_neg] using bound_iff_endpoints.mp hbound r hr i hi)
  refine ⟨{ toRingHom := F
            continuous_toRingHom := hF
            map_mem_plus := ?_
            commutes := ?_ }, hf, ?_⟩
  · intro x hx
    rw [A.plus, Huber.mem_powerBoundedSubring] at hx
    rw [Z.plus, Huber.mem_powerBoundedSubring]
    obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := A.test.carrier)
    exact hx.map_of_isPseudoUniformizer ht hF.continuousAt
  · apply RingHom.ext
    intro b
    apply Z.ext
    intro i
    rw [RingHom.comp_apply, show Z.coeff (F (A.test.algebraMapB b)) = A.coeff (A.test.algebraMapB b)
      from hf _, A.constants, Z.constants]
  · intro g hg
    apply UniformTateTest.Hom.ext
    exact RingHom.ext fun x ↦ Z.unique ((hg x).trans (hf x).symm)

/-- Paper: Complete IV.1.4.2.2, p. 387. One U_N and its exhaustion away
from π = 0. The upper endpoint index is strictly larger than N. -/
structure Exhaustion (D : CoeffField v) (N : ℕ) where
  hN : 1 < N
  integral : LaurentChart D (.integral N hN)
  mixed : ∀ m : {M : ℕ // N < M}, LaurentChart D (closed N m.val hN m.property)

variable {N : ℕ} (X : Exhaustion D N)

/-- Build a simultaneous family on the given integral chart. -/
@[expose] def exhaust {hN : 1 < N} (A : LaurentChart D (.integral N hN)) : Exhaustion D N :=
  ⟨hN, A, fun _ ↦ (laurentChart_nonempty D _).some⟩

theorem exhaust_integral {hN : 1 < N} (A : LaurentChart D (.integral N hN)) :
    (exhaust A).integral = A := rfl

/-- Restriction from A_N to the two-endpoint ring. -/
theorem Exhaustion.existsUnique_res (m : {M : ℕ // N < M}) :
    ∃! f : X.integral.test ⟶ (X.mixed m).test,
      ∀ x, (X.mixed m).coeff (f.toRingHom x) = X.integral.coeff x := by
  apply X.integral.restriction
  intro a ha
  have hm : (N : ℚ) ≤ m.val := by exact_mod_cast m.property.le
  exact ⟨ha.2, ha.2.of_integral ha.1 hm⟩

/-- Paper: Complete IV.1.4.2, p. 386. The coefficient-preserving restriction. -/
def Exhaustion.res (m : {M : ℕ // N < M}) : X.integral.test ⟶ (X.mixed m).test :=
  (X.existsUnique_res m).exists.choose

theorem Exhaustion.res_coeff (m : {M : ℕ // N < M}) (x : X.integral.test.carrier) :
    (X.mixed m).coeff ((X.res m).toRingHom x) = X.integral.coeff x :=
  (X.existsUnique_res m).exists.choose_spec x

/-- Paper: Complete IV.1.4.2.2, p. 387. Restriction to even one closed
band in the exhaustion is injective. -/
theorem Exhaustion.res_injective (m : {M : ℕ // N < M}) :
    Function.Injective (X.res m).toRingHom := by
  intro x y h
  apply X.integral.unique
  rw [← X.res_coeff m, ← X.res_coeff m y, h]

/-- Restrict from a larger mixed band to a smaller one. -/
theorem Exhaustion.existsUnique_transition (m k : {M : ℕ // N < M}) (h : m ≤ k) :
    ∃! f : (X.mixed k).test ⟶ (X.mixed m).test,
      ∀ x, (X.mixed m).coeff (f.toRingHom x) = (X.mixed k).coeff x := by
  apply (X.mixed k).restriction
  intro a ha
  have hn : (N : ℚ) ≤ m.val := by exact_mod_cast m.property.le
  have hm : (m.val : ℚ) ≤ k.val := by exact_mod_cast (show m.val ≤ k.val from h)
  exact ⟨ha.1, ha.1.between ha.2 hn hm⟩

/-- The transition used to compare restrictions to different mixed annuli. -/
def Exhaustion.transition (m k : {M : ℕ // N < M}) (h : m ≤ k) :
    (X.mixed k).test ⟶ (X.mixed m).test :=
  (X.existsUnique_transition m k h).exists.choose

theorem Exhaustion.transition_coeff (m k : {M : ℕ // N < M}) (h : m ≤ k)
    (x : (X.mixed k).test.carrier) :
    (X.mixed m).coeff ((X.transition m k h).toRingHom x) = (X.mixed k).coeff x :=
  (X.existsUnique_transition m k h).exists.choose_spec x

/-- Paper: Complete IV.1.4.2.2, p. 387. An analytic function on the union of
mixed bands is a compatible family. -/
@[expose] def Exhaustion.Compatible (f : ∀ m, (X.mixed m).test.carrier) : Prop :=
  ∀ m k h, (X.transition m k h).toRingHom (f k) = f m

/-- Paper: Complete IV.1.4.2.2, p. 387. Compatibility forces identical coefficients. -/
theorem Exhaustion.same_coeff {f : ∀ m, (X.mixed m).test.carrier} (hf : X.Compatible f)
    (m k : {M : ℕ // N < M}) : (X.mixed m).coeff (f m) = (X.mixed k).coeff (f k) := by
  have aux : ∀ i j, i ≤ j → (X.mixed i).coeff (f i) = (X.mixed j).coeff (f j) := by
    intro i j h
    rw [← hf i j h]
    exact (X.existsUnique_transition i j h).exists.choose_spec _
  exact (le_total m k).elim (aux m k) (fun h ↦ (aux k m h).symm)

/-- Paper: Complete IV.1.4.2.2, p. 387. A uniform Gauss bound on the mixed
locus gives a unique analytic extension to U_N. -/
theorem Exhaustion.extend_bounded (f : ∀ m, (X.mixed m).test.carrier) (hf : X.Compatible f)
    (c : ℚ) (hb : ∀ m, BoundedAt D m.val c ((X.mixed m).coeff (f m))) :
    ∃! x, ∀ m, (X.res m).toRingHom x = f m := by
  let k : {M : ℕ // N < M} := ⟨N+1, Nat.lt_succ_self N⟩
  have h := expands_of_bounded D N X.hN ((X.mixed k).coeff (f k)) c
    (fun M hM ↦ by
      rw [X.same_coeff hf k ⟨M, hM⟩]
      exact (X.mixed ⟨M, hM⟩).expands _)
    (fun M hM ↦ by
      rw [X.same_coeff hf k ⟨M, hM⟩]
      exact hb ⟨M, hM⟩)
  obtain ⟨x, hx⟩ := (X.integral.range _).mpr h
  have he (m) : (X.res m).toRingHom x = f m :=
    (X.mixed m).unique ((X.res_coeff m x).trans (hx.trans (X.same_coeff hf k m)))
  exact ⟨x, he, fun _ hy ↦ X.res_injective k ((hy k).trans (he k).symm)⟩

/-- A simultaneous check of the chart, its restrictions and the bounded
extension interface on the nonconstant function t^(1/p). -/
theorem exhaustion_witness (D : CoeffField v) :
    ∃ (X : Exhaustion D 2) (x : X.integral.test.carrier),
      x ≠ 0 ∧ X.integral.coeff x (rootIndex v.p 1) = 1 ∧ X.integral.coeff x 0 = 0 ∧
      let f := fun m ↦ (X.res m).toRingHom x
      X.Compatible f ∧ (∀ m, BoundedAt D m.val 0 ((X.mixed m).coeff (f m))) ∧
      ∃! y, ∀ m, (X.res m).toRingHom y = f m := by
  obtain ⟨_, _, a, h1, h0, ha, hb⟩ := band_witness D
  let Y := exhaust (laurentChart_nonempty D (.integral 2 (by decide))).some
  obtain ⟨x, hx⟩ := (Y.integral.range _).mpr ha
  refine ⟨Y, x, ?_, hx.symm ▸ h1, hx.symm ▸ h0, ?_, ?_, ?_⟩
  · intro e
    rw [← hx, e, map_zero] at h1
    exact zero_ne_one h1
  · intro m k h
    apply (Y.mixed m).unique
    exact ((Y.existsUnique_transition m k h).exists.choose_spec _).trans
      ((Y.res_coeff k x).trans (Y.res_coeff m x).symm)
  · intro m
    rw [Y.res_coeff, hx]
    exact (hb m.val m.property).2
  · exact ⟨x, fun _ ↦ rfl, fun _ h ↦ Y.res_injective ⟨3, by decide⟩ (h _)⟩

end LocalChart

end Masullo.PartIV.Chapter1
