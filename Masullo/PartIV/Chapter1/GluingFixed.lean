module

public import Masullo.PartIV.Chapter1.GluingSequence
import Masullo.PartIV.Chapter1.GluingFixed_Imports

/-! Complete IV.1.5.1 (2026-12-13), the fixed-place array (p. 388). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

/-- Paper: Complete IV.1.5.1, p. 388. The numerical lower bound in the
induction, with ρ-exponents written additively. -/
theorem array_step_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hε : 0 < ε) (hε' : ε < 1) (j : ℕ) :
    δ * (1 + (j + 1 : ℝ) * ε) ≤
      min (δ * (1 + j * ε) + ε) (2 * (δ * (1 + j * ε))) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjε : 0 ≤ (j : ℝ) * ε := mul_nonneg hj hε.le
  refine le_min ?_ ?_
  · calc
      δ * (1 + (j + 1 : ℝ) * ε) = δ * (1 + j * ε) + δ * ε := by ring
      _ ≤ δ * (1 + j * ε) + ε :=
        add_le_add_right (mul_le_of_le_one_left hε.le hδ') _
  · calc
      δ * (1 + (j + 1 : ℝ) * ε) ≤ δ * (2 * (1 + j * ε)) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = 2 * (δ * (1 + j * ε)) := by ring

/-- Paper: Complete IV.1.5.1, p. 388. Cofiniteness on pairs after
normalizing h, including the finitely many initial rows. -/
theorem array_rescaling_limit (ε : ℕ → ℝ) (h : ∀ i, 0 < ε i)
    (h₀ : Tendsto ε cofinite (𝓝 0)) :
    Tendsto (fun k : ℕ × ℕ ↦ ε k.1 / (1 + k.2 * ε k.1)) cofinite (𝓝 0) := by
  have hden (i j : ℕ) : 1 ≤ 1 + (j : ℝ) * ε i :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (h i).le)
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun k ↦
    ha.trans (div_pos (h k.1) (zero_lt_one.trans_le (hden _ _))), ?_⟩
  intro b hb
  have hrows : {i | ¬ ε i < b}.Finite := (tendsto_order.mp h₀).2 b hb
  obtain ⟨N, hN⟩ := exists_nat_gt b⁻¹
  filter_upwards [(hrows.prod (Set.finite_Iio N)).eventually_cofinite_notMem] with k hk
  by_cases hi : ε k.1 < b
  · exact (div_le_self (h _).le (hden _ _)).trans_lt hi
  · have hj : N ≤ k.2 := le_of_not_gt fun hj ↦ hk ⟨hi, hj⟩
    have hNj : b⁻¹ < (k.2 : ℝ) := hN.trans_le (Nat.cast_le.mpr hj)
    have hb' : 1 < (k.2 : ℝ) * b := (inv_lt_iff_one_lt_mul₀ hb).mp hNj
    apply (div_lt_iff₀ (zero_lt_one.trans_le (hden _ _))).mpr
    calc
      ε k.1 = 1 * ε k.1 := (one_mul _).symm
      _ < ((k.2 : ℝ) * b) * ε k.1 := mul_lt_mul_of_pos_right hb' (h _)
      _ ≤ b * (1 + (k.2 : ℝ) * ε k.1) := by linarith

/-- Paper: Complete IV.1.5.1, p. 388. Uniform equivalence of adjacent
normalizations (the ratio and its reciprocal are bounded by two). -/
theorem array_shift_ratio (ε : ℝ) (h : 0 < ε) (h' : ε < 1) (j : ℕ) :
    1 ≤ (1 + (j + 1 : ℝ) * ε) / (1 + j * ε) ∧
      (1 + (j + 1 : ℝ) * ε) / (1 + j * ε) ≤ 2 := by
  have hj : 0 ≤ (j : ℝ) * ε := mul_nonneg (Nat.cast_nonneg j) h.le
  have hd : 0 < 1 + (j : ℝ) * ε := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

namespace Approach

variable {U : TestOverX M} (X : Approach U ρ) (v : ChartPlace H)

/-- Paper: Complete IV.1.5.1, p. 388. The finitely many possible
special-fibre indices and large valuations are discarded first. -/
theorem small_eventually (hv : ∀ i, X.over i v) :
    ∀ᶠ i in cofinite, ρ < (X.x i).seminorm (v.p : U.test.carrier) := by
  have hp : (v.p : 𝓞 H) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  have ht := (tendsto_order.mp (X.constants _ hp)).1 ρ X.lt
  simpa only [map_natCast] using ht

/-- Paper: Complete IV.1.5.1, p. 388. Fixed-place data after the cut.
Writing the valuation by its exponential avoids assigning a finite
valuation to zero. -/
structure Fixed where
  centre : ∀ i, X.over i v
  ε : ℕ → ℝ
  pos : ∀ i, 0 < ε i
  lt : ∀ i, ε i < 1
  norm_p : ∀ i, (X.x i).seminorm (v.p : U.test.carrier) = ρ ^ ε i

/-- Paper: Complete IV.1.5.1, p. 388. Take the positive logarithmic ratio after the cut. -/
theorem fixed_nonempty (hv : ∀ i, X.over i v)
    (hs : ∀ i, ρ < (X.x i).seminorm (v.p : U.test.carrier)) :
    Nonempty (X.Fixed v) := by
  let q (i : ℕ) := (X.x i).seminorm (v.p : U.test.carrier)
  have hq (i : ℕ) : 0 < q i := X.pos.trans (hs i)
  have hq' (i : ℕ) : q i < 1 := by
    simpa only [q, map_natCast] using (hv i (v.p : 𝓞 H)).mp v.above
  have hlog := Real.log_neg X.pos X.lt
  refine ⟨⟨hv, fun i ↦ Real.log (q i) / Real.log ρ, ?_, ?_, ?_⟩⟩
  · exact fun i ↦ div_pos_of_neg_of_neg (Real.log_neg (hq i) (hq' i)) hlog
  · intro i
    rw [div_lt_one_of_neg hlog]
    exact Real.log_lt_log X.pos (hs i)
  · intro i
    rw [Real.rpow_def_of_pos X.pos, mul_comm (Real.log ρ), div_mul_cancel₀ _ hlog.ne,
      Real.exp_log (hq i)]

namespace Fixed

variable {X v} (D : X.Fixed v)

/-- Paper: Complete IV.1.5.1, p. 388. The valuations of p tend to zero along the rows. -/
theorem tends_zero : Tendsto D.ε cofinite (𝓝 0) := by
  have hp : (v.p : 𝓞 H) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  have ht : Tendsto (fun i ↦ (X.x i).seminorm (v.p : U.test.carrier)) cofinite (𝓝 1) := by
    simpa only [map_natCast] using X.constants _ hp
  have hlog := (Real.log_neg X.pos X.lt).ne
  have h := (ht.log one_ne_zero).div_const (Real.log ρ)
  rw [Real.log_one, zero_div] at h
  refine h.congr fun i ↦ ?_
  rw [D.norm_p, Real.log_rpow X.pos, mul_div_cancel_right₀ _ hlog]

section

private theorem eval_prime_step (S : UniformTateTest (𝓞 H)) (p : ℕ) (y : S.carrier)
    (hy : IsTopologicallyNilpotent y) :
    ∃ b : S.plus, S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy =
      y * ((p : S.carrier) + y * b.val) := by
  let f := M.action.act (p : 𝓞 F)
  let P := f.toPowerSeries
  let Q := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) P
  have h₀ : P.constantCoeff = 0 := f.zero_constantCoeff
  have h₁ : PowerSeries.coeff 1 P = (p : 𝓞 H) := by
    dsimp only [P, f]
    rw [M.action.coeff_one_act, map_natCast]
  have hP : P = PowerSeries.C (p : 𝓞 H) * PowerSeries.X + Q * PowerSeries.X ^ 2 := by
    have h := PowerSeries.eq_shift_mul_X_add_const P
    rw [h₀, map_zero, add_zero] at h
    have h' := PowerSeries.eq_shift_mul_X_add_const
      (PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) P))
    rw [PowerSeries.constantCoeff_mk, zero_add, h₁] at h'
    have hQ : PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1)
        (PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + 1) P))) = Q := by
      ext n
      simp only [Q, PowerSeries.coeff_mk, Nat.add_assoc, one_add_one_eq_two]
    rw [h, h', hQ]
    ring
  let _ : UniformSpace (𝓞 H) := ⊥
  have : DiscreteUniformity (𝓞 H) := ⟨rfl⟩
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let z : S.plus := ⟨y, S.mem_plus_of_isTopologicallyNilpotent hy⟩
  have hz : PowerSeries.HasEval z := S.isTopologicallyNilpotent_plus hy
  have hφ : Continuous S.plusRingHom := continuous_of_discreteTopology
  let E := PowerSeries.eval₂Hom hφ hz
  have hX : (E PowerSeries.X).val = y :=
    congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hφ hz) _).trans
      (PowerSeries.eval₂_X _ _))
  have hC : E (PowerSeries.C (p : 𝓞 H)) = S.plusRingHom p :=
    (congrFun (PowerSeries.coe_eval₂Hom hφ hz) _).trans (PowerSeries.eval₂_C _ _ _)
  have hsum := (PowerSeries.hasSum_eval₂ hφ hz P).map S.plus.subtype continuous_subtypeVal
  rw [← congrFun (PowerSeries.coe_eval₂Hom hφ hz) P] at hsum
  let E' := S.plus.subtype.comp E
  have heval : S.evalFormalEndo f y hy = E' P := (S.hasSum_evalFormalEndo f y hy).unique hsum
  have hX' : E' PowerSeries.X = y := hX
  have hC' : E' (PowerSeries.C (p : 𝓞 H)) = (p : S.carrier) :=
    (congrArg Subtype.val hC).trans (map_natCast (S.plus.subtype.comp S.plusRingHom) p)
  refine ⟨E Q, show S.evalFormalEndo f y hy = y * ((p : S.carrier) + y * E' Q) from ?_⟩
  rw [heval, hP, map_add, map_mul, map_mul, map_pow, hX', hC']
  ring

private theorem iterate_prime_step (U : TestOverX M) (v : ChartPlace H) (j : ℕ) (n : ℕ+) :
    let y := ((pUnit F v.p v.prime ^ j) • U.pt).coord n
    ∃ b : U.test.plus,
      ((pUnit F v.p v.prime ^ (j + 1)) • U.pt).coord n =
        y * ((v.p : U.test.carrier) + y * b.val) := by
  let p := pUnit F v.p v.prime
  let x := p ^ j • U.pt
  have hp : algebraMap (𝓞 F) F (v.p : 𝓞 F) = (1 : ℕ+) * (p : F) := by
    simp only [p, map_natCast, PNat.val_ofNat, Nat.cast_one, one_mul, pUnit, Units.val_mk0]
  obtain ⟨b, hb⟩ := eval_prime_step (M := M) U.test v.p (x.coord n) (x.isTopologicallyNilpotent n)
  have h : ((p ^ (j + 1)) • U.pt).coord n =
      U.test.evalFormalEndo (M.action.act (v.p : 𝓞 F)) (x.coord n) (x.isTopologicallyNilpotent n) := by
    rw [pow_succ', mul_smul]
    simpa only [one_mul] using scalarAct_coord_of_mul_eq M U.test x p hp n
  exact ⟨b, h.trans hb⟩

end

/-- Paper: Complete (IV.1.5.1.1), p. 388. Strict dominance of the
linear term gives the exact valuation of the first coordinate. -/
theorem first (i j : ℕ) :
    (X.x i).seminorm (((pUnit F v.p v.prime ^ j) • U.pt).coord 1) =
      ρ ^ (1 + j * D.ε i) := by
  let q := (X.x i).seminorm
  have hp : q (v.p : U.test.carrier) = ρ ^ D.ε i := D.norm_p i
  induction j with
  | zero => simpa only [pow_zero, one_smul, Nat.cast_zero, zero_mul, add_zero, Real.rpow_one]
      using (X.x i).normalized
  | succ j ih =>
    let y := ((pUnit F v.p v.prime ^ j) • U.pt).coord 1
    obtain ⟨b, hb⟩ := iterate_prime_step U v j 1
    have hy : q y = ρ ^ (1 + (j : ℝ) * D.ε i) := ih
    have he : D.ε i < 1 + (j : ℝ) * D.ε i :=
      (D.lt i).trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (D.pos i).le))
    have hsmall : q (y * b.val) < q (v.p : U.test.carrier) := by
      rw [map_mul, hp, hy]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg X.pos.le _) ((X.x i).le_one_on_plus _ b.prop)).trans_lt
        (Real.rpow_lt_rpow_of_exponent_gt X.pos X.lt he)
    have hdom : q ((v.p : U.test.carrier) + y * b.val) = q (v.p : U.test.carrier) :=
      ((X.x i).isNonarchimedean.add_eq_max_of_ne (map_neg_eq_map q) hsmall.ne').trans
        (max_eq_left hsmall.le)
    have hq := congrArg q hb
    rw [map_mul, hdom, hp, hy, ← Real.rpow_add X.pos] at hq
    exact hq.trans (congrArg (fun a : ℝ ↦ ρ ^ a) (by rw [Nat.cast_succ]; ring))

/-- Paper: Complete IV.1.5.1, p. 388. The estimate for one application
of the formal endomorphism, also when a coordinate vanishes. -/
theorem recurrence (i j : ℕ) (n : ℕ+) :
    let a := (X.x i).seminorm (((pUnit F v.p v.prime ^ j) • U.pt).coord n)
    (X.x i).seminorm (((pUnit F v.p v.prime ^ (j + 1)) • U.pt).coord n) ≤
      max (ρ ^ D.ε i * a) (a ^ 2) := by
  let q := (X.x i).seminorm
  let y := ((pUnit F v.p v.prime ^ j) • U.pt).coord n
  obtain ⟨b, hb⟩ := iterate_prime_step U v j n
  have h := congrArg q hb
  rw [map_mul] at h
  calc
    _ = q y * q ((v.p : U.test.carrier) + y * b.val) := h
    _ ≤ q y * max (ρ ^ D.ε i) (q y) := by
      apply mul_le_mul_of_nonneg_left _ (apply_nonneg q y)
      refine ((X.x i).isNonarchimedean _ _).trans (max_le_max (D.norm_p i).le ?_)
      rw [map_mul]
      exact mul_le_of_le_one_right (apply_nonneg q y) ((X.x i).le_one_on_plus _ b.prop)
    _ = _ := by
      rw [mul_max_of_nonneg _ _ (apply_nonneg q y), mul_comm (q y) (ρ ^ D.ε i), pow_two]

/-- Paper: Complete (IV.1.5.1.1), p. 388. The same δ works for the
whole array, before renormalization. -/
theorem coordinate (n : ℕ+) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : ∀ i, (X.x i).seminorm (U.pt.coord n) ≤ ρ ^ δ) (i j : ℕ) :
    (X.x i).seminorm (((pUnit F v.p v.prime ^ j) • U.pt).coord n) ≤
      ρ ^ (δ * (1 + j * D.ε i)) := by
  induction j with
  | zero => simpa only [pow_zero, one_smul, Nat.cast_zero, zero_mul, add_zero, mul_one] using hn i
  | succ j ih =>
    let a := (X.x i).seminorm (((pUnit F v.p v.prime ^ j) • U.pt).coord n)
    let t := δ * (1 + (j : ℝ) * D.ε i)
    let s := δ * (1 + ((j : ℝ) + 1) * D.ε i)
    have hstep : s ≤ min (t + D.ε i) (2 * t) :=
      array_step_bound hδ hδ' (D.pos i) (D.lt i) j
    rw [Nat.cast_succ]
    refine (D.recurrence i j n).trans (max_le ?_ ?_)
    · calc
        ρ ^ D.ε i * a ≤ ρ ^ D.ε i * ρ ^ t :=
          mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg X.pos.le _)
        _ = ρ ^ (t + D.ε i) := by rw [Real.rpow_add X.pos, mul_comm]
        _ ≤ ρ ^ s := Real.rpow_le_rpow_of_exponent_ge X.pos X.lt.le (hstep.trans (min_le_left _ _))
    · calc
        a ^ 2 ≤ (ρ ^ t) ^ 2 := pow_le_pow_left₀ (apply_nonneg (X.x i).seminorm _) ih _
        _ = ρ ^ (2 * t) := by rw [pow_two, ← Real.rpow_add X.pos, two_mul]
        _ ≤ ρ ^ s := Real.rpow_le_rpow_of_exponent_ge X.pos X.lt.le (hstep.trans (min_le_right _ _))

section

private theorem residue_iterate_eq (X : Approach U ρ) (v : ChartPlace H) (i j : ℕ) (n : ℕ+) :
    (((pUnit F v.p v.prime ^ j) • (X.family.member i).pt).coord n : (X.x i).CompletedResidueField) =
      (X.x i).residueMap (((pUnit F v.p v.prime ^ j) • U.pt).coord n) := by
  let f := (X.x i).residueFieldTestHom X.pos X.lt
  let a := pUnit F v.p v.prime ^ j
  calc
    _ = (((a • U.pt).map f).coord n : (X.x i).CompletedResidueField) :=
      congrArg (fun t ↦ t.coord n) (scalarAct_map M f a U.pt).symm
    _ = f.toRingHom ((a • U.pt).coord n) := PuncturedTowerPoint.map_coord f _ n
    _ = _ := RingHom.congr_fun ((X.x i).residueFieldTestHom_toRingHom X.pos X.lt) _

private theorem residue_base_norm (X : Approach U ρ) (v : ChartPlace H) (i : ℕ) :
    ∃ x : RankOneSpectrum (X.family.member i).test ((X.family.member i).pt.coord 1) ρ,
      ∀ b : (X.x i).CompletedResidueField, x.seminorm b = ‖b‖ := by
  let K := (X.x i).CompletedResidueField
  let q : K → ℝ := norm
  have he := congrArg q (residue_iterate_eq X v i 0 1)
  simp only [pow_zero, one_smul, q, (X.x i).norm_residueMap] at he
  have hn : q ((X.family.member i).pt.coord 1) = ρ := he.trans (X.x i).normalized
  have hc : Continuous q := continuous_norm
  exact ⟨⟨(NormedField.toMulRingNorm K).toMulRingSeminorm, hc, fun _ hb ↦ hb, hn⟩,
    fun _ ↦ rfl⟩

private theorem integral_test_at_centre {V : TestOverX M} {t : V.test.carrier}
    (x : RankOneSpectrum V.test t ρ) (hV : RankOneFieldTest V) (v : ChartPlace H)
    (hv : ∀ b : 𝓞 H, b ∈ v.w.asIdeal ↔ x.seminorm (V.test.algebraMapB b) < 1) :
    ∃ W : IntegralLocalTest M v.w, W.toTestOverX = V := by
  rcases hV.cases with ⟨⟨φ⟩⟩ | ⟨z, W, rfl⟩
  · let a := algebraMap (𝓞 H) H (v.p : 𝓞 H)
    have ha : a ≠ 0 := by
      dsimp only [a]
      rw [map_natCast]
      exact Nat.cast_ne_zero.mpr v.prime.ne_zero
    let k : H →+* (horizontalTestObj M).test.carrier := algebraMap H (HorizontalField H)
    have hm : k a⁻¹ ∈ (horizontalTestObj M).test.plus := ⟨PowerSeries.C a⁻¹, trivial, rfl⟩
    have h := mul_le_of_le_one_right (apply_nonneg x.seminorm (φ.hom.toRingHom (k a)))
      (x.le_one_on_plus _ (φ.hom.map_mem_plus _ hm))
    rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one, map_one] at h
    have he : φ.hom.toRingHom (k a) = V.test.algebraMapB (v.p : 𝓞 H) :=
      RingHom.congr_fun φ.hom.commutes _
    exact ((hv _).mp v.above).not_ge (he ▸ h) |>.elim
  · have hle : z.w.asIdeal ≤ v.w.asIdeal := by
      intro b hb
      have hb' : algebraMap (𝓞 H) (z.w.adicCompletionIntegers H) b ∈
          IsLocalRing.maximalIdeal (z.w.adicCompletionIntegers H) := by
        rwa [← z.w.under_maximalIdeal_adicCompletionIntegers (K := H)] at hb
      have ht : IsTopologicallyNilpotent (algebraMap (𝓞 H) (z.w.adicCompletionIntegers H) b) := by
        intro G hG
        obtain ⟨n, hn⟩ := z.w.exists_maximalIdeal_pow_subset_of_mem_nhds (K := H) hG
        exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop n).mono fun k hk ↦
          hn (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hb' k)))
      have hnil : IsTopologicallyNilpotent (W.test.algebraMapB b) :=
        (RingHom.congr_fun W.commutes b) ▸ ht.map W.continuous_toV
      have h : Tendsto (fun n : ℕ ↦ x.seminorm (W.test.algebraMapB b) ^ n) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero, map_pow] using
          (x.continuous_seminorm.tendsto 0).comp hnil
      apply (hv b).mpr
      simpa only [abs_of_nonneg (apply_nonneg x.seminorm _)] using tendsto_pow_atTop_nhds_zero_iff.mp h
    have hw : z.w = v.w := HeightOneSpectrum.ext (z.w.isMaximal.eq_of_le v.w.isPrime.ne_top hle)
    exact Eq.mp (congrArg (fun w ↦ ∃ W' : IntegralLocalTest M w, W'.toTestOverX = W.toTestOverX) hw)
      ⟨W, rfl⟩

private theorem invert_prime_at_centre (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    (hp : IsUnit (v.p : W.test.carrier)) :
    ∃ Z : LocalTestOverX M v.w, Z.toTestOverX = W.toTestOverX := by
  let V := (v.w.adicCompletionIntegers H).toSubring
  let K := v.w.adicCompletion H
  let : Algebra V K := Algebra.ofSubsemiring V
  let p : V := v.p
  have hV : IsOpen (V : Set K) := Valued.isOpen_valuationSubring _
  have hpK : (p : K) = (v.p : K) := V.coe_natCast v.p
  have hval : Valued.v (p : K) < 1 := by
    rw [hpK]
    simpa only [map_natCast] using
      (v.w.valuedAdicCompletion_eq_valuation (K := H) (v.p : 𝓞 H)).trans_lt
        ((v.w.valuation_lt_one_iff_mem (K := H) _).mpr v.above)
  have hp₀ : (p : K) ≠ 0 := by
    rw [hpK, ← map_natCast (algebraMap H K)]
    exact (algebraMap H K).injective.ne (Nat.cast_ne_zero.mpr v.prime.ne_zero)
  have : IsLocalization.Away p K :=
    V.isLocalizationAway_of_isOpen hV p (Valued.tendsto_zero_pow_of_v_lt_one hval) hp₀.isUnit
  have hp' : IsUnit (W.toV p) := by simpa only [p, map_natCast] using hp
  let f : K →+* W.test.carrier := IsLocalization.Away.lift (S := K) p hp'
  have hf (b : V) : f b = W.toV b := IsLocalization.Away.lift_eq p hp' b
  have hc : Continuous f := by
    apply continuous_of_continuousAt_zero f
    have hm : Filter.map (fun b : V ↦ (b : K)) (𝓝 0) = 𝓝 0 :=
      hV.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : V)
    rw [ContinuousAt, ← hm, Filter.tendsto_map'_iff]
    simpa only [Function.comp_def, hf, map_zero] using W.continuous_toV.tendsto 0
  refine ⟨⟨W.toTestOverX, f, hc, fun b hb ↦ ?_, RingHom.ext fun b ↦ ?_⟩, rfl⟩
  · exact (hf ⟨b, hb⟩).symm ▸ W.map_plus ⟨b, hb⟩
  · exact (hf (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).trans
      (RingHom.congr_fun W.commutes b)

end

include D in
/-- Paper: Complete IV.1.5.1, p. 388. No iterate is zero, so the
logarithm is invertible and IV.1.3.2 applies to the entire row. -/
theorem log_test (i : ℕ) :
    ∃ W : InvertibleLogTest M v.w, W.toTestOverX = X.family.member i := by
  let V := X.family.member i
  let K := (X.x i).CompletedResidueField
  let q : K → ℝ := norm
  have hV : RankOneFieldTest V := U.atRankOne_isFieldTest (X.x i) X.pos X.lt
  obtain ⟨x, hx⟩ := residue_base_norm X v i
  have hcentre (b : 𝓞 H) : b ∈ v.w.asIdeal ↔ x.seminorm (V.test.algebraMapB b) < 1 := by
    have hb : x.seminorm (V.test.algebraMapB b) = ‖(X.x i).residueMap (U.test.algebraMapB b)‖ := hx _
    rw [hb, (X.x i).norm_residueMap]
    exact D.centre i b
  obtain ⟨I, hI⟩ := integral_test_at_centre x hV v hcentre
  have hp : IsUnit (v.p : V.test.carrier) := by
    have he : ‖(v.p : K)‖ = ρ ^ D.ε i := by
      rw [← map_natCast (X.x i).residueMap, (X.x i).norm_residueMap, D.norm_p]
    exact (norm_pos_iff.mp (he.symm ▸ Real.rpow_pos_of_pos X.pos (D.ε i))).isUnit
  obtain ⟨Z, hZ⟩ := invert_prime_at_centre v I (hI.symm ▸ hp)
  have hZ' : Z.toTestOverX = V := hZ.trans hI
  have hf : IsField Z.test.carrier := hZ'.symm ▸ hV.1
  have hlog : IsUnit (evalIdealLog Z (Z.pt.coord 1)) := by
    let := hf.toField
    refine isUnit_iff_ne_zero.mpr fun hz ↦ ?_
    obtain ⟨j, hj⟩ := torsion_of_log_zero v Z hf hz
    have hj' : ((pUnit F v.p v.prime ^ j) • V.pt).coord 1 = 0 := by
      rw [← hZ']
      exact hj
    have hpos : 0 < q (((pUnit F v.p v.prime ^ j) • V.pt).coord 1) := calc
      0 < ‖(X.x i).residueMap (((pUnit F v.p v.prime ^ j) • U.pt).coord 1)‖ := by
        rw [(X.x i).norm_residueMap, D.first i j]
        exact Real.rpow_pos_of_pos X.pos _
      _ = _ := (congrArg q (residue_iterate_eq X v i j 1)).symm
    have hzq : q (0 : K) = 0 := norm_zero
    exact hpos.ne' ((congrArg q hj').trans hzq)
  exact ⟨⟨Z, hf.toField.toNontrivial, hlog⟩, hZ'⟩

section

private theorem seminorm_le_of_open_unit_ball {K : Type u} [Field K]
    (p q : MulRingSeminorm K) {a : K} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : p a = r) (hq : q a = r) (hball : ∀ b, p b < 1 → q b ≤ 1) (b : K) : q b ≤ p b := by
  by_contra! h
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [map_zero, lt_irrefl] at h
  have hb₀ : 0 < p b := lt_of_le_of_ne' (apply_nonneg p b)
    (isUnit_iff_ne_zero.mp (hb.isUnit.map p))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r⁻¹ ((one_lt_div₀ hb₀).mpr h)
  have hgap : p b ^ n < q b ^ n * r := by
    have hn' := (lt_div_iff₀ (pow_pos hb₀ n)).mp (by simpa only [div_pow] using hn)
    rw [← div_eq_inv_mul] at hn'
    exact (div_lt_iff₀ hr).mp hn'
  obtain ⟨m, hm, hm'⟩ := exists_zpow_btwn_of_lt_mul hgap (pow_pos (hb₀.trans h) n) hr hr'
  have h₁ : p (b ^ n / a ^ m) < 1 := by
    rw [map_div₀, map_pow, map_zpow₀, hp, div_lt_one₀ (zpow_pos hr _)]
    exact hm
  have h₂ := hball _ h₁
  rw [map_div₀, map_pow, map_zpow₀, hq, div_le_one₀ (zpow_pos hr _)] at h₂
  exact hm'.not_ge h₂

private theorem normalized_normedField {B : Type u} [CommRing B] {K : Type u} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {a u : K} (ha : ‖a‖ < 1) (ha₀ : a ≠ 0)
    (f : B →+* K) (hf : ∀ b, ‖f b‖ ≤ 1) {d : ℝ} (hd : 0 < d) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hu : ‖u‖ = ρ ^ d) (b : K) :
    normalizedSpectralNorm (normedFieldTest K a ha ha₀ f hf) u ρ b = ‖b‖ ^ d⁻¹ := by
  let S := normedFieldTest K a ha ha₀ f hf
  let p : MulRingSeminorm K :=
    { toFun := fun x ↦ ‖x‖ ^ d⁻¹
      map_zero' := by rw [norm_zero, Real.zero_rpow (inv_pos.mpr hd).ne']
      map_one' := by rw [norm_one, Real.one_rpow]
      map_mul' x y := by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      neg' x := by rw [norm_neg]
      add_le' x y := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max x y)
          (inv_nonneg.mpr hd.le)).trans ?_
        rcases le_total ‖x‖ ‖y‖ with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _) }
  have hp : p u = ρ := by
    show ‖u‖ ^ d⁻¹ = ρ
    rw [hu, Real.rpow_rpow_inv hρ₀.le hd.ne']
  have hp_apply (y : K) : p y = ‖y‖ ^ d⁻¹ := rfl
  have hplus (x : K) : x ∈ S.plus ↔ ‖x‖ ≤ 1 := Iff.rfl
  have hle (x : K) (hx : x ∈ S.plus) : p x ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) ((hplus x).mp hx) (inv_nonneg.mpr hd.le)
  have hc : Continuous (fun b : K ↦ ‖b‖ ^ d⁻¹) := continuous_norm.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hd.le)
  let z : RankOneSpectrum S u ρ := ⟨p, hc, hle, hp⟩
  have hval (x : RankOneSpectrum S u ρ) : x.seminorm b = p b := by
    apply le_antisymm
    · refine seminorm_le_of_open_unit_ball (K := K) p x.seminorm hρ₀ hρ₁ hp x.normalized (fun y hy ↦ ?_) b
      apply x.le_one_on_plus y
      apply (hplus y).mpr
      have hy' : ‖y‖ ^ d⁻¹ < (1 : ℝ) ^ d⁻¹ := by rwa [← hp_apply, Real.one_rpow]
      exact ((Real.rpow_lt_rpow_iff (norm_nonneg y) zero_le_one (inv_pos.mpr hd)).mp hy').le
    · refine seminorm_le_of_open_unit_ball (K := K) x.seminorm p hρ₀ hρ₁ x.normalized hp (fun y hy ↦ ?_) b
      apply hle y
      apply (hplus y).mpr
      by_contra! h
      have hi : y⁻¹ ∈ S.plus := (hplus _).mpr (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ h).le)
      let q : MulRingSeminorm K := x.seminorm
      have hn : q y⁻¹ ≤ 1 := x.le_one_on_plus _ hi
      rw [map_inv₀] at hn
      have hpos : 0 < q y := (apply_nonneg q y).lt_of_ne'
        (isUnit_iff_ne_zero.mp ((norm_pos_iff.mp (zero_lt_one.trans h)).isUnit.map q))
      exact ((one_lt_inv₀ hpos).mpr hy).not_ge hn
  have he : Set.range (fun x : RankOneSpectrum S u ρ ↦ x.seminorm b) = {p b} := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ Set.mem_singleton_iff.mpr (hx.symm.trans (hval x)),
      fun hy ↦ ⟨z, (Set.mem_singleton_iff.mp hy).symm⟩⟩
  show sSup (Set.range (fun x : RankOneSpectrum S u ρ ↦ x.seminorm b)) = ‖b‖ ^ d⁻¹
  rw [he, csSup_singleton]
  rfl

private theorem array_norm_formula (i j : ℕ) (b : (X.x i).CompletedResidueField) :
    normalizedSpectralNorm (X.family.member i).test
      (((pUnit F v.p v.prime ^ j) • (X.family.member i).pt).coord 1) ρ b =
      ‖b‖ ^ ((1 + (j : ℝ) * D.ε i)⁻¹ : ℝ) := by
  let q : (X.x i).CompletedResidueField → ℝ := norm
  have he := congrArg q (residue_iterate_eq X v i j 1)
  have hu : q (((pUnit F v.p v.prime ^ j) • (X.family.member i).pt).coord 1) =
      ρ ^ (1 + (j : ℝ) * D.ε i) := he.trans (((X.x i).norm_residueMap _).trans (D.first i j))
  have := (X.x i).isUltrametricDist_completedResidueField
  have ha : ‖(X.x i).residueMap (U.pt.coord 1)‖ = ρ :=
    ((X.x i).norm_residueMap _).trans (X.x i).normalized
  exact normalized_normedField (by rw [ha]; exact X.lt)
    (norm_pos_iff.mp (ha.symm ▸ X.pos)) _ _
    (zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (D.pos i).le)))
    X.pos X.lt hu b

include D in
private theorem constant_unit (b : 𝓞 H) (hb : b ≠ 0) (i : ℕ) :
    IsUnit ((X.family.member i).test.algebraMapB b) := by
  obtain ⟨W, hW⟩ := D.log_test i
  have hu := ((IsFractionRing.injective (𝓞 H) H).ne hb).isUnit.map W.toLocalTestOverX.toH
  have he := RingHom.congr_fun W.toLocalTestOverX.toH_comp_algebraMapB b
  have hu' : IsUnit (W.toTestOverX.test.algebraMapB b) := he ▸ hu
  exact hW ▸ hu'

private theorem rescaled_constant_limit (a ε : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (hε : ∀ i, 0 < ε i) (h : Tendsto a cofinite (𝓝 1)) :
    Tendsto (fun k : ℕ × ℕ ↦ a k.1 ^ ((1 + (k.2 : ℝ) * ε k.1)⁻¹ : ℝ)) cofinite (𝓝 1) := by
  let L (i : ℕ) := Real.log (a i)
  let f (k : ℕ × ℕ) := L k.1 * (1 + (k.2 : ℝ) * ε k.1)⁻¹
  have hL : Tendsto (fun i ↦ ‖L i‖) cofinite (𝓝 0) := by
    simpa only [Real.log_one, norm_zero] using (h.log one_ne_zero).norm
  have hden (k : ℕ × ℕ) : 1 ≤ 1 + (k.2 : ℝ) * ε k.1 :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hε _).le)
  have hrow (i : ℕ) : Tendsto (fun j : ℕ ↦ ‖f (i, j)‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hj := (tendsto_mul_add_inv_atTop_nhds_zero (ε i) 1 (hε i).ne').comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht := hj.norm.const_mul ‖L i‖
    simpa only [f, norm_mul, Function.comp_def, mul_comm (ε i), add_comm _ (1 : ℝ), norm_zero, mul_zero] using ht
  have hl : Tendsto f cofinite (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    refine tendsto_order.mpr ⟨fun c hc ↦ Eventually.of_forall fun k ↦ hc.trans_le (norm_nonneg _), ?_⟩
    intro c hc
    let s : Set (ℕ × ℕ) := {k | ¬ ‖f k‖ < c}
    have hbad : {i | ¬ ‖L i‖ < c}.Finite := (tendsto_order.mp hL).2 c hc
    apply Set.Finite.of_finite_fibers Prod.fst (s := s) ?_ (fun i _ ↦ ?_)
    · apply hbad.subset
      rintro _ ⟨k, hk, rfl⟩ hlt
      have hle : ‖f k‖ ≤ ‖L k.1‖ := by
        dsimp only [f]
        rw [norm_mul, Real.norm_eq_abs ((1 + (k.2 : ℝ) * ε k.1)⁻¹),
          abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hden k)))]
        exact mul_le_of_le_one_right (norm_nonneg _) ((inv_le_one₀ (zero_lt_one.trans_le (hden k))).mpr (hden k))
      exact hk (hle.trans_lt hlt)
    · have hf : {j | ¬ ‖f (i, j)‖ < c}.Finite := (tendsto_order.mp (hrow i)).2 c hc
      apply ((Set.finite_singleton i).prod hf).subset
      rintro ⟨j, k⟩ ⟨hk, hi⟩
      have he : j = i := hi
      subst j
      exact ⟨rfl, hk⟩
  have ht : Tendsto (fun k ↦ Real.exp (f k)) cofinite (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hl
  rw [Real.exp_zero] at ht
  exact ht.congr fun k ↦ (Real.rpow_def_of_pos (ha k.1) _).symm

end

include D in
/-- Paper: Complete IV.1.5.1, p. 388. Admissibility on the cofinite
filter of pairs transported along any enumeration. -/
theorem admissible (e : ℕ × ℕ ≃ ℕ) :
    ∃ A : AdmissibleFamily M ρ, A.member = fun r ↦
      (scalarEndo M (pUnit F v.p v.prime ^ (e.symm r).2)).obj
        (X.family.member (e.symm r).1) := by
  let A (r : ℕ) := (scalarEndo M (pUnit F v.p v.prime ^ (e.symm r).2)).obj
    (X.family.member (e.symm r).1)
  have hd (i j : ℕ) : 0 < 1 + (j : ℝ) * D.ε i :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (D.pos i).le))
  refine ⟨⟨X.pos, X.lt, A, ?_, ?_, ?_⟩, rfl⟩
  · have hunit (i j : ℕ) : IsUnit (((pUnit F v.p v.prime ^ j) • (X.family.member i).pt).coord 1) := by
      have h : ‖(X.x i).residueMap (((pUnit F v.p v.prime ^ j) • U.pt).coord 1)‖ =
          ρ ^ (1 + (j : ℝ) * D.ε i) := ((X.x i).norm_residueMap _).trans (D.first i j)
      have he := (norm_pos_iff.mp (h.symm ▸ Real.rpow_pos_of_pos X.pos _)).isUnit
      exact (residue_iterate_eq X v i j 1).symm ▸ he
    exact fun r ↦ hunit (e.symm r).1 (e.symm r).2
  · intro b hb
    let a (i : ℕ) := (X.x i).seminorm (U.test.algebraMapB b)
    have ha (i : ℕ) : 0 < a i := by
      have hu : IsUnit ((X.x i).residueMap (U.test.algebraMapB b)) := D.constant_unit b hb i
      exact (norm_pos_iff.mpr hu.ne_zero).trans_eq ((X.x i).norm_residueMap _)
    have ht := (rescaled_constant_limit a D.ε ha D.pos (X.constants b hb)).comp
      e.symm.injective.tendsto_cofinite
    have ht' := ht.inv₀ one_ne_zero
    rw [inv_one] at ht'
    refine ⟨Eventually.of_forall fun r ↦ D.constant_unit b hb (e.symm r).1, ?_, ?_⟩
    · refine ht.congr fun r ↦ ?_
      exact ((D.array_norm_formula (e.symm r).1 (e.symm r).2
        ((X.x (e.symm r).1).residueMap (U.test.algebraMapB b))).trans
          (congrArg (fun t : ℝ ↦ t ^ ((1 + ((e.symm r).2 : ℝ) * D.ε (e.symm r).1)⁻¹ : ℝ))
            ((X.x (e.symm r).1).norm_residueMap _))).symm
    · refine ht'.congr fun r ↦ ?_
      let i := (e.symm r).1
      let j := (e.symm r).2
      let y := (X.x i).residueMap (U.test.algebraMapB b)
      have he : Ring.inverse ((A r).test.algebraMapB b) = y⁻¹ := Ring.inverse_eq_inv y
      calc
        _ = ‖y⁻¹‖ ^ ((1 + (j : ℝ) * D.ε i)⁻¹ : ℝ) := by
          rw [norm_inv, Real.inv_rpow (norm_nonneg y)]
          exact congrArg (fun t : ℝ ↦ (t ^ ((1 + (j : ℝ) * D.ε i)⁻¹ : ℝ))⁻¹)
            ((X.x i).norm_residueMap _).symm
        _ = _ := (D.array_norm_formula i j y⁻¹).symm.trans
          (congrArg (normalizedSpectralNorm (A r).test ((A r).pt.coord 1) ρ) he.symm)
  · intro n
    obtain ⟨δ, hδ, hδ', hn⟩ := X.coord_bound n
    refine ⟨ρ ^ δ, Real.rpow_lt_one X.pos.le X.lt hδ, fun r ↦ ?_⟩
    let i := (e.symm r).1
    let j := (e.symm r).2
    let z : (X.x i).CompletedResidueField := (((pUnit F v.p v.prime ^ j) • (X.family.member i).pt).coord n)
    let d := 1 + (j : ℝ) * D.ε i
    have h : ‖z‖ ≤ ρ ^ (δ * d) := by
      have he := congrArg (fun a : (X.x i).CompletedResidueField ↦ ‖a‖) (residue_iterate_eq X v i j n)
      exact he.trans_le (((X.x i).norm_residueMap _).trans_le (D.coordinate n δ hδ hδ' hn i j))
    calc
      _ = ‖z‖ ^ d⁻¹ := D.array_norm_formula i j z
      _ ≤ (ρ ^ (δ * d)) ^ d⁻¹ := Real.rpow_le_rpow (norm_nonneg _) h (inv_pos.mpr (hd i j)).le
      _ = ρ ^ δ := by rw [← Real.rpow_mul X.pos.le, mul_inv_cancel_right₀ (hd i j).ne']

/-- Paper: Complete IV.1.5.1, p. 388. Copies of the completed fields
with translated tower points and individually normalized norms. -/
@[expose] def array (e : ℕ × ℕ ≃ ℕ) : AdmissibleFamily M ρ :=
  .realize _ (D.admissible e)

variable (e : ℕ × ℕ ≃ ℕ)

/-- Paper: Complete IV.1.5.1, p. 388. The field norm is raised to the reciprocal first-coordinate valuation. -/
theorem renormalized (r : ℕ) (b : ((D.array e).member r).test.carrier) :
    (D.array e).memberNorm r b =
      X.family.memberNorm (e.symm r).1 b ^
        ((1 + (e.symm r).2 * D.ε (e.symm r).1)⁻¹ : ℝ) := by
  let i := (e.symm r).1
  let j := (e.symm r).2
  have h₀ : X.family.memberNorm i b = (norm : (X.x i).CompletedResidueField → ℝ) b := by
    simpa only [AdmissibleFamily.memberNorm, pow_zero, one_smul, Nat.cast_zero, zero_mul,
      add_zero, inv_one, Real.rpow_one] using D.array_norm_formula i 0 b
  rw [h₀]
  exact D.array_norm_formula i j b

/-- Paper: Complete IV.1.5.1, p. 388. The translated fields still lie over the fixed place. -/
theorem fixed_place : IsFixedPlaceFamily (D.array e) v.w := by
  intro r x
  let i := (e.symm r).1
  let j := (e.symm r).2
  obtain ⟨W, hW⟩ := D.log_test i
  let R := pIterationFamily M v.w v.p v.prime v.above W ρ X.pos X.lt
  have hfix : IsFixedPlaceFamily R v.w :=
    pIterationFamily_isFixedPlace M v.w v.p v.prime v.above W ρ X.pos X.lt
  have hmember : R.member j = (D.array e).member r :=
    congrArg ((scalarEndo M (pUnit F v.p v.prime ^ j)).obj) hW
  have h := hfix j
  rw [hmember] at h
  exact h x

/-- Paper: Complete IV.1.5.1, p. 388. Reindex by (i,j) ↦ (i,j+1). -/
@[expose] def shift (e : ℕ × ℕ ≃ ℕ) (r : ℕ) : ℕ := e ((e.symm r).1, (e.symm r).2 + 1)

/-- Paper: Complete IV.1.5.1, p. 388. Shifting the column sends cofinite filters to cofinite filters. -/
theorem shift_cofinite : Tendsto (shift e) cofinite cofinite := by
  apply Function.Injective.tendsto_cofinite
  intro r s h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (e.injective h)
  exact e.symm.injective (Prod.ext h₁ (Nat.add_right_cancel h₂))

section

private theorem shifted_member (r : ℕ) :
    (D.array e).member (shift e r) = (scalarEndo M (pUnit F v.p v.prime)).obj ((D.array e).member r) := by
  let p := pUnit F v.p v.prime
  let m (k : ℕ × ℕ) := (scalarEndo M (p ^ k.2)).obj (X.family.member k.1)
  have h : (D.array e).member (shift e r) = m ((e.symm r).1, (e.symm r).2 + 1) :=
    congrArg m (e.symm_apply_apply _)
  let V := X.family.member (e.symm r).1
  have hp : p ^ ((e.symm r).2 + 1) • V.pt = p • (p ^ (e.symm r).2 • V.pt) := by
    rw [pow_succ', mul_smul]
  exact h.trans (congrArg (TestOverX.mk V.test) hp)

private theorem family_eq_of_members {A B : AdmissibleFamily M ρ} (h : A.member = B.member) : A = B := by
  cases A
  cases B
  cases h
  rfl

private def translatedArray : AdmissibleFamily M ρ :=
  .realize (fun r ↦ (scalarEndo M (pUnit F v.p v.prime)).obj ((D.array e).member r))
    ⟨(D.array e).subfamily (shift e) (shift_cofinite e), funext (D.shifted_member e)⟩

private def shiftRatio (r : ℕ) : ℝ :=
  (1 + ((e.symm r).2 + 1 : ℝ) * D.ε (e.symm r).1) / (1 + (e.symm r).2 * D.ε (e.symm r).1)

private theorem shiftRatio_bounds (r : ℕ) : 1 ≤ D.shiftRatio e r ∧ D.shiftRatio e r ≤ 2 :=
  array_shift_ratio _ (D.pos (e.symm r).1) (D.lt (e.symm r).1) (e.symm r).2

private theorem shiftRatio_tendsto : Tendsto (D.shiftRatio e) cofinite (𝓝 1) := by
  have h := ((array_rescaling_limit D.ε D.pos D.tends_zero).comp e.symm.injective.tendsto_cofinite).const_add 1
  rw [add_zero] at h
  refine h.congr fun r ↦ ?_
  have hd : 0 < 1 + ((e.symm r).2 : ℝ) * D.ε (e.symm r).1 :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (D.pos _).le))
  dsimp only [Function.comp_def, shiftRatio]
  apply (eq_div_iff hd.ne').mpr
  rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  ring

private theorem shifted_norm (r : ℕ) (b : ((D.array e).member r).test.carrier) :
    (D.array e).memberNorm r b = (D.translatedArray e).memberNorm r b ^ D.shiftRatio e r := by
  let i := (e.symm r).1
  let j := (e.symm r).2
  let p := pUnit F v.p v.prime
  let q : (X.x i).CompletedResidueField → ℝ := norm
  let V := X.family.member i
  have hp : p ^ (j + 1) • V.pt = p • (p ^ j • V.pt) := by rw [pow_succ', mul_smul]
  have htu : ((D.translatedArray e).member r).pt.coord 1 =
      ((p ^ (j + 1)) • V.pt).coord 1 := congrArg (fun y ↦ y.coord 1) hp.symm
  have hB : (D.translatedArray e).memberNorm r b = q b ^ (1 + ((j : ℝ) + 1) * D.ε i)⁻¹ := by
    calc
      _ = normalizedSpectralNorm (X.family.member i).test
        (((p ^ (j + 1)) • (X.family.member i).pt).coord 1) ρ b :=
          congrArg (fun u ↦ normalizedSpectralNorm (X.family.member i).test u ρ b) htu
      _ = _ := by simpa only [Nat.cast_succ] using D.array_norm_formula i (j + 1) b
  have hd' : 0 < 1 + ((j : ℝ) + 1) * D.ε i :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (by positivity) (D.pos _).le))
  have hq : 0 ≤ q b := norm_nonneg (show (X.x i).CompletedResidueField from b)
  calc
    _ = q b ^ (1 + (j : ℝ) * D.ε i)⁻¹ := D.array_norm_formula i j b
    _ = _ := by
      rw [hB, ← Real.rpow_mul hq]
      dsimp only [shiftRatio, i, j]
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hd'.ne', one_mul]

end

section

private def ShiftTransfersBounds (f g : ℕ → ℝ) : Prop :=
  ∀ C D : ℝ, 0 < C → C < D → ∀ᶠ j in atTop, f j ≤ C → g j ≤ D

private theorem ShiftTransfersBounds.bounded {f g : ℕ → ℝ} (h : ShiftTransfersBounds f g)
    (hf : ∃ C, ∀ j, f j ≤ C) : ∃ D, ∀ j, g j ≤ D := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := exists_gt (max C 1)
  have he : ∀ᶠ j in atTop, g j ≤ D :=
    (h _ _ (zero_lt_one.trans_le (le_max_right _ _)) hD).mono fun j hj ↦
      hj ((hC j).trans (le_max_left _ _))
  obtain ⟨E, hE⟩ := (isBoundedUnder_of_eventually_le he).bddAbove_range
  exact ⟨E, fun j ↦ hE ⟨j, rfl⟩⟩

private theorem ShiftTransfersBounds.vanishes {f g : ℕ → ℝ} (h : ShiftTransfersBounds f g)
    (hf : Tendsto f cofinite (nhds 0)) (hg : ∀ j, 0 ≤ g j) : Tendsto g cofinite (nhds 0) := by
  rw [Nat.cofinite_eq_atTop] at hf ⊢
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun j ↦ hb.trans_le (hg j), ?_⟩
  intro ε hε
  obtain ⟨D, hD, hDε⟩ := exists_between hε
  obtain ⟨C, hC, hCD⟩ := exists_between hD
  filter_upwards [hf.eventually_lt_const hC, h C D hC hCD] with j hj h'
  exact (h' hj.le).trans_lt hDε

private theorem shift_member_nonneg (A : AdmissibleFamily M ρ) (j : ℕ)
    (b : (A.member j).test.carrier) : 0 ≤ A.memberNorm j b :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact apply_nonneg x.seminorm _)

private theorem shift_member_zero (A : AdmissibleFamily M ρ) (j : ℕ) : A.memberNorm j 0 = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact (map_zero x.seminorm).le) le_rfl)
    (shift_member_nonneg A j 0)

private theorem shift_product_nonneg (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    0 ≤ BoundedProduct.norm A f :=
  Real.sSup_nonneg (by rintro _ ⟨j, rfl⟩; exact shift_member_nonneg A j _)

/-- Discarding a finite prefix does not affect the class of a bounded tuple. -/
private theorem shift_quotient_le (A : AdmissibleFamily M ρ) (f : BoundedProduct A)
    {D : ℝ} (hD : 0 ≤ D) (hf : ∀ᶠ j in atTop, A.memberNorm j (f.val j) ≤ D) :
    quotientNorm A (Ideal.Quotient.mk (vanishingIdeal A) f) ≤ D := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hf
  let v : ∀ j : ℕ, (A.member j).test.carrier := fun j ↦ if k ≤ j then f.val j else 0
  have hv (j : ℕ) : A.memberNorm j (v j) ≤ D := by
    dsimp only [v]
    split
    · exact hk j (by assumption)
    · rwa [shift_member_zero]
  let g : BoundedProduct A := ⟨v, ⟨D, hv⟩⟩
  have hg : Ideal.Quotient.mk (vanishingIdeal A) g = Ideal.Quotient.mk (vanishingIdeal A) f := by
    apply Ideal.Quotient.eq.mpr
    have he : ∀ᶠ j in cofinite, A.memberNorm j ((g - f).val j) = 0 := by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop k] with j hj
      change A.memberNorm j ((if k ≤ j then f.val j else 0) - f.val j) = 0
      rw [ite_eq_left hj, sub_self, shift_member_zero]
    exact tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm)
  rw [quotientNorm]
  refine le_trans (b := BoundedProduct.norm A g) (csInf_le ?_ ⟨g, hg, rfl⟩) ?_
  · exact ⟨0, by rintro _ ⟨x, _, rfl⟩; exact shift_product_nonneg A x⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hv j)

/-- Apply the bound transfer to each representative, then take the infimum. -/
private theorem shift_quotient_contracts {A B : AdmissibleFamily M ρ}
    (e : BoundedProduct A ≃+* BoundedProduct B)
    (E : (BoundedProduct A ⧸ vanishingIdeal A) ≃+* (BoundedProduct B ⧸ vanishingIdeal B))
    (hE : ∀ v, E (Ideal.Quotient.mk (vanishingIdeal A) v) = Ideal.Quotient.mk (vanishingIdeal B) (e v))
    (he : ∀ v : BoundedProduct A, ShiftTransfersBounds (fun j ↦ A.memberNorm j (v.val j))
      (fun j ↦ B.memberNorm j ((e v).val j))) (x : BoundedProduct A ⧸ vanishingIdeal A) :
    quotientNorm B (E x) ≤ quotientNorm A x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x
  conv_rhs => rw [quotientNorm]
  refine le_csInf ⟨_, f, hf, rfl⟩ ?_
  rintro _ ⟨v, rfl, rfl⟩
  rw [hE]
  apply le_of_forall_gt_imp_ge_of_dense
  intro D hD
  obtain ⟨C, hC, hCD⟩ := exists_between hD
  have hc := (shift_product_nonneg A v).trans_lt hC
  apply shift_quotient_le B (e v) (hc.trans hCD).le
  obtain ⟨r, hr⟩ := v.property
  filter_upwards [he v C D hc hCD] with j hj
  apply hj
  refine le_trans ?_ hC.le
  exact le_csSup ⟨r, by rintro _ ⟨i, rfl⟩; exact hr i⟩ ⟨j, rfl⟩

private theorem shift_quotient_equiv {A B : AdmissibleFamily M ρ}
    (e : BoundedProduct A ≃+* BoundedProduct B)
    (he : ∀ v : BoundedProduct A, ShiftTransfersBounds (fun j ↦ A.memberNorm j (v.val j))
      (fun j ↦ B.memberNorm j ((e v).val j)))
    (hi : ∀ v : BoundedProduct B, ShiftTransfersBounds (fun j ↦ B.memberNorm j (v.val j))
      (fun j ↦ A.memberNorm j ((e.symm v).val j))) :
    ∃ E : (BoundedProduct A ⧸ vanishingIdeal A) ≃+* (BoundedProduct B ⧸ vanishingIdeal B),
      (∀ v, E (Ideal.Quotient.mk (vanishingIdeal A) v) = Ideal.Quotient.mk (vanishingIdeal B) (e v)) ∧
      ∀ x, quotientNorm B (E x) = quotientNorm A x := by
  have hI : vanishingIdeal B = (vanishingIdeal A).map (e : BoundedProduct A →+* BoundedProduct B) := by
    rw [Ideal.map_comap_of_equiv]
    ext v
    change v ∈ vanishingIdeal B ↔ e.symm v ∈ vanishingIdeal A
    refine ⟨fun h ↦ (hi v).vanishes h (fun j ↦ shift_member_nonneg A j _), fun h ↦ ?_⟩
    have h' := he (e.symm v)
    rw [RingEquiv.apply_symm_apply] at h'
    exact h'.vanishes h (fun j ↦ shift_member_nonneg B j _)
  let E := Ideal.quotientEquiv _ _ e hI
  refine ⟨E, Ideal.quotientEquiv_mk _ _ e hI, fun x ↦ le_antisymm
    (shift_quotient_contracts e E (Ideal.quotientEquiv_mk _ _ e hI) he x) ?_⟩
  have h := shift_quotient_contracts e.symm E.symm (Ideal.quotientEquiv_symm_mk _ _ e hI) hi (E x)
  rwa [RingEquiv.symm_apply_apply] at h

/-- The logarithm has order one and the scalar action multiplies it by a nonzero
constant. Comparing with its integer powers reduces order preservation to preservation
of the power series subring. -/
private theorem shift_horizontal_valuation_le (c : CoherentGenerators g) (a : Fˣ)
    (f : HorizontalField H) :
    Valued.v (HorizontalField.toLaurentSeries H (horizontalActionEquiv c a f)) ≤
      Valued.v (HorizontalField.toLaurentSeries H f) := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  let v := (Valued.v (R := LaurentSeries H)).comap (HorizontalField.toLaurentSeries H).toRingHom
  let t := HorizontalField.ofPowerSeries H (idealLog c)
  let k := (HorizontalField.toLaurentSeries H f).order
  have ht : v t = WithZero.exp (-1) := by
    have hlin : PowerSeries.coeff 1 (idealLog c) ≠ 0 := by rw [idealLog_linear]; exact one_ne_zero
    have hn : idealLog c ≠ 0 := fun h ↦ hlin (by rw [h, map_zero])
    change Valued.v (HorizontalField.toLaurentSeries H (HorizontalField.ofPowerSeries H _)) = _
    rw [HorizontalField.toLaurentSeries_ofPowerSeries, TauCeti.LaurentSeries.valuation_coe hn,
      PowerSeries.order_eq_one_iff.mpr ⟨hlin, idealLog_constantCoeff c⟩, ENat.toNat_one, Nat.cast_one]
  have ha : v (horizontalActionEquiv c a t) = v t := by
    have hu : IsUnit (PowerSeries.C (algebraMap F H (a : F))) :=
      (a.isUnit.map (algebraMap F H)).map PowerSeries.C
    have hc : v (algebraMap H (HorizontalField H) (algebraMap F H (a : F))) = 1 := by
      rw [HorizontalField.algebraMap_eq]
      exact TauCeti.LaurentSeries.valuation_coe_of_isUnit hu
    dsimp only [t]
    rw [horizontalActionEquiv_log, Algebra.smul_def, map_mul, hc, one_mul]
  have hv : v (t ^ k) = v f := by
    have h := TauCeti.LaurentSeries.valuation_eq_exp_neg_order
      ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr hf)
    rw [map_zpow₀, ht, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one]
    exact h.symm
  have hmem (y : HorizontalField H) : y ∈ (horizontalTest H).plus ↔ v y ≤ 1 :=
    (HorizontalField.mem_powerSeriesSubring_iff H y).trans
      (LaurentSeries.val_le_one_iff_eq_coe H _).symm
  have hpos := v.pos_iff.mpr hf
  have h : v (horizontalActionEquiv c a (f / t ^ k)) ≤ 1 := by
    apply (hmem _).mp
    apply horizontalActionEquiv_mem_plus c a
    rw [hmem, Valuation.map_div, hv, div_le_one₀ hpos]
  rw [map_div₀, map_zpow₀, Valuation.map_div, map_zpow₀, ha, ← map_zpow₀, hv, div_le_one₀ hpos] at h
  exact h

private theorem shift_horizontal_norm (c : CoherentGenerators g) (a : Fˣ) (f : HorizontalField H) :
    horizontalNorm H ρ (horizontalActionEquiv c a f) = horizontalNorm H ρ f := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  have ha := (map_ne_zero_iff _ (horizontalActionEquiv c a).injective).mpr hf
  have hi := shift_horizontal_valuation_le c a⁻¹ (horizontalActionEquiv c a f)
  rw [← AlgEquiv.trans_apply, ← horizontalActionEquiv_mul, mul_inv_cancel, horizontalActionEquiv_one] at hi
  have h := le_antisymm (shift_horizontal_valuation_le c a f) hi
  rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order
        ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr ha),
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order
        ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr hf),
      WithZero.exp_inj, neg_inj] at h
  rw [horizontalNorm, horizontalNorm, ite_eq_right ha, ite_eq_right hf, h]

/-- Act on the family point before projecting, so the translated coordinates
and their horizontal boundary come from the same element of the family ring. -/
private theorem shift_boundary_generator (Fam : AdmissibleFamily M ρ) (a : Fˣ) :
    ∃ f : BoundedProduct Fam,
      (∀ j, f.val j = (a • (Fam.member j).pt).coord 1) ∧
      familyBoundaryMap Fam (horizontalActionEquiv c a (HorizontalField.ofPowerSeries H PowerSeries.X)) =
        Ideal.Quotient.mk (vanishingIdeal Fam) f := by
  let x : PuncturedTowerPoint M.action (familyTest Fam) := (familyTestObj Fam).pt
  let y : PuncturedTowerPoint M.action (familyTest Fam) := a • x
  let z : FamilyTestRing Fam := y.coord 1
  have hp (j : ℕ) : y.map (familyTestProj Fam j) = a • (Fam.member j).pt := by
    exact (scalarAct_map M (familyTestProj Fam j) a x).trans
      (congrArg (a • ·) ((familyTestObj_spec Fam).1 j))
  have hb : y.map (familyTestToHorizontal Fam) = (horizontalPoint M).map (horizontalActionHom c a) := by
    exact (scalarAct_map M (familyTestToHorizontal Fam) a x).trans
      ((congrArg (a • ·) (familyTestObj_spec Fam).2).trans (horizontalPoint_equivariant M a).symm)
  refine ⟨z.val, fun j ↦ ?_, ?_⟩
  · exact congrArg (fun t ↦ t.coord 1) (hp j)
  · have he := congrArg (fun t ↦ t.coord 1) hb
    rw [PuncturedTowerPoint.map_coord, PuncturedTowerPoint.map_coord, horizontalPoint_coord,
      horizontalCoordSeries_one, horizontalActionHom_toRingHom] at he
    exact (congrArg (familyBoundaryMap Fam) he.symm).trans ((familyTestToHorizontal_spec Fam).1 z)

/-- Transport the boundary embedding across the quotient isometry and invoke its
uniqueness on the parameter and integral constants. -/
private theorem shift_boundary_compat {A B : AdmissibleFamily M ρ} (a : Fˣ)
    (E : (BoundedProduct A ⧸ vanishingIdeal A) ≃+* (BoundedProduct B ⧸ vanishingIdeal B))
    (hn : ∀ x, quotientNorm B (E x) = quotientNorm A x)
    (hu : E (Ideal.Quotient.mk (vanishingIdeal A) (BoundedProduct.u A)) =
      familyBoundaryMap B (horizontalActionEquiv c a (HorizontalField.ofPowerSeries H PowerSeries.X)))
    (hb : ∀ b : 𝓞 H, E (Ideal.Quotient.mk (vanishingIdeal A) (BoundedProduct.algebraMapB A b)) =
      Ideal.Quotient.mk (vanishingIdeal B) (BoundedProduct.algebraMapB B b)) (f : HorizontalField H) :
    E (familyBoundaryMap A f) = familyBoundaryMap B (horizontalActionEquiv c a f) := by
  let α := horizontalActionEquiv c a
  let φ := E.symm.toRingHom.comp ((familyBoundaryMap B).comp α.toRingHom)
  have hφ (z : HorizontalField H) : E (φ z) = familyBoundaryMap B (α z) :=
    E.apply_symm_apply _
  have he : familyBoundaryMap A = φ := by
    obtain ⟨huA, hbA, hnA, _⟩ := familyBoundaryMap_spec A
    refine (existsUnique_familyBoundaryMap A).unique ⟨huA, hbA, hnA⟩ ?_
    refine ⟨E.injective ((hφ _).trans hu.symm), fun b ↦ E.injective ?_, fun z ↦ ?_⟩
    · rw [hφ, α.commutes, (familyBoundaryMap_spec B).2.1, hb]
    · rw [← hn, hφ, (familyBoundaryMap_spec B).2.2.1, shift_horizontal_norm]
  rw [he]
  exact hφ f

private theorem transfers_power_bounds {f g τ : ℕ → ℝ} (hn : ∀ r, 0 ≤ f r)
    (hp : ∀ r, 0 < τ r) (he : ∀ r, g r = f r ^ τ r) (ht : Tendsto τ cofinite (𝓝 1)) :
    ShiftTransfersBounds f g := by
  intro C L hC hCL
  have hx : Tendsto (fun r ↦ C ^ τ r) cofinite (𝓝 C) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      ((Real.continuous_const_rpow hC.ne').tendsto 1).comp ht
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [hx.eventually_lt_const hCL] with r hr hfr
  exact (he r).trans_le ((Real.rpow_le_rpow (hn r) hfr (hp r).le).trans hr.le)

end

/-- Paper: Complete IV.1.5.1, p. 388. After reindexing, the identity
on each field induces [p] on H((h)). Continuity uses the ratio bound. -/
theorem shift_map :
    let A := D.array e
    let B := A.subfamily (shift e) (shift_cofinite e)
    ∃ Φ : FamilyHom B A, Continuous Φ.toRingHom ∧ Function.Bijective Φ.toRingHom ∧
      Φ.boundaryMap = (horizontalActionEquiv c (pUnit F v.p v.prime)).toRingHom ∧
      ∀ r, ∃ f : B.member r ⟶ (scalarEndo M (pUnit F v.p v.prime)).obj (A.member r),
        f.hom = Φ.memberHom r ∧ HEq f.hom (𝟙 (A.member r).test) ∧
          Function.Bijective f.hom.toRingHom := by
  intro A B
  let p := pUnit F v.p v.prime
  let B' := D.translatedArray e
  have hB : B = B' := family_eq_of_members (funext (D.shifted_member e))
  rw [hB]
  let α := horizontalActionEquiv c p
  have hpos (r : ℕ) : 0 < D.shiftRatio e r := zero_lt_one.trans_le (D.shiftRatio_bounds e r).1
  have hBA (f : ∀ r : ℕ, (A.member r).test.carrier) :
      ShiftTransfersBounds (fun r ↦ B'.memberNorm r (f r)) (fun r ↦ A.memberNorm r (f r)) :=
    transfers_power_bounds (fun r ↦ shift_member_nonneg B' r _) hpos
      (fun r ↦ D.shifted_norm e r (f r)) (D.shiftRatio_tendsto e)
  have hAB (f : ∀ r : ℕ, (A.member r).test.carrier) :
      ShiftTransfersBounds (fun r ↦ A.memberNorm r (f r)) (fun r ↦ B'.memberNorm r (f r)) := by
    have ht := (D.shiftRatio_tendsto e).inv₀ one_ne_zero
    rw [inv_one] at ht
    refine transfers_power_bounds (fun r ↦ shift_member_nonneg A r _) (fun r ↦ inv_pos.mpr (hpos r))
      (fun r ↦ ?_) ht
    calc
      _ = ((D.translatedArray e).memberNorm r (f r) ^ D.shiftRatio e r) ^ (D.shiftRatio e r)⁻¹ :=
        (Real.rpow_rpow_inv (shift_member_nonneg (D.translatedArray e) r _) (hpos r).ne').symm
      _ = _ := congrArg (fun q : ℝ ↦ q ^ (D.shiftRatio e r)⁻¹) (D.shifted_norm e r (f r)).symm
  let ψ : BoundedProduct B' ≃+* BoundedProduct A :=
    { toFun z := ⟨z.val, (hBA z.val).bounded z.property⟩
      invFun z := ⟨z.val, (hAB z.val).bounded z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  obtain ⟨E, hE, hn⟩ := shift_quotient_equiv ψ (fun z ↦ hBA z.val) (fun z ↦ hAB z.val)
  have hu : E (Ideal.Quotient.mk (vanishingIdeal B') (BoundedProduct.u B')) =
      familyBoundaryMap A (α (HorizontalField.ofPowerSeries H PowerSeries.X)) := by
    obtain ⟨z, hz, he⟩ := shift_boundary_generator A p
    rw [he, hE]
    apply congrArg (Ideal.Quotient.mk (vanishingIdeal A))
    apply Subtype.ext
    exact funext fun r ↦ (hz r).symm
  have hc (b : 𝓞 H) : E (Ideal.Quotient.mk (vanishingIdeal B') (BoundedProduct.algebraMapB B' b)) =
      Ideal.Quotient.mk (vanishingIdeal A) (BoundedProduct.algebraMapB A b) := by
    rw [hE]
    rfl
  have hbd := shift_boundary_compat p E hn hu hc
  have hmem (z : BoundedProduct B') : ψ z ∈ familyTestSubring A ↔ z ∈ familyTestSubring B' := by
    change Ideal.Quotient.mk (vanishingIdeal A) (ψ z) ∈ (familyBoundaryMap A).range ↔
      Ideal.Quotient.mk (vanishingIdeal B') z ∈ (familyBoundaryMap B').range
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨α.symm y, E.injective ?_⟩
      rw [hbd, AlgEquiv.apply_symm_apply, hy, hE]
    · rintro ⟨y, hy⟩
      exact ⟨α y, (hbd y).symm.trans ((congrArg E hy).trans (hE z))⟩
  let φ : FamilyTestRing B' ≃+* FamilyTestRing A :=
    { toFun z := ⟨ψ z.val, (hmem z.val).mpr z.property⟩
      invFun z := ⟨ψ.symm z.val, (hmem _).mp (by rw [RingEquiv.apply_symm_apply]; exact z.property)⟩
      left_inv z := Subtype.ext (ψ.symm_apply_apply z.val)
      right_inv z := Subtype.ext (ψ.apply_symm_apply z.val)
      map_mul' u v := Subtype.ext (map_mul ψ u.val v.val)
      map_add' u v := Subtype.ext (map_add ψ u.val v.val) }
  let Φ : FamilyHom B' A :=
    { toRingHom := φ.toRingHom
      memberHom := fun r ↦ 𝟙 (A.member r).test
      boundaryMap := α.toRingHom
      continuous_boundaryMap := horizontalActionEquiv_continuous c p
      proj_comm := fun _ _ ↦ rfl
      boundary_comm := RingHom.ext fun z ↦ (familyBoundaryMap_spec A).2.2.2 (by
        calc
          _ = Ideal.Quotient.mk (vanishingIdeal A) (ψ z.val) := (familyTestToHorizontal_spec A).1 _
          _ = E (Ideal.Quotient.mk (vanishingIdeal B') z.val) := (hE _).symm
          _ = E (familyBoundaryMap B' ((familyTestToHorizontal B').toRingHom z)) :=
            congrArg E ((familyTestToHorizontal_spec B').1 _).symm
          _ = _ := hbd _) }
  have hsmall (z : BoundedProduct B') (hz : BoundedProduct.norm B' z ≤ 1) :
      BoundedProduct.norm A (ψ z) ≤ BoundedProduct.norm B' z := by
    rcases z.property with ⟨L, hL⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r, rfl⟩
    have hle : B'.memberNorm r (z.val r) ≤ BoundedProduct.norm B' z :=
      le_csSup ⟨L, Set.forall_mem_range.mpr hL⟩ ⟨r, rfl⟩
    exact (D.shifted_norm e r (z.val r)).trans_le ((Real.rpow_le_self_of_le_one
      (shift_member_nonneg B' r _) (hle.trans hz) (D.shiftRatio_bounds e r).1).trans hle)
  have hψ : Continuous ψ := Metric.continuous_iff.mpr fun z η hη ↦ by
    refine ⟨min 1 η, lt_min zero_lt_one hη, fun y hy ↦ ?_⟩
    have hy' : BoundedProduct.norm B' (y - z) < min 1 η := hy
    have hm := hsmall (y - z) (hy'.le.trans (min_le_left _ _))
    rw [map_sub] at hm
    exact hm.trans_lt (hy'.trans_le (min_le_right _ _))
  have hφ : Continuous Φ.toRingHom := (hψ.comp continuous_subtypeVal).subtype_mk _
  exact ⟨Φ, hφ, φ.bijective, rfl, fun r ↦ ⟨𝟙 ((scalarEndo M p).obj (A.member r)), rfl, HEq.rfl,
    Function.bijective_id⟩⟩

variable {P : C.Normalization}

section

private def coverBaseChangeIso (Y : FiniteEtaleCover M) {U V : TestOverX M} (φ : U ⟶ V) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    (V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) ≃ₐ[V.test.carrier] (Y.alg V).obj :=
  AlgEquiv.ofBijective (baseChangeHom M φ (Y.pullbackMap φ) (Y.pullbackMap_algebraMap φ))
    (Y.isBaseChange φ)

private theorem coverBaseChangeIso_tmul (Y : FiniteEtaleCover M)
    {U V : TestOverX M} (φ : U ⟶ V) (a : V.test.carrier) (r : (Y.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    coverBaseChangeIso Y φ (a ⊗ₜ[U.test.carrier] r) =
      algebraMap V.test.carrier (Y.alg V).obj a * Y.pullbackMap φ r := by
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

-- Compose before extending scalars, so only the original test carrier occurs in the result.
private def shiftCover (Y : EquivariantFiniteEtaleCover M) (a : Fˣ) {U V : TestOverX M}
    (φ : U ⟶ (⟨V.test, a • V.pt⟩ : TestOverX M)) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    (V.test.carrier ⊗[U.test.carrier] (Y.cover.alg U).obj) ≃ₐ[V.test.carrier] (Y.cover.alg V).obj :=
  letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  AlgEquiv.trans (R := V.test.carrier) (coverBaseChangeIso Y.cover φ) (Y.act a V)

private theorem shiftCover_tmul (Y : EquivariantFiniteEtaleCover M) (a : Fˣ) {U V : TestOverX M}
    (φ : U ⟶ (⟨V.test, a • V.pt⟩ : TestOverX M)) (x : V.test.carrier) (r : (Y.cover.alg U).obj) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    shiftCover Y a φ (x ⊗ₜ[U.test.carrier] r) =
      algebraMap V.test.carrier (Y.cover.alg V).obj x * Y.act a V (Y.cover.pullbackMap φ r) :=
  (congrArg (Y.act a V) (coverBaseChangeIso_tmul Y.cover φ x r)).trans
    ((map_mul (Y.act a V) _ _).trans (congrArg (· * _) ((Y.act a V).commutes x)))

private def extendRight {R S E D T : Type u} [CommRing R] [CommRing S] [CommRing E]
    [CommRing D] [CommRing T] [Algebra R S] [Algebra R E] [Algebra R T]
    [Algebra S T] [Algebra S D] [IsScalarTower R S T] (b : S ⊗[R] E ≃ₐ[S] D) :
    T ⊗[R] E ≃ₐ[T] T ⊗[S] D :=
  (Algebra.TensorProduct.cancelBaseChange R S T T E).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl b)

private theorem extendRight_tmul {R S E D T : Type u} [CommRing R] [CommRing S] [CommRing E]
    [CommRing D] [CommRing T] [Algebra R S] [Algebra R E] [Algebra R T]
    [Algebra S T] [Algebra S D] [IsScalarTower R S T] (b : S ⊗[R] E ≃ₐ[S] D)
    (a : T) (r : E) : extendRight b (a ⊗ₜ[R] r) = a ⊗ₜ[S] b (1 ⊗ₜ[R] r) := by
  rw [extendRight, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

private theorem shiftCover_map (Y : EquivariantFiniteEtaleCover M) (a : Fˣ)
    {U V W : TestOverX M} (φ : U ⟶ (⟨V.test, a • V.pt⟩ : TestOverX M)) (ψ : V ⟶ W)
    (T : Type u) [CommRing T] [Algebra V.test.carrier T] :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    letI := ψ.hom.toRingHom.toAlgebra
    letI : Algebra U.test.carrier W.test.carrier :=
      (φ ≫ scalarEndoMap M a ψ).hom.toRingHom.toAlgebra
    letI := ((algebraMap V.test.carrier T).comp φ.hom.toRingHom).toAlgebra
    ∀ (x : T →ₐ[V.test.carrier] W.test.carrier),
      let xU : T →ₐ[U.test.carrier] W.test.carrier :=
        { x.toRingHom with commutes' := fun b ↦ x.commutes (φ.hom.toRingHom b) }
      haveI : IsScalarTower U.test.carrier V.test.carrier T :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      ∀ z,
        let w := Algebra.TensorProduct.map xU (AlgHom.id U.test.carrier (Y.cover.alg U).obj) z
        shiftCover Y a (V := W) (φ ≫ scalarEndoMap M a ψ) w =
          coverBaseChangeIso Y.cover ψ (Algebra.TensorProduct.map x (AlgHom.id _ _)
            (extendRight (shiftCover Y a φ) z)) := by
  let : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra V.test.carrier W.test.carrier := ψ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier W.test.carrier := (φ ≫ scalarEndoMap M a ψ).hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier T := ((algebraMap V.test.carrier T).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier T :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro x xU z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul t r =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, extendRight_tmul, shiftCover_tmul,
      coverBaseChangeIso_tmul, map_one, one_mul]
    exact congrArg (algebraMap W.test.carrier (Y.cover.alg W).obj (x t) * ·)
      ((congrArg (Y.act a W) (RingHom.congr_fun (Y.cover.pullbackMap_comp φ (scalarEndoMap M a ψ)) r)).trans
        (Y.act_natural a ψ _))

private def shiftCoeff (P : C.Normalization) (a : Fˣ) :
    P.P.V.unop.obj ≃ₐ[𝓞 H] P.P.V.unop.obj :=
  let i := (P.P.ρAut a).asIso.unop
  { i.hom.hom.hom with
    invFun := i.inv.hom.hom
    left_inv := fun s ↦ congrArg (fun f : P.P.V.unop ⟶ P.P.V.unop ↦ f.hom s) i.hom_inv_id
    right_inv := fun s ↦ congrArg (fun f : P.P.V.unop ⟶ P.P.V.unop ↦ f.hom s) i.inv_hom_id }

-- Transport the universal isomorphism at V to a point of J(U) over the same algebra.
private theorem shift_universal (P : C.Normalization) {U V : TestOverX M} (a : Fˣ)
    (φ : U ⟶ (⟨V.test, a • V.pt⟩ : TestOverX M)) :
    let R := U.test.carrier
    let S := V.test.carrier
    let T := (P.J V).alg.obj
    letI := U.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    letI : Algebra R S := φ.hom.toRingHom.toAlgebra
    letI : Algebra R T := ((algebraMap S T).comp φ.hom.toRingHom).toAlgebra
    haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    ∃ α : (P.J U).alg.obj →ₐ[R] T, ∀ s : P.P.V.unop.obj,
      extendRight (T := T) (shiftCover C.Y a φ)
        ((P.J U).classify T α (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))) =
        (P.J V).classify T (AlgHom.id S T) (1 ⊗ₜ[S] (1 ⊗ₜ[𝓞 H] shiftCoeff P a s)) := by
  intro R S T
  let B := P.P.V.unop.obj
  let : Algebra (𝓞 H) R := U.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) S := V.test.algebraMapB.toAlgebra
  let : Algebra R S := φ.hom.toRingHom.toAlgebra
  let : Algebra R T := ((algebraMap S T).comp φ.hom.toRingHom).toAlgebra
  let : Algebra (𝓞 H) T := ((algebraMap S T).comp V.test.algebraMapB).toAlgebra
  have : IsScalarTower (𝓞 H) R S :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (RingHom.congr_fun φ.hom.commutes b).symm
  have : IsScalarTower (𝓞 H) S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let b := (Algebra.TensorProduct.cancelBaseChange (𝓞 H) R S S B).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) (shiftCoeff P a))
  let l := extendRight (T := T) b
  let r := extendRight (T := T) (shiftCover C.Y a φ)
  let v := (P.J V).classify T (AlgHom.id S T)
  let η := (l.trans v).trans r.symm
  refine ⟨((P.J U).classify T).symm η, fun s ↦ ?_⟩
  have hl : l (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s)) = 1 ⊗ₜ[S] (1 ⊗ₜ[𝓞 H] shiftCoeff P a s) := by
    simp only [l, extendRight_tmul, b, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
      one_smul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_one]
  exact (congrArg (fun θ ↦ r (θ (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))))
    (((P.J U).classify T).apply_symm_apply η)).trans
    ((r.apply_symm_apply (v (l (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))))).trans (congrArg v hl))

private theorem shift_pullback (P : C.Normalization) {U V W : TestOverX M} (φ : U ⟶ V) (ψ : V ⟶ W) :
    letI := φ.hom.toRingHom.toAlgebra
    letI := (φ ≫ ψ).hom.toRingHom.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    ∀ (x : (P.J U).alg.obj →ₐ[U.test.carrier] V.test.carrier)
      (y : (P.J U).alg.obj →ₐ[U.test.carrier] W.test.carrier),
    (∀ e, y e = ψ.hom.toRingHom (x e)) →
    ∀ s : P.P.V.unop.obj, C.Y.cover.pullbackMap ψ ((P.J U).points φ x (1 ⊗ₜ[𝓞 H] s)) =
      (P.J U).points (φ ≫ ψ) y (1 ⊗ₜ[𝓞 H] s) := by
  let R := U.test.carrier
  let Y := C.Y.cover
  let : Algebra (𝓞 H) R := U.test.algebraMapB.toAlgebra
  let : Algebra R V.test.carrier := φ.hom.toRingHom.toAlgebra
  let : Algebra R W.test.carrier := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let χ : V.test.carrier →ₐ[R] W.test.carrier :=
    { ψ.hom.toRingHom with commutes' := fun _ ↦ rfl }
  intro x y hy s
  have hχ : y = χ.comp x := AlgHom.ext hy
  have hm (z : V.test.carrier ⊗[R] (Y.alg U).obj) :
      Y.pullbackMap ψ (coverBaseChangeIso Y φ z) =
        coverBaseChangeIso Y (φ ≫ ψ) (Algebra.TensorProduct.map χ (AlgHom.id R _) z) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a r =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact (congrArg (Y.pullbackMap ψ) (coverBaseChangeIso_tmul Y φ a r)).trans
        ((map_mul (Y.pullbackMap ψ) _ _).trans
          ((congrArg₂ (· * ·) (RingHom.congr_fun (Y.pullbackMap_algebraMap ψ) a)
            (RingHom.congr_fun (Y.pullbackMap_comp φ ψ) r).symm).trans
              (coverBaseChangeIso_tmul Y (φ ≫ ψ) (χ a) r).symm))
  let z := (P.J U).classify V.test.carrier x (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))
  exact (congrArg (Y.pullbackMap ψ) ((P.J U).points_spec φ x s)).trans
    ((hm z).trans ((congrArg (coverBaseChangeIso Y (φ ≫ ψ)) ((P.J U).natural χ x s)).trans
      ((congrArg (fun q ↦ coverBaseChangeIso Y (φ ≫ ψ)
        ((P.J U).classify W.test.carrier q (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s)))) hχ.symm).trans
          ((P.J U).points_spec (φ ≫ ψ) y s).symm)))

private theorem coeffIso_ext {R S B E : Type*} [CommRing R] [CommRing S] [CommRing B]
    [CommRing E] [Algebra R S] [Algebra R B] [Algebra S E]
    {f g : S ⊗[R] B ≃ₐ[S] E} (h : ∀ b, f (1 ⊗ₜ[R] b) = g (1 ⊗ₜ[R] b)) : f = g := by
  refine AlgEquiv.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
  · intro s b
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

-- On every test over V, use naturality to evaluate the transported universal point.
private theorem shift_scheme (P : C.Normalization) {U V : TestOverX M} (a : Fˣ)
    (φ : U ⟶ (⟨V.test, a • V.pt⟩ : TestOverX M)) :
    letI := ((algebraMap V.test.carrier (P.J V).alg.obj).comp φ.hom.toRingHom).toAlgebra
    ∃ α : (P.J U).alg.obj →ₐ[U.test.carrier] (P.J V).alg.obj,
      ∀ {W : TestOverX M} (ψ : V ⟶ W) (ζ : U ⟶ (⟨W.test, a • W.pt⟩ : TestOverX M)),
        φ ≫ scalarEndoMap M a ψ = ζ →
        letI := ψ.hom.toRingHom.toAlgebra
        letI : Algebra U.test.carrier W.test.carrier := ζ.hom.toRingHom.toAlgebra
        letI := W.test.algebraMapB.toAlgebra
        ∀ (x : (P.J V).alg.obj →ₐ[V.test.carrier] W.test.carrier)
          (y : (P.J U).alg.obj →ₐ[U.test.carrier] W.test.carrier),
        (∀ s : P.P.V.unop.obj, C.Y.act a W ((P.J U).points ζ y (1 ⊗ₜ[𝓞 H] s)) =
          (P.J V).points ψ x (1 ⊗ₜ[𝓞 H] shiftCoeff P a s)) ↔ ∀ e, y e = x (α e) := by
  let R := U.test.carrier
  let S := V.test.carrier
  let T := (P.J V).alg.obj
  let : Algebra (𝓞 H) R := U.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) S := V.test.algebraMapB.toAlgebra
  let : Algebra R S := φ.hom.toRingHom.toAlgebra
  let : Algebra R T := ((algebraMap S T).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨α, hv⟩ := shift_universal P a φ
  refine ⟨α, ?_⟩
  rintro W ψ _ rfl x y
  let ζ := φ ≫ scalarEndoMap M a ψ
  let : Algebra S W.test.carrier := ψ.hom.toRingHom.toAlgebra
  let : Algebra R W.test.carrier := ζ.hom.toRingHom.toAlgebra
  let : Algebra (𝓞 H) W.test.carrier := W.test.algebraMapB.toAlgebra
  let xU : T →ₐ[R] W.test.carrier :=
    { x.toRingHom with commutes' := fun b ↦ x.commutes (φ.hom.toRingHom b) }
  let p := (P.J U).points ζ
  let q := (P.J V).points ψ
  have hd (s : P.P.V.unop.obj) : C.Y.act a W (p (xU.comp α) (1 ⊗ₜ[𝓞 H] s)) =
      q x (1 ⊗ₜ[𝓞 H] shiftCoeff P a s) := by
    let z := (P.J U).classify T α (1 ⊗ₜ[R] (1 ⊗ₜ[𝓞 H] s))
    let b := coverBaseChangeIso C.Y.cover ψ
    have h := (shiftCover_map C.Y a φ ψ T x z).trans
      (congrArg (b ∘ Algebra.TensorProduct.map x (AlgHom.id S _)) (hv s))
    have hn := (P.J V).natural x (AlgHom.id S T) (shiftCoeff P a s)
    rw [AlgHom.comp_id] at hn
    exact (congrArg (C.Y.act a W) ((P.J U).points_spec ζ (xU.comp α) s)).trans
      ((congrArg (shiftCover C.Y a (V := W) ζ) ((P.J U).natural xU α s).symm).trans
        (h.trans ((congrArg b hn).trans ((P.J V).points_spec ψ x (shiftCoeff P a s)).symm)))
  exact ⟨fun h e ↦ DFunLike.congr_fun (p.injective (coeffIso_ext fun s ↦
      (C.Y.act a W).injective ((h s).trans (hd s).symm))) e,
    fun h s ↦ (congrArg (fun χ ↦ C.Y.act a W (p χ (1 ⊗ₜ[𝓞 H] s))) (AlgHom.ext h)).trans (hd s)⟩

-- The two applications below have the same square, with f the horizontal action or a member map.
private theorem shift_square (P : C.Normalization) {U V : TestOverX M} (a : Fˣ)
    (φ : U ⟶ (scalarEndo M a).obj V) :
    ∃ α : (P.J U).alg.obj →+* (P.J V).alg.obj,
      α.comp (algebraMap U.test.carrier (P.J U).alg.obj) =
        (algebraMap V.test.carrier (P.J V).alg.obj).comp φ.hom.toRingHom ∧
      ∀ {Z W : TestOverX M} (π : U ⟶ Z) (ψ : V ⟶ W) (f : Z ⟶ (scalarEndo M a).obj W),
        φ ≫ scalarEndoMap M a ψ = π ≫ f →
        letI := π.hom.toRingHom.toAlgebra
        letI := ψ.hom.toRingHom.toAlgebra
        letI := Z.test.algebraMapB.toAlgebra
        letI := W.test.algebraMapB.toAlgebra
        ∀ (x : (P.J U).alg.obj →ₐ[U.test.carrier] Z.test.carrier)
          (y : (P.J V).alg.obj →ₐ[V.test.carrier] W.test.carrier),
        (∀ s : P.P.V.unop.obj,
          C.Y.act a W (C.Y.cover.pullbackMap f ((P.J U).points π x (1 ⊗ₜ[𝓞 H] s))) =
            (P.J V).points ψ y (1 ⊗ₜ[𝓞 H] shiftCoeff P a s)) ↔
          ∀ e, f.hom.toRingHom (x e) = y (α e) := by
  let : Algebra U.test.carrier (P.J V).alg.obj :=
    ((algebraMap V.test.carrier (P.J V).alg.obj).comp φ.hom.toRingHom).toAlgebra
  obtain ⟨α, hα⟩ := shift_scheme P (V := V) a φ
  refine ⟨α.toRingHom, RingHom.ext α.commutes, ?_⟩
  intro Z W π ψ f h x y
  let : Algebra U.test.carrier Z.test.carrier := π.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier W.test.carrier := (π ≫ f).hom.toRingHom.toAlgebra
  let d : (P.J U).alg.obj →ₐ[U.test.carrier] W.test.carrier :=
    { f.hom.toRingHom.comp x.toRingHom with
      commutes' := fun b ↦ congrArg f.hom.toRingHom (x.commutes b) }
  have hd := shift_pullback P π f x d (fun _ ↦ rfl)
  refine Iff.trans ?_ (hα ψ (π ≫ f) h y d)
  exact forall_congr' fun s ↦ iff_of_eq (congrArg (· = _) (congrArg (C.Y.act a W) (hd s)))

private theorem scalar_family_test_map {A B : AdmissibleFamily M ρ} (a : Fˣ)
    (Φ : FamilyHom B A) (hc : Continuous Φ.toRingHom)
    (hact : (horizontalActionTestHom M a).hom.toRingHom = Φ.boundaryMap)
    (f : ∀ r, B.member r ⟶ (scalarEndo M a).obj (A.member r)) (hf : ∀ r, (f r).hom = Φ.memberHom r) :
    ∃ φ : familyTestObj B ⟶ (scalarEndo M a).obj (familyTestObj A),
      φ.hom.toRingHom = Φ.toRingHom ∧
      φ ≫ scalarEndoMap M a (familyTestToHorizontalHom A) =
        familyTestToHorizontalHom B ≫ horizontalActionTestHom M a ∧
      ∀ r, φ ≫ scalarEndoMap M a (familyTestProjHom A r) = familyTestProjHom B r ≫ f r := by
  have hproj (r : ℕ) (x : FamilyTestRing B) :
      (familyTestProj A r).toRingHom (Φ.toRingHom x) =
        (f r).hom.toRingHom ((familyTestProj B r).toRingHom x) :=
    (Φ.proj_comm r x).trans
      (congrArg (fun h ↦ h.toRingHom ((familyTestProj B r).toRingHom x)) (hf r).symm)
  have hplus (x : FamilyTestRing B) (hx : x ∈ compatiblePlus B) : Φ.toRingHom x ∈ compatiblePlus A := by
    have hp (i : ℕ) : BoundedProduct.eval A i (Φ.toRingHom x).val ∈ (A.member i).test.plus :=
      (hproj i x).symm ▸ (f i).hom.map_mem_plus _ (((mem_compatiblePlus_iff B _).mp hx).2 i)
    refine (mem_compatiblePlus_iff A _).mpr ⟨csSup_le (Set.range_nonempty _) ?_, hp⟩
    rintro _ ⟨i, rfl⟩
    apply Real.sSup_le _ zero_le_one
    rintro _ ⟨y, rfl⟩
    exact y.le_one_on_plus _ (hp i)
  let ψ : familyTest B ⟶ familyTest A :=
    { toRingHom := Φ.toRingHom
      continuous_toRingHom := hc
      map_mem_plus := hplus
      commutes := RingHom.ext fun b ↦ Subtype.ext (Subtype.ext (funext fun i ↦
        (hproj i ((familyTest B).algebraMapB b)).trans (RingHom.congr_fun (f i).hom.commutes b))) }
  have hpoint : (familyTestObj B).pt.map ψ = a • (familyTestObj A).pt := by
    refine PuncturedTowerPoint.ext (funext fun n ↦ Subtype.ext (Subtype.ext (funext fun i ↦ ?_)))
    have h₁ : ((familyTestObj B).pt.map ψ).map (familyTestProj A i) =
        ((familyTestObj B).pt.map (familyTestProj B i)).map (f i).hom := by
      have h : ψ ≫ familyTestProj A i = familyTestProj B i ≫ (f i).hom :=
        UniformTateTest.Hom.ext (RingHom.ext (hproj i))
      exact congrArg (fun q ↦ (familyTestObj B).pt.map q) h
    have h₂ := (congrArg (fun x ↦ x.map (f i).hom) ((familyTestObj_spec B).1 i)).trans (f i).map_pt
    have h₃ := (scalarAct_map M (familyTestProj A i) a (familyTestObj A).pt).trans
      (congrArg (a • ·) ((familyTestObj_spec A).1 i))
    exact congrArg (fun x ↦ x.coord n) (h₁.trans (h₂.trans h₃.symm))
  refine ⟨⟨ψ, hpoint⟩, rfl, TestOverX.Hom.ext (UniformTateTest.Hom.ext ?_), fun r ↦
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext (hproj r)))⟩
  exact Φ.boundary_comm.trans
    (congrArg (fun q ↦ q.comp (familyTestToHorizontal B).toRingHom) hact.symm)

private theorem shift_horizontal (P : C.Normalization) (a : Fˣ) (s : P.P.V.unop.obj) :
    C.Y.act a (horizontalTestObj M)
      (C.Y.cover.pullbackMap (horizontalActionTestHom M a)
        (C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s))) =
      C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι (shiftCoeff P a s)) := by
  refine (restrictToHorizontal_obj_act M C.Y a _).symm.trans
    ((C.e.hom.comm a _).trans ?_)
  apply congrArg C.e.hom.toAlgHom
  refine (DFunLike.congr_fun (horizontalPullback_obj_act c C.P a)
    ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)).trans ?_
  have ht := horizontalTensorAct_tmul c C.P a (1 : HorizontalField H) (P.ι s)
  simp only [map_one] at ht
  exact ht.trans (congrArg (fun z ↦ (1 : HorizontalField H) ⊗ₜ[H] z) (P.equivariant a s).symm)

-- Express both projections at the common cut used in tail_section_map_compat.
private theorem shift_projection {A : AdmissibleFamily M ρ} (t : P.Tail A)
    {N : ℕ} (hN : t.start ≤ N) (j : ℕ) (e : (P.J (familyTestObj A)).alg.obj) :
    (((P.J (familyTestObj A)).points (familyTestProjHom A (j + N))).symm
      (t.atIndex (j + N) (by omega))).toFun e =
    cast (congrArg (fun k ↦ (A.member k).test.carrier)
      (by omega : j + (N - t.start) + t.start = j + N))
      ((familyTestProj (A.tail t.start) (j + (N - t.start))).toRingHom (t.lift.toFun e)) := by
  have hidx : j + N - t.start = j + (N - t.start) := by omega
  exact eq_of_heq ((heq_of_eq (t.atIndex_spec (j + N) (by omega) e)).trans
    ((cast_heq _ _).trans ((congr_arg_heq
      (fun k ↦ (familyTestProj (A.tail t.start) k).toRingHom (t.lift.toFun e)) hidx).trans
        (cast_heq _ _).symm)))

private theorem shift_tail_map {A B : AdmissibleFamily M ρ} (t : P.Tail B) (u : P.Tail A)
    (Φ : FamilyHom B A)
    (α : (P.J (familyTestObj B)).alg.obj →+* (P.J (familyTestObj A)).alg.obj)
    (hbase : α.comp (algebraMap (familyTestObj B).test.carrier (P.J (familyTestObj B)).alg.obj) =
      (algebraMap (familyTestObj A).test.carrier (P.J (familyTestObj A)).alg.obj).comp Φ.toRingHom)
    (hb : ∀ e, (familyTestToHorizontal (A.tail u.start)).toRingHom (u.lift.toFun (α e)) =
      Φ.boundaryMap ((familyTestToHorizontal (B.tail t.start)).toRingHom (t.lift.toFun e))) :
    ∀ᶠ i in cofinite, ∃ (ht : t.start ≤ i) (hu : u.start ≤ i), ∀ e,
      (Φ.memberHom i).toRingHom
        ((((P.J (familyTestObj B)).points (familyTestProjHom B i)).symm (t.atIndex i ht)).toFun e) =
        (((P.J (familyTestObj A)).points (familyTestProjHom A i)).symm (u.atIndex i hu)).toFun (α e) := by
  let E : CommAlgCat.FiniteEtale.{u} (FamilyTestRing B) := (P.J (familyTestObj B)).alg
  let E' : CommAlgCat.FiniteEtale.{u} (FamilyTestRing A) := (P.J (familyTestObj A)).alg
  obtain ⟨N, ht, hu, hp⟩ := tail_section_map_compat Φ E.obj E'.obj α hbase
    t.start u.start t.lift u.lift hb
  rw [Nat.cofinite_eq_atTop]
  refine Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, (Nat.sub_add_cancel hi).symm⟩
  exact ⟨by omega, by omega, fun e ↦
    (congrArg (Φ.memberHom (j + N)).toRingHom (shift_projection t ht j e)).trans
      ((hp j e).symm.trans (shift_projection u hu j (α e)).symm)⟩

-- Compare the two lifts at the horizontal boundary, then decode their member points.
private theorem shift_evaluate {A B : AdmissibleFamily M ρ} (t : P.Tail B) (u : P.Tail A) (a : Fˣ)
    (Φ : FamilyHom B A) (hc : Continuous Φ.toRingHom)
    (hb : Φ.boundaryMap = (horizontalActionEquiv c a).toRingHom)
    (f : ∀ r, B.member r ⟶ (scalarEndo M a).obj (A.member r)) (hf : ∀ r, (f r).hom = Φ.memberHom r) :
    ∀ᶠ i in cofinite, ∃ (ht : t.start ≤ i) (hu : u.start ≤ i), ∀ s : P.P.V.unop.obj,
      letI := (B.member i).test.algebraMapB.toAlgebra
      letI := (A.member i).test.algebraMapB.toAlgebra
      C.Y.act a (A.member i) (C.Y.cover.pullbackMap (f i) (t.atIndex i ht (1 ⊗ₜ[𝓞 H] s))) =
        u.atIndex i hu (1 ⊗ₜ[𝓞 H] shiftCoeff P a s) := by
  have hact : (horizontalActionTestHom M a).hom.toRingHom = Φ.boundaryMap :=
    (congrArg UniformTateTest.Hom.toRingHom (horizontalActionTestHom_hom M a)).trans
      ((horizontalActionHom_toRingHom c a).trans hb.symm)
  obtain ⟨φ, hφ, hπ, hproj⟩ := scalar_family_test_map a Φ hc hact f hf
  obtain ⟨α, hbase, hα⟩ := shift_square P a φ
  obtain ⟨x, hx, hxspec⟩ := t.boundary
  obtain ⟨y, hy, hyspec⟩ := u.boundary
  have hxy := (hα (familyTestToHorizontalHom B) (familyTestToHorizontalHom A)
    (horizontalActionTestHom M a) hπ x y).mp fun s ↦
      (congrArg (C.Y.act a (horizontalTestObj M) ∘ C.Y.cover.pullbackMap (horizontalActionTestHom M a))
        (hxspec s)).trans ((shift_horizontal P a s).trans (hyspec (shiftCoeff P a s)).symm)
  have htail := shift_tail_map t u Φ α (hbase.trans (congrArg _ hφ)) fun e ↦
    (hy (α e)).symm.trans ((hxy e).symm.trans
      ((RingHom.congr_fun hact _).trans (congrArg Φ.boundaryMap (hx e))))
  filter_upwards [htail] with i hi
  obtain ⟨ht, hu, he⟩ := hi
  let : Algebra (𝓞 H) (B.member i).test.carrier := (B.member i).test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) (A.member i).test.carrier := (A.member i).test.algebraMapB.toAlgebra
  let p := (P.J (familyTestObj B)).points (familyTestProjHom B i)
  let q := (P.J (familyTestObj A)).points (familyTestProjHom A i)
  have hd := (hα (familyTestProjHom B i) (familyTestProjHom A i) (f i) (hproj i)
    (p.symm (t.atIndex i ht)) (q.symm (u.atIndex i hu))).mpr fun e ↦
      (congrArg (fun m ↦ m.toRingHom ((p.symm (t.atIndex i ht)).toFun e)) (hf i)).trans (he e)
  exact ⟨ht, hu, fun s ↦
    (congrArg (fun θ ↦ C.Y.act a (A.member i) (C.Y.cover.pullbackMap (f i) (θ (1 ⊗ₜ[𝓞 H] s))))
      (p.apply_symm_apply _).symm).trans ((hd s).trans
        (congrArg (fun θ ↦ θ (1 ⊗ₜ[𝓞 H] shiftCoeff P a s)) (q.apply_symm_apply _)))⟩

-- The given tail already supplies the horizontal isomorphism. Reclassify it over B.
private theorem shift_tail {A : AdmissibleFamily M ρ} (t : P.Tail A)
    (B : AdmissibleFamily M ρ) : Nonempty (P.Tail B) := by
  obtain ⟨x, _, hx⟩ := t.boundary
  let θ := (P.J (familyTestObj A)).points (familyTestToHorizontalHom A) x
  let p := (P.J (familyTestObj B)).points (familyTestToHorizontalHom B)
  let E : CommAlgCat.FiniteEtale.{u} (FamilyTestRing B) := (P.J (familyTestObj B)).alg
  obtain ⟨N, y, hy⟩ := tail_section_exists B E.obj (p.symm θ)
  let := (horizontalTestObj M).test.algebraMapB.toAlgebra
  exact ⟨⟨N, y, p.symm θ, fun e ↦ (hy e).symm, fun s ↦
    (congrArg (fun σ ↦ σ (1 ⊗ₜ[𝓞 H] s)) (p.apply_symm_apply θ)).trans (hx s)⟩⟩

end

/-- Paper: Complete IV.1.5.1, p. 388. The two projections themselves
intertwine [p] away from finitely many pairs. Transport the shifted
member back to the translate of the original one by the identity field map. -/
theorem shift_sections (t : P.Tail (D.array e)) :
    let A := D.array e
    let p := pUnit F v.p v.prime
    ∀ᶠ r in cofinite, ∃ (hr : t.start ≤ r) (hs : t.start ≤ shift e r)
        (f : A.member (shift e r) ⟶ (scalarEndo M p).obj (A.member r)),
      HEq f.hom (𝟙 (A.member r).test) ∧ ∀ s : P.P.V.unop.obj,
        letI := ((D.array e).member (shift e r)).test.algebraMapB.toAlgebra
        letI := ((D.array e).member r).test.algebraMapB.toAlgebra
        C.Y.act p (A.member r)
            (C.Y.cover.pullbackMap f (t.atIndex (shift e r) hs (1 ⊗ₜ[𝓞 H] s))) =
          t.atIndex r hr (1 ⊗ₜ[𝓞 H] ((P.P.ρ p).asHom.unop).hom.hom s) := by
  intro A p
  let B := A.subfamily (shift e) (shift_cofinite e)
  obtain ⟨u⟩ := shift_tail t B
  obtain ⟨Φ, hc, _, hb, hmem⟩ := D.shift_map e
  choose f hf hid _ using hmem
  filter_upwards [t.subfamily (shift e) (shift_cofinite e) u, shift_evaluate u t p Φ hc hb f hf]
    with r hsub hmap
  obtain ⟨hs, _, h⟩ := hsub
  obtain ⟨_, hr, he⟩ := hmap
  refine ⟨hr, hs, f r, hid r, fun s ↦ ?_⟩
  let := (A.member (shift e r)).test.algebraMapB.toAlgebra
  exact (congrArg (fun θ ↦ C.Y.act p (A.member r)
    (C.Y.cover.pullbackMap (f r) (θ (1 ⊗ₜ[𝓞 H] s)))) h).trans (he s)

section

private theorem section_eq_of_generators {V : TestOverX M}
    {E : Type u} [CommRing E] [Algebra V.test.carrier E] :
    letI := V.test.algebraMapB.toAlgebra
    ∀ {f g : (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier] E},
      (∀ s, f (1 ⊗ₜ[𝓞 H] s) = g (1 ⊗ₜ[𝓞 H] s)) → f = g := by
  let := V.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) E := ((algebraMap V.test.carrier E).comp V.test.algebraMapB).toAlgebra
  have : IsScalarTower (𝓞 H) V.test.carrier E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro f g h
  apply AlgEquiv.coe_toAlgHom_injective
  exact Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext h)

private theorem equivariant_sections_agree {V W : TestOverX M} (a : Fˣ)
    (hW : W = (scalarEndo M a).obj V) (h₁ : RankOneFieldTest V) (h₂ : RankOneFieldTest W)
    (f : W ⟶ (scalarEndo M a).obj V) (hf : HEq f.hom (𝟙 V.test)) :
    letI := V.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    ∀ (s₁ : (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier] (C.Y.cover.alg V).obj)
      (s₂ : (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier] (C.Y.cover.alg W).obj),
      (∀ s, C.Y.act a V (C.Y.cover.pullbackMap f (s₂ (1 ⊗ₜ[𝓞 H] s))) =
        s₁ (1 ⊗ₜ[𝓞 H] ((P.P.ρ a).asHom.unop).hom.hom s)) →
      (s₂ = P.prescribed W h₂ ↔ s₁ = P.prescribed V h₁) := by
  subst W
  let W := (scalarEndo M a).obj V
  let := V.test.algebraMapB.toAlgebra
  let := W.test.algebraMapB.toAlgebra
  have hf' : f = 𝟙 ((scalarEndo M a).obj V) := TestOverX.Hom.ext (eq_of_heq hf)
  intro s₁ s₂ h
  rw [hf', C.Y.cover.pullbackMap_id] at h
  let R := P.P.V.unop.obj
  let m (p : Fˣ) : R →ₐ[𝓞 H] R := ((P.P.ρ p).asHom.unop).hom.hom
  have hm (s : R) : m a (m a⁻¹ s) = s := by
    have hmul := congrArg (fun z : End P.P.V ↦ z.asHom.unop.hom.hom) (map_mul P.P.ρ a⁻¹ a)
    rw [inv_mul_cancel, map_one] at hmul
    exact (DFunLike.congr_fun hmul s).symm
  have hcomp (s : R) : C.Y.act a V (P.prescribed W h₂ (1 ⊗ₜ[𝓞 H] s)) =
        P.prescribed V h₁ (1 ⊗ₜ[𝓞 H] m a s) := P.prescribed_equivariant V h₁ a 1 s
  constructor
  · rintro rfl
    apply section_eq_of_generators (V := V)
    intro s
    exact (congrArg (fun b ↦ s₁ (1 ⊗ₜ[𝓞 H] b)) (hm s)).symm.trans
      ((h (m a⁻¹ s)).symm.trans ((hcomp (m a⁻¹ s)).trans
        (congrArg (fun b ↦ P.prescribed V h₁ (1 ⊗ₜ[𝓞 H] b)) (hm s))))
  · rintro rfl
    apply section_eq_of_generators (V := W)
    intro s
    exact (C.Y.act a V).injective ((h s).trans (hcomp s).symm)

end

/-- Paper: Complete IV.1.5.1, p. 388. Combine tail_section_subfamily_compat
for the shift with tail_section_map_compat for the [p] boundary map,
using equivariance of C.e and of the field prescriptions. -/
theorem shift_agreement (t : P.Tail (D.array e)) :
    ∀ᶠ k : ℕ × ℕ in cofinite, t.Agrees (e (k.1, k.2 + 1)) ↔ t.Agrees (e k) := by
  let A := D.array e
  have hfield (r : ℕ) : RankOneFieldTest (A.member r) :=
    U.atRankOne_isFieldTest (X.x (e.symm r).1) X.pos X.lt
  have h : ∀ᶠ r in cofinite, t.Agrees (shift e r) ↔ t.Agrees r := by
    filter_upwards [D.shift_sections e t] with r hr
    obtain ⟨hr, hs, f, hf, he⟩ := hr
    have hcomp := equivariant_sections_agree (P := P) _ (D.shifted_member e r)
      (hfield r) (hfield (shift e r)) f hf (t.atIndex r hr) (t.atIndex (shift e r) hs) he
    exact ⟨fun ⟨_, _, h⟩ ↦ ⟨hr, hfield r, hcomp.mp h⟩, fun ⟨_, _, h⟩ ↦
      ⟨hs, hfield (shift e r), hcomp.mpr h⟩⟩
  simpa only [shift, Equiv.symm_apply_apply] using e.injective.tendsto_cofinite.eventually h

section

private theorem agrees_subfamily {A : AdmissibleFamily M ρ} (t : P.Tail A)
    (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite) (s : P.Tail (A.subfamily σ hσ)) :
    ∀ᶠ i in cofinite, t.Agrees (σ i) ↔ s.Agrees i := by
  filter_upwards [t.subfamily σ hσ s] with i hi
  obtain ⟨ht, hs, he⟩ := hi
  exact ⟨fun ⟨_, h, hh⟩ ↦ ⟨hs, h, he.symm.trans hh⟩,
    fun ⟨_, h, hh⟩ ↦ ⟨ht, h, he.trans hh⟩⟩

private theorem agrees_subfamily_of_eq {A B : AdmissibleFamily M ρ} (t : P.Tail A)
    (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite) (hB : A.subfamily σ hσ = B) (s : P.Tail B) :
    ∀ᶠ i in cofinite, t.Agrees (σ i) ↔ s.Agrees i := by
  subst B
  exact agrees_subfamily t σ hσ s

end

/-- Paper: Complete IV.1.5.1, p. 388. Compare a fixed row with its
own pIterationFamily using tail_section_subfamily_compat. -/
theorem row_agreement (t : P.Tail (D.array e)) (i : ℕ) :
    ∀ᶠ j in cofinite, t.Agrees (e (i, j)) := by
  obtain ⟨W, hW⟩ := D.log_test i
  have hWfield : RankOneFieldTest W.toTestOverX :=
    hW.symm ▸ U.atRankOne_isFieldTest (X.x i) X.pos X.lt
  let σ (j : ℕ) := e (i, j)
  have hσ : Tendsto σ cofinite cofinite :=
    Function.Injective.tendsto_cofinite fun _ _ h ↦ congrArg Prod.snd (e.injective h)
  let R := pIterationFamily M v.w v.p v.prime v.above W ρ X.pos X.lt
  have hR : (D.array e).subfamily σ hσ = R := by
    apply family_eq_of_members
    funext j
    have he := congrArg (fun k : ℕ × ℕ ↦
      (scalarEndo M (pUnit F v.p v.prime ^ k.2)).obj (X.family.member k.1)) (e.symm_apply_apply (i, j))
    exact he.trans (congrArg ((scalarEndo M (pUnit F v.p v.prime ^ j)).obj) hW.symm)
  have hr : ∃ s : P.Tail R, ∀ᶠ j in cofinite, s.Agrees j :=
    ⟨P.chosenTail R, (P.chosenTail R).row v W hWfield X.pos X.lt⟩
  obtain ⟨s, hs⟩ : ∃ s : P.Tail ((D.array e).subfamily σ hσ), ∀ᶠ j in cofinite, s.Agrees j := hR.symm ▸ hr
  filter_upwards [agrees_subfamily t σ hσ s, hs] with j hj hsj using hj.mpr hsj

/-- Paper: Complete IV.1.5.1, p. 388. Column zero recovers the original
family outside finitely many rows. -/
theorem column_zero (t : P.Tail (D.array e)) (s : P.Tail X.family) :
    ∀ᶠ i in cofinite, t.Agrees (e (i, 0)) ∧ s.Agrees i := by
  let σ (i : ℕ) := e (i, 0)
  have hσ : Tendsto σ cofinite cofinite :=
    Function.Injective.tendsto_cofinite fun _ _ h ↦ congrArg Prod.fst (e.injective h)
  have hF : (D.array e).subfamily σ hσ = X.family := by
    apply family_eq_of_members
    funext i
    have he := congrArg (fun k : ℕ × ℕ ↦
      (scalarEndo M (pUnit F v.p v.prime ^ k.2)).obj (X.family.member k.1)) (e.symm_apply_apply (i, 0))
    have hp : pUnit F v.p v.prime ^ (0 : ℕ) • (X.family.member i).pt = (X.family.member i).pt := by
      rw [pow_zero, one_smul]
    exact he.trans (congrArg (TestOverX.mk (X.family.member i).test) hp)
  have hgood := cofinite_column_zero (fun k ↦ t.Agrees (e k))
    ((D.shift_agreement e t).mono fun _ h ↦ h.mp) (D.row_agreement e t)
  filter_upwards [hgood, agrees_subfamily_of_eq t σ hσ hF s] with i hi hcomp using ⟨hi, hcomp.mp hi⟩

end Fixed

/-- Paper: Complete Lemma IV.1.5.1.1, p. 388. The fixed-place case
including the initially discarded indices. -/
theorem compatible_fixed {P : C.Normalization} (hv : ∀ i, X.over i v)
    (t : P.Tail X.family) : ∀ᶠ i in cofinite, t.Agrees i := by
  have hs := X.small_eventually v hv
  rw [Nat.cofinite_eq_atTop] at hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  let σ (i : ℕ) := i + N
  have hσ : Tendsto σ cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat N
  let Y : Approach U ρ :=
    ⟨X.pos, X.lt, X.unit, fun i ↦ X.x (σ i), fun i ↦ X.vertical (σ i),
      fun b hb ↦ (X.constants b hb).comp hσ⟩
  obtain ⟨D⟩ := Y.fixed_nonempty v (fun i ↦ hv (σ i)) (fun i ↦ hN (σ i) (Nat.le_add_left N i))
  have hfamily : X.family.subfamily σ hσ = Y.family := Fixed.family_eq_of_members rfl
  let s := P.chosenTail Y.family
  let a := P.chosenTail (D.array Nat.pairEquiv)
  have hy := (D.column_zero Nat.pairEquiv a s).mono fun _ h ↦ h.2
  have ht : ∀ᶠ i in cofinite, t.Agrees (σ i) := by
    filter_upwards [Fixed.agrees_subfamily_of_eq t σ hσ hfamily s, hy] with i hi h using hi.mpr h
  rw [Nat.cofinite_eq_atTop] at ht ⊢
  obtain ⟨K, hK⟩ := eventually_atTop.mp ht
  refine eventually_atTop.mpr ⟨K + N, fun i hi ↦ ?_⟩
  have hiN : N ≤ i := by omega
  simpa only [σ, Nat.sub_add_cancel hiN] using hK (i - N) (by omega)

end Approach

end Masullo.PartIV.Chapter1
