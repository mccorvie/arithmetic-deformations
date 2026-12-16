module

public import Masullo.PartIV.Chapter1.PerfectedDisc
import Masullo.PartIV.Chapter1.FamilyTestProduct_Imports

/-! Complete IV.1.3.1, p. 383. Admissible families, the bounded product and its vanishing ideal. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.3.1 (part 1): Normalized spectral norm (eq. (IV.1.3.1.1), p. 383) -/

section NormalizedSpectralNorm

/-- Paper: Complete IV.1.3.1, eq. (IV.1.3.1.1) (`iv:normalize`), p. 383. For a uniform complete
Tate test `S`, a topologically nilpotent unit `u ∈ S.carrier`, and `0 < ρ < 1`, the equivalent
spectral norm normalized by `|u| = ρ`:
`‖b‖ = sup_{x ∈ 𝓜_{u,ρ}(S)} |b|_x = sup_x ρ^{v_x(b) / v_x(u)}`. -/
@[expose] def normalizedSpectralNorm {B : Type u} [CommRing B] (S : UniformTateTest B)
    (u : S.carrier) (ρ : ℝ) (b : S.carrier) : ℝ :=
  sSup (Set.range fun x : RankOneSpectrum S u ρ ↦ x.seminorm b)

section

open Filter Topology

private theorem normalizedSpectralNorm_le {B : Type u} [CommRing B] (S : UniformTateTest B)
    (u : S.carrier) (ρ : ℝ) (b : S.carrier) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x : RankOneSpectrum S u ρ, x.seminorm b ≤ C) :
    normalizedSpectralNorm S u ρ b ≤ C :=
  Real.iSup_le h hC

private theorem normalizedSpectralNorm_nonneg {B : Type u} [CommRing B] (S : UniformTateTest B)
    (u : S.carrier) (ρ : ℝ) (b : S.carrier) : 0 ≤ normalizedSpectralNorm S u ρ b :=
  Real.iSup_nonneg fun x : RankOneSpectrum S u ρ ↦ apply_nonneg x.seminorm b

private theorem normalizedSpectralNorm_zero {B : Type u} [CommRing B] (S : UniformTateTest B)
    (u : S.carrier) (ρ : ℝ) : normalizedSpectralNorm S u ρ 0 = 0 :=
  le_antisymm (normalizedSpectralNorm_le S u ρ 0 0 le_rfl fun x ↦ (map_zero x.seminorm).le)
    (normalizedSpectralNorm_nonneg S u ρ 0)

private theorem normalizedSpectralNorm_bdd {B : Type u} [CommRing B] (S : UniformTateTest B)
    {u : S.carrier} (hu : IsTopologicallyNilpotent u) {ρ : ℝ} (hρ : 0 < ρ) (b : S.carrier) :
    BddAbove (Set.range fun x : RankOneSpectrum S u ρ ↦ x.seminorm b) := by
  have ht : Tendsto (fun n : ℕ ↦ u ^ n * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using Tendsto.mul_const b hu
  obtain ⟨n, hn⟩ := (ht.eventually (S.isOpen_plus.mem_nhds S.plus.zero_mem)).exists
  refine ⟨(ρ ^ n)⁻¹, Set.forall_mem_range.mpr fun x ↦ ?_⟩
  have h := x.le_one_on_plus _ hn
  rw [map_mul, map_pow, x.normalized] at h
  rwa [← one_div, le_div_iff₀ (pow_pos hρ n), mul_comm]

private theorem normalizedSpectralNorm_mul_u {B : Type u} [CommRing B] (S : UniformTateTest B)
    (u : S.carrier) (ρ : ℝ) (hρ : 0 ≤ ρ) (b : S.carrier) :
    normalizedSpectralNorm S u ρ (u * b) = ρ * normalizedSpectralNorm S u ρ b := by
  show (⨆ x : RankOneSpectrum S u ρ, x.seminorm (u * b)) =
    ρ * ⨆ x : RankOneSpectrum S u ρ, x.seminorm b
  rw [Real.mul_iSup_of_nonneg hρ]
  exact iSup_congr fun x ↦ by rw [map_mul, x.normalized]

private theorem normalizedSpectralNorm_mul_pow_u {B : Type u} [CommRing B]
    (S : UniformTateTest B) (u : S.carrier) (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) (b : S.carrier) :
    normalizedSpectralNorm S u ρ (u ^ n * b) = ρ ^ n * normalizedSpectralNorm S u ρ b := by
  induction n with
  | zero => simp only [pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_assoc, normalizedSpectralNorm_mul_u S u ρ hρ, ih, ← mul_assoc, ← pow_succ']

open RingSeminorm in
/-- A multiplicative seminorm realizes a prescribed nonzero value of a power-multiplicative
seminorm. The minimization follows the rank-one construction in `PerfectedDisc`. -/
private theorem spectral_zorn {R : Type*} [CommRing R] {σ : RingSeminorm R}
    (hpm : IsPowMul σ) {c : R} (hc : σ c ≠ 0) :
    ∃ α : MulRingSeminorm R, (∀ x, α x ≤ σ x) ∧ α c = σ c := by
  let P : (R → ℝ) → Prop := fun f ↦ ∃ τ : RingSeminorm R, ⇑τ = f ∧ IsPowMul τ ∧ τ 1 = 1 ∧
    τ c = σ c
  have hσ1 : σ 1 = 1 := (σ.seminorm_one_eq_one_iff_ne_zero hpm.map_one_le_one).2
    (RingSeminorm.ne_zero_iff.2 ⟨c, hc⟩)
  obtain ⟨m, hm_le, hm⟩ := zorn_ge_nonempty₀ {f | P f} (by
    intro C hCs hC y₀ hy₀
    have : Nonempty C := ⟨⟨y₀, hy₀⟩⟩
    choose p hp hppm hp1 hpc using fun z : C ↦ hCs z.property
    have hdir : Directed (· ≥ ·) (fun z : C ↦ (p z : R → ℝ)) := by
      simp only [hp]; exact hC.directedOn.directed_val
    refine ⟨iInfOfDirected p hdir, ⟨iInfOfDirected p hdir, rfl,
      isPowMul_iInfOfDirected p hdir hppm, ?_, ?_⟩, fun z hz a ↦ ?_⟩
    · rw [iInfOfDirected_apply]; simp only [hp1, ciInf_const]
    · rw [iInfOfDirected_apply]; simp only [hpc, ciInf_const]
    · exact (iInfOfDirected_le p hdir ⟨z, hz⟩ a).trans_eq (congrFun (hp ⟨z, hz⟩) a))
    (⇑σ) ⟨σ, rfl, hpm, hσ1, rfl⟩
  obtain ⟨τ, rfl, hτpm, hτ1, hτc⟩ := hm.prop
  -- minimality forces multiplicativity
  have hcmul (y : R) : τ (c * y) = τ c * τ y := by
    have hc0 : τ c ≠ 0 := hτc ▸ hc
    have hmem : P (seminormFromConst c τ) := ⟨_, rfl, seminormFromConst_isPowMul hτpm,
      seminormFromConst_one hc0 hτpm, (seminormFromConst_apply_c hc0 hτpm).trans hτc⟩
    have h := hm.eq_of_le hmem (fun a ↦ seminormFromConst_le_seminorm c τ a)
    rw [← h]
    exact seminormFromConst_const_mul hc0 hτpm y
  have hmul (d y : R) : τ (d * y) = τ d * τ y := by
    by_cases hd : τ d = 0
    · exact le_antisymm ((map_mul_le_mul τ d y).trans (by rw [hd])) (by
        rw [hd, zero_mul]; exact apply_nonneg τ _)
    · have hmem : P (seminormFromConst d τ) := ⟨_, rfl, seminormFromConst_isPowMul hτpm,
        seminormFromConst_one hd hτpm, (seminormFromConst_apply_of_isMul hd hτpm hcmul).trans hτc⟩
      have h := hm.eq_of_le hmem (fun a ↦ seminormFromConst_le_seminorm d τ a)
      rw [← h]
      exact seminormFromConst_const_mul hd hτpm y
  exact ⟨{ toAddGroupSeminorm := τ.toAddGroupSeminorm, map_one' := hτ1, map_mul' := hmul },
    hm_le, hτc⟩

/-- gauge exponents -/
private def spectral_exps {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (x : R) : Set ℤ :=
  {n | ((w⁻¹ ^ n : Rˣ) : R) * x ∈ A₀}

private theorem spectral_mem_exps {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (x : R) (n : ℤ) :
    n ∈ spectral_exps A₀ w x ↔ ((w⁻¹ ^ n : Rˣ) : R) * x ∈ A₀ := Iff.rfl

private theorem spectral_exps_anti {R : Type*} [CommRing R] {A₀ : Subring R} {w : Rˣ}
    (hw : (w : R) ∈ A₀) {x : R} {m n : ℤ} (hmn : m ≤ n) (hn : n ∈ spectral_exps A₀ w x) :
    m ∈ spectral_exps A₀ w x := by
  obtain ⟨k, rfl⟩ := Int.le.dest hmn
  have h : ((w⁻¹ ^ m : Rˣ) : R) * x = (w : R) ^ k * (((w⁻¹ ^ (m + k) : Rˣ) : R) * x) := by
    rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_add, zpow_natCast, inv_pow,
      mul_comm (w⁻¹ ^ m), mul_inv_cancel_left]
  rw [spectral_mem_exps, h]
  exact A₀.mul_mem (A₀.pow_mem hw k) hn

private noncomputable def spectral_gauge {R : Type*} [CommRing R] (A₀ : Subring R) (w : Rˣ) (ρ : ℝ)
    (x : R) : ℝ :=
  ⨅ n : spectral_exps A₀ w x, ρ ^ (n : ℤ)

variable {R : Type*} [CommRing R] {A₀ : Subring R} {w : Rˣ} {ρ : ℝ}

private theorem spectral_gauge_le (hρ₀ : 0 < ρ) {x : R} {n : ℤ} (hn : n ∈ spectral_exps A₀ w x) :
    spectral_gauge A₀ w ρ x ≤ ρ ^ n :=
  ciInf_le (f := fun n : spectral_exps A₀ w x ↦ ρ ^ (n : ℤ))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (zpow_pos hρ₀ _).le⟩ ⟨n, hn⟩

private theorem spectral_gauge_exists_lt {x : R} (hx : (spectral_exps A₀ w x).Nonempty) {r : ℝ}
    (hr : spectral_gauge A₀ w ρ x < r) : ∃ n ∈ spectral_exps A₀ w x, ρ ^ n < r := by
  have : Nonempty (spectral_exps A₀ w x) := hx.to_subtype
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨n, n.2, hn⟩

private theorem spectral_gauge_mul_le (hρ₀ : 0 < ρ) (hne : ∀ x, (spectral_exps A₀ w x).Nonempty) (x y : R) :
    spectral_gauge A₀ w ρ (x * y) ≤ spectral_gauge A₀ w ρ x * spectral_gauge A₀ w ρ y := by
  have hx : Nonempty (spectral_exps A₀ w x) := (hne x).to_subtype
  have hy : Nonempty (spectral_exps A₀ w y) := (hne y).to_subtype
  have h0 : 0 ≤ spectral_gauge A₀ w ρ y := Real.iInf_nonneg fun n ↦ (zpow_pos hρ₀ _).le
  rw [spectral_gauge.eq_def A₀ w ρ x, Real.iInf_mul_of_nonneg h0]
  refine le_ciInf fun n ↦ ?_
  rw [spectral_gauge.eq_def A₀ w ρ y, Real.mul_iInf_of_nonneg (zpow_pos hρ₀ _).le]
  refine le_ciInf fun m ↦ ?_
  rw [← zpow_add₀ hρ₀.ne']
  refine spectral_gauge_le hρ₀ ?_
  rw [spectral_mem_exps, zpow_add, Units.val_mul, mul_mul_mul_comm]
  exact A₀.mul_mem n.2 m.2

private theorem spectral_gauge_seminorm (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hw : (w : R) ∈ A₀)
    (hne : ∀ x, (spectral_exps A₀ w x).Nonempty) :
    ∃ p : RingSeminorm R, (∀ x, p x = spectral_gauge A₀ w ρ x) ∧ IsNonarchimedean p := by
  have hnn (x : R) : 0 ≤ spectral_gauge A₀ w ρ x := Real.iInf_nonneg fun n ↦ (zpow_pos hρ₀ _).le
  have hna (x y : R) : spectral_gauge A₀ w ρ (x + y) ≤ max (spectral_gauge A₀ w ρ x) (spectral_gauge A₀ w ρ y) := by
    refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨n, hn, hnr⟩ := spectral_gauge_exists_lt (hne x) ((le_max_left _ _).trans_lt hr)
    obtain ⟨m, hm, hmr⟩ := spectral_gauge_exists_lt (hne y) ((le_max_right _ _).trans_lt hr)
    have hmem : min n m ∈ spectral_exps A₀ w (x + y) := by
      rw [spectral_mem_exps, mul_add]
      exact A₀.add_mem (spectral_exps_anti hw (min_le_left n m) hn)
        (spectral_exps_anti hw (min_le_right n m) hm)
    refine (spectral_gauge_le hρ₀ hmem).trans_lt ?_
    rcases min_choice n m with h | h <;> rw [h] <;> assumption
  have hzero : spectral_gauge A₀ w ρ 0 = 0 := by
    refine le_antisymm (le_of_forall_gt fun r hr ↦ ?_) (hnn 0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hρ₁
    refine (spectral_gauge_le hρ₀ (n := n) ?_).trans_lt (by rwa [zpow_natCast])
    rw [spectral_mem_exps, mul_zero]; exact A₀.zero_mem
  have hneg (x : R) : spectral_gauge A₀ w ρ (-x) = spectral_gauge A₀ w ρ x := by
    have h : spectral_exps A₀ w (-x) = spectral_exps A₀ w x := by
      ext n; rw [spectral_mem_exps, spectral_mem_exps, mul_neg, neg_mem_iff]
    rw [spectral_gauge, spectral_gauge, h]
  let p : RingSeminorm R :=
    { toFun := spectral_gauge A₀ w ρ
      map_zero' := hzero
      add_le' := fun x y ↦ (hna x y).trans (max_le_add_of_nonneg (hnn x) (hnn y))
      neg' := hneg
      mul_le' := spectral_gauge_mul_le hρ₀ hne }
  exact ⟨p, fun _ ↦ rfl, hna⟩

private theorem spectral_gauge_normalization (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hw : (w : R) ∈ A₀)
    (hnot : ∀ a ∈ A₀, a * (w : R) ≠ 1) (hne : ∀ x, (spectral_exps A₀ w x).Nonempty)
    (p : RingSeminorm R) (hp : ∀ x, p x = spectral_gauge A₀ w ρ x) :
    (∀ a ∈ A₀, p a ≤ 1) ∧ p 1 = 1 ∧ p w = ρ ∧ p (↑w⁻¹ : R) ≤ ρ⁻¹ ∧
      (∀ y, p (w * y) = p w * p y) := by
  have hp_le (a : R) (ha : a ∈ A₀) : p a ≤ 1 := by
    rw [hp]
    refine (spectral_gauge_le hρ₀ (n := 0) ?_).trans_eq (zpow_zero ρ)
    rw [spectral_mem_exps, zpow_zero, Units.val_one, one_mul]; exact ha
  have hp1 : p 1 = 1 := by
    refine le_antisymm (hp_le 1 A₀.one_mem) ?_
    rw [hp]
    have : Nonempty (spectral_exps A₀ w 1) := (hne 1).to_subtype
    refine le_ciInf fun n ↦ ?_
    have hn : (n : ℤ) ≤ 0 := by
      by_contra hlt
      have h1 : (1 : ℤ) ∈ spectral_exps A₀ w 1 := spectral_exps_anti hw (by omega) n.2
      rw [spectral_mem_exps, zpow_one, mul_one] at h1
      exact hnot _ h1 w.inv_mul
    exact one_le_zpow_of_nonpos₀ hρ₀ hρ₁.le hn
  have hpw : p w ≤ ρ := by
    rw [hp]
    refine (spectral_gauge_le hρ₀ (n := 1) ?_).trans_eq (zpow_one ρ)
    rw [spectral_mem_exps, zpow_one, w.inv_mul]; exact A₀.one_mem
  have hpw' : p ((w⁻¹ : Rˣ) : R) ≤ ρ⁻¹ := by
    rw [hp]
    refine (spectral_gauge_le hρ₀ (n := -1) ?_).trans_eq (zpow_neg_one ρ)
    rw [spectral_mem_exps, zpow_neg_one, inv_inv, w.mul_inv]; exact A₀.one_mem
  have hpw_ge (y : R) : ρ * p y ≤ p (w * y) := by
    have h : p y ≤ ρ⁻¹ * p (w * y) := by
      have h' := (map_mul_le_mul p ((w⁻¹ : Rˣ) : R) (w * y)).trans
        (mul_le_mul_of_nonneg_right hpw' (apply_nonneg p _))
      rwa [← mul_assoc, w.inv_mul, one_mul] at h'
    calc ρ * p y ≤ ρ * (ρ⁻¹ * p (w * y)) := mul_le_mul_of_nonneg_left h hρ₀.le
      _ = p (w * y) := mul_inv_cancel_left₀ hρ₀.ne' _
  have hpwρ : p w = ρ := le_antisymm hpw (by simpa only [hp1, mul_one] using hpw_ge 1)
  have hpw_mul (y : R) : p (w * y) = p w * p y :=
    le_antisymm (map_mul_le_mul p _ y) (by rw [hpwρ]; exact hpw_ge y)
  exact ⟨hp_le, hp1, hpwρ, hpw', hpw_mul⟩

/-- The smoothed gauge realizes a value at least one at an element outside a root-closed
subring, in addition to normalizing the chosen unit. -/
private theorem spectral_exists_mulRingSeminorm (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hw : (w : R) ∈ A₀)
    (hnot : ∀ a ∈ A₀, a * (w : R) ≠ 1) (habs : ∀ x : R, ∃ n : ℕ, (w : R) ^ n * x ∈ A₀)
    {b : R} (hb : ∀ n : ℕ, n ≠ 0 → b ^ n ∉ A₀) :
    ∃ α : MulRingSeminorm R, α (w : R) = ρ ∧ (∀ a ∈ A₀, α a ≤ 1) ∧ 1 ≤ α b := by
  have hne (x : R) : (spectral_exps A₀ w x).Nonempty := by
    obtain ⟨n, hn⟩ := habs x
    refine ⟨-(n : ℤ), ?_⟩
    rw [spectral_mem_exps, zpow_neg, zpow_natCast, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
    exact hn
  obtain ⟨p, hp, hna⟩ := spectral_gauge_seminorm hρ₀ hρ₁ hw hne
  obtain ⟨hp_le, hp1, hpwρ, hpw', hpw_mul⟩ := spectral_gauge_normalization hρ₀ hρ₁ hw hnot hne p hp
  let σ : RingSeminorm R := smoothingSeminorm p hp1.le hna
  have hσ (x : R) : σ x = smoothingFun p x := rfl
  have hσw : σ w = ρ := by
    rw [hσ, smoothingFun_apply_of_map_mul_eq_mul p hp1.le hpw_mul, hpwρ]
  have hσb : 1 ≤ σ b := by
    rw [hσ]
    apply ge_of_tendsto' (tendsto_smoothingFun_of_map_one_le_one p hp1.le b)
    intro n
    by_cases hn : n = 0
    · simp only [hn, smoothingSeminormSeq, pow_zero, hp1, Nat.cast_zero, div_zero, Real.rpow_zero, le_refl]
    · apply Real.one_le_rpow _ (by positivity)
      by_contra! hlt
      rw [hp] at hlt
      obtain ⟨k, hk, hklt⟩ := spectral_gauge_exists_lt (hne (b ^ n)) hlt
      have hkpos : 0 < k := by
        by_contra! hkpos
        exact (not_lt_of_ge (one_le_zpow_of_nonpos₀ hρ₀ hρ₁.le hkpos)) hklt
      have hm := spectral_exps_anti hw (show (0 : ℤ) ≤ k from hkpos.le) hk
      rw [spectral_mem_exps, zpow_zero, Units.val_one, one_mul] at hm
      exact hb n hn hm
  obtain ⟨α, hα, hαb⟩ := spectral_zorn (σ := σ) (isPowMul_smoothingFun p hp1.le)
    (ne_of_gt (zero_lt_one.trans_le hσb))
  have hαw : α (w : R) ≤ ρ := (hα _).trans_eq hσw
  have hαwinv : α (↑w⁻¹ : R) ≤ ρ⁻¹ :=
    (hα _).trans ((smoothingFun_le_self p _).trans hpw')
  have hαw_ge : ρ ≤ α (w : R) := by
    have h : 1 ≤ α (w : R) * ρ⁻¹ := by
      calc
        1 = α (w : R) * α (↑w⁻¹ : R) := by rw [← map_mul, w.mul_inv, map_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hαwinv (apply_nonneg α _)
    rwa [← div_eq_mul_inv, le_div_iff₀ hρ₀, one_mul] at h
  exact ⟨α, le_antisymm hαw hαw_ge,
    fun a ha ↦ ((hα a).trans (smoothingFun_le_self p a)).trans (hp_le a ha), hαb ▸ hσb⟩

private theorem spectral_continuous {B : Type u} [CommRing B] (S : UniformTateTest B)
    (w : S.carrierˣ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (q : MulRingSeminorm S.carrier) (hq : ∀ a ∈ S.plus, q a ≤ 1) (hw : q w = ρ) :
    Continuous q := by
  refine continuous_iff_continuousAt.mpr fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ₁
  have hc : Continuous fun b : S.carrier ↦ ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hmem : ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (a - a) ∈ (S.plus : Set S.carrier) := by
    rw [sub_self, mul_zero]
    exact S.plus.zero_mem
  filter_upwards [hc.continuousAt.preimage_mem_nhds (S.isOpen_plus.mem_nhds hmem)] with b hb
  have h1 : b - a = (w : S.carrier) ^ n * (((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * (b - a)) := by
    rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
      mul_inv_cancel, one_pow, Units.val_one, one_mul]
  have h2 : q (b - a) ≤ ρ ^ n := by
    rw [h1, map_mul, map_pow, hw]
    exact mul_le_of_le_one_right (pow_nonneg hρ₀.le n) (hq _ hb)
  rw [Real.dist_eq]
  exact ((abs_sub_map_le_sub q b a).trans h2).trans_lt hn

private theorem spectral_isPowerBounded_of_lt_one {B : Type u} [CommRing B] (S : UniformTateTest B)
    {u : S.carrier} (hu_unit : IsUnit u) (hu_nilp : IsTopologicallyNilpotent u)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {b : S.carrier}
    (hb : normalizedSpectralNorm S u ρ b < 1) : Huber.IsPowerBounded b := by
  by_contra hbp
  obtain ⟨w, rfl⟩ := hu_unit
  have hA (a : S.carrier) : ∃ n : ℕ, (w : S.carrier) ^ n * a ∈ Huber.powerBoundedSubring S.carrier := by
    have ht : Tendsto (fun n : ℕ ↦ (w : S.carrier) ^ n * a) atTop (𝓝 0) := by
      simpa only [zero_mul] using Tendsto.mul_const a hu_nilp
    obtain ⟨n, hn⟩ := (ht.eventually (S.isOpen_plus.mem_nhds S.plus.zero_mem)).exists
    exact ⟨n, S.le_powerBounded hn⟩
  have hnot (a : S.carrier) (ha : a ∈ Huber.powerBoundedSubring S.carrier) : a * (w : S.carrier) ≠ 1 := by
    intro h
    have hnil := (Huber.mem_powerBoundedSubring.mp ha).isTopologicallyNilpotent_mul hu_nilp
    rw [h] at hnil
    have ht : Tendsto (fun _ : ℕ ↦ (1 : S.carrier)) atTop (𝓝 0) :=
      by simpa only [one_pow] using
        (show Tendsto (fun n : ℕ ↦ (1 : S.carrier) ^ n) atTop (𝓝 0) from hnil)
    have h10 : (1 : S.carrier) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    have hz : b = 0 := by rw [← one_mul b, h10, zero_mul]
    exact hbp (hz.symm ▸ Huber.isPowerBounded_zero)
  obtain ⟨q, hw, hq, hbq⟩ := spectral_exists_mulRingSeminorm hρ₀ hρ₁
    (Huber.mem_powerBoundedSubring.mpr (Huber.IsPowerBounded.of_isTopologicallyNilpotent hu_nilp))
    hnot hA (fun n hn h ↦ hbp (Huber.IsPowerBounded.of_pow hn (Huber.mem_powerBoundedSubring.mp h)))
  have hplus : ∀ a ∈ S.plus, q a ≤ 1 := fun a ha ↦ hq a (S.le_powerBounded ha)
  let x : RankOneSpectrum S w ρ := ⟨q, spectral_continuous S w hρ₀ hρ₁ q hplus hw, hplus, hw⟩
  exact hb.not_ge (hbq.trans (le_ciSup (normalizedSpectralNorm_bdd S hu_nilp hρ₀ b) x))

private theorem spectral_nhds_zero {B : Type u} [CommRing B] (S : UniformTateTest B)
    {u : S.carrier} (hu_unit : IsUnit u) (hu_nilp : IsTopologicallyNilpotent u)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (U : Set S.carrier) :
    U ∈ nhds (0 : S.carrier) ↔ ∃ ε > 0, { b : S.carrier | normalizedSpectralNorm S u ρ b < ε } ⊆ U := by
  obtain ⟨w, rfl⟩ := hu_unit
  let D := Huber.powerBoundedSubring S.carrier
  constructor
  · intro hU
    have hD : Huber.IsBounded (D : Set S.carrier) := Huber.IsUniform.isBounded_powerBoundedSubring
    obtain ⟨V, hV, hVU⟩ := Huber.isBounded_iff.mp hD U hU
    obtain ⟨n, hn⟩ := (hu_nilp.eventually_mem hV).exists
    refine ⟨ρ ^ n, pow_pos hρ₀ n, fun b hb ↦ ?_⟩
    let y := ((w⁻¹ ^ n : S.carrierˣ) : S.carrier) * b
    have hy : (w : S.carrier) ^ n * y = b := by
      dsimp only [y]
      rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
        mul_inv_cancel, one_pow, Units.val_one, one_mul]
    have hny : normalizedSpectralNorm S w ρ y < 1 := by
      have he := normalizedSpectralNorm_mul_pow_u S (w : S.carrier) ρ hρ₀.le n y
      rw [hy] at he
      exact lt_of_mul_lt_mul_left (by rw [← he, mul_one]; exact hb) (pow_nonneg hρ₀.le n)
    have hyD : y ∈ D := Huber.mem_powerBoundedSubring.mpr
      (spectral_isPowerBounded_of_lt_one S w.isUnit hu_nilp hρ₀ hρ₁ hny)
    exact hVU (Set.mem_mul.mpr ⟨_, hn, _, hyD, hy⟩)
  · rintro ⟨ε, hε, hεU⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ₁
    let e : S.carrier ≃ₜ S.carrier := Homeomorph.smul (w ^ n)
    have hopen := e.isOpenMap (S.plus : Set S.carrier) S.isOpen_plus
    apply mem_of_superset (hopen.mem_nhds ?_) ?_
    · exact ⟨0, S.plus.zero_mem, by simp only [e, Homeomorph.smul_apply, smul_zero]⟩
    · rintro _ ⟨b, hb, rfl⟩
      apply hεU
      have he : e b = (w : S.carrier) ^ n * b := by
        rw [← Units.val_pow_eq_pow_val]
        rfl
      rw [Set.mem_ofPred_eq, he, normalizedSpectralNorm_mul_pow_u S _ _ hρ₀.le]
      exact (mul_le_of_le_one_right (pow_nonneg hρ₀.le n)
        (normalizedSpectralNorm_le S _ _ _ _ zero_le_one fun x ↦ x.le_one_on_plus b hb)).trans_lt hn

end

/-- Paper: Complete IV.1.3.1, eq. (IV.1.3.1.1), p. 383. Basic properties of the normalized
spectral norm on a uniform complete Tate test when `0 < ρ < 1` and `u` is a topologically
nilpotent unit: boundedness of the supremum, nonnegativity, ultrametric triangle inequality,
submultiplicativity, `‖u * b‖ = ρ * ‖b‖`, definiteness (`‖b‖ = 0 ↔ b = 0`), and equivalence with
the ring topology of `S`. -/
theorem normalizedSpectralNorm_spec {B : Type u} [CommRing B] (S : UniformTateTest B)
    (u : S.carrier) (hu_unit : IsUnit u) (hu_nilp : IsTopologicallyNilpotent u)
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (∀ b : S.carrier, BddAbove (Set.range fun x : RankOneSpectrum S u ρ ↦ x.seminorm b)) ∧
    (∀ b : S.carrier, 0 ≤ normalizedSpectralNorm S u ρ b) ∧
    (∀ a b : S.carrier,
      normalizedSpectralNorm S u ρ (a + b) ≤
        max (normalizedSpectralNorm S u ρ a) (normalizedSpectralNorm S u ρ b)) ∧
    (∀ a b : S.carrier,
      normalizedSpectralNorm S u ρ (a * b) ≤
        normalizedSpectralNorm S u ρ a * normalizedSpectralNorm S u ρ b) ∧
    (∀ b : S.carrier, normalizedSpectralNorm S u ρ (-b) = normalizedSpectralNorm S u ρ b) ∧
    (∀ b : S.carrier, normalizedSpectralNorm S u ρ (u * b) = ρ * normalizedSpectralNorm S u ρ b) ∧
    (∀ b : S.carrier, normalizedSpectralNorm S u ρ b = 0 ↔ b = 0) ∧
    (∀ U : Set S.carrier,
      U ∈ nhds (0 : S.carrier) ↔ ∃ ε > 0, { b : S.carrier | normalizedSpectralNorm S u ρ b < ε } ⊆ U) := by
  let N := normalizedSpectralNorm S u ρ
  have hn : ∀ b, 0 ≤ N b := normalizedSpectralNorm_nonneg S u ρ
  have hb := normalizedSpectralNorm_bdd S hu_nilp hρ₀
  have hle (x : RankOneSpectrum S u ρ) (b : S.carrier) : x.seminorm b ≤ N b :=
    le_ciSup (hb b) x
  have hnhds := spectral_nhds_zero S hu_unit hu_nilp hρ₀ hρ₁
  refine ⟨hb, hn, ?_, ?_, ?_, normalizedSpectralNorm_mul_u S u ρ hρ₀.le, ?_, hnhds⟩
  · intro a b
    exact normalizedSpectralNorm_le S u ρ _ _ ((hn a).trans (le_max_left _ _)) fun x ↦
      (x.isNonarchimedean a b).trans (max_le_max (hle x a) (hle x b))
  · intro a b
    refine normalizedSpectralNorm_le S u ρ _ _ (mul_nonneg (hn a) (hn b)) fun x ↦ ?_
    rw [map_mul]
    exact mul_le_mul (hle x a) (hle x b) (apply_nonneg x.seminorm _) (hn a)
  · intro b
    exact iSup_congr fun x : RankOneSpectrum S u ρ ↦ map_neg_eq_map x.seminorm b
  · intro b
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ normalizedSpectralNorm_zero S u ρ⟩
    by_contra hne
    obtain ⟨ε, hε, hsub⟩ := (hnhds {b}ᶜ).mp (isClosed_singleton.isOpen_compl.mem_nhds
      (show (0 : S.carrier) ∈ {b}ᶜ from Ne.symm hne))
    exact hsub (show normalizedSpectralNorm S u ρ b < ε by rwa [h]) rfl

/-- On `H((h))`, the `|h| = ρ` ultrametric absolute value: `0` at `0` and `ρ^{ord(f)}` for `f ≠ 0`. -/
@[expose] def horizontalNorm (H : Type u) [Field H] (ρ : ℝ) (f : HorizontalField H) : ℝ :=
  letI := Classical.decEq (HorizontalField H)
  if f = 0 then 0 else ρ ^ ((HorizontalField.toLaurentSeries H f).order : ℤ)

end NormalizedSpectralNorm

/-! ### IV.1.3.1 (part 2): Admissible families, bounded product `P`, ideal `I`, and `R` (pp. 383–384) -/

section FamilyRingConstruction

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete IV.1.3.1, p. 383. A countably infinite family of uniform complete Tate tests
`A_i` mapping to the punctured division tower `X`, such that `h = h_1` maps to a topologically
nilpotent unit `u_i` in each `A_i`, satisfying conditions (a) and (b) for the normalized spectral
norm (IV.1.3.1.1) at radius `0 < ρ < 1`:
(a) every nonzero `b ∈ B = 𝓞_H` is eventually a unit and both `‖b‖_i` and `‖b⁻¹‖_i` tend to `1`;
(b) each fixed division coordinate `h_n` has norm uniformly bounded strictly below `1`. -/
structure AdmissibleFamily {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (ρ : ℝ) : Type (u + 1) where
  hρ₀ : 0 < ρ
  hρ₁ : ρ < 1
  member : ℕ → TestOverX M
  isUnit_h : ∀ i : ℕ, IsUnit ((member i).pt.coord 1)
  cond_a : ∀ b : 𝓞 H, b ≠ 0 →
    (∀ᶠ i in Filter.cofinite, IsUnit ((member i).test.algebraMapB b)) ∧
    Filter.Tendsto
      (fun i ↦ normalizedSpectralNorm (member i).test ((member i).pt.coord 1) ρ
        ((member i).test.algebraMapB b)) Filter.cofinite (nhds 1) ∧
    Filter.Tendsto
      (fun i ↦ normalizedSpectralNorm (member i).test ((member i).pt.coord 1) ρ
        (Ring.inverse ((member i).test.algebraMapB b))) Filter.cofinite (nhds 1)
  cond_b : ∀ n : ℕ+, ∃ r < (1 : ℝ), ∀ i : ℕ,
    normalizedSpectralNorm (member i).test ((member i).pt.coord 1) ρ ((member i).pt.coord n) ≤ r

namespace AdmissibleFamily

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

/-- The normalized spectral norm `‖·‖_i` on the `i`-th member ring `A_i` of the family. -/
@[expose] def memberNorm (Fam : AdmissibleFamily M ρ) (i : ℕ) (b : (Fam.member i).test.carrier) :
    ℝ :=
  normalizedSpectralNorm (Fam.member i).test ((Fam.member i).pt.coord 1) ρ b

/-- Paper: Complete IV.1.3.1, Lemma IV.1.3.1.1, p. 384. Restricting an admissible family along
any reindexing `σ : ℕ → ℕ` tending to infinity (`Filter.Tendsto σ cofinite cofinite`). -/
@[expose] def subfamily (Fam : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite) : AdmissibleFamily M ρ where
  hρ₀ := Fam.hρ₀
  hρ₁ := Fam.hρ₁
  member i := Fam.member (σ i)
  isUnit_h i := Fam.isUnit_h (σ i)
  cond_a b hb :=
    let h := Fam.cond_a b hb
    ⟨hσ.eventually h.1, h.2.1.comp hσ, h.2.2.comp hσ⟩
  cond_b n :=
    let ⟨r, hr, hbound⟩ := Fam.cond_b n
    ⟨r, hr, fun i ↦ hbound (σ i)⟩

/-- Paper: Complete IV.1.3.1, Lemma IV.1.3.1.1, p. 384. The cofinite tail family obtained by
discarding the first `N` indices `{0, ..., N - 1}`. -/
@[expose] def tail (Fam : AdmissibleFamily M ρ) (N : ℕ) : AdmissibleFamily M ρ :=
  Fam.subfamily (fun i ↦ i + N)
    (Nat.cofinite_eq_atTop ▸ Filter.tendsto_add_atTop_nat N)

end AdmissibleFamily

section BoundedProductAndFamilyRing

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

section

private theorem memberNorm_bounds (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    (∀ b, 0 ≤ Fam.memberNorm i b) ∧
    (∀ a b, Fam.memberNorm i (a + b) ≤ max (Fam.memberNorm i a) (Fam.memberNorm i b)) ∧
    (∀ a b, Fam.memberNorm i (a * b) ≤ Fam.memberNorm i a * Fam.memberNorm i b) ∧
    (∀ b, Fam.memberNorm i (-b) = Fam.memberNorm i b) ∧
    (∀ b, Fam.memberNorm i b = 0 ↔ b = 0) := by
  obtain ⟨_, hn, ha, hm, hneg, _, hz, _⟩ := normalizedSpectralNorm_spec (Fam.member i).test
    ((Fam.member i).pt.coord 1) (Fam.isUnit_h i) ((Fam.member i).pt.isTopologicallyNilpotent 1)
    ρ Fam.hρ₀ Fam.hρ₁
  exact ⟨hn, ha, hm, hneg, hz⟩

end

theorem boundedProduct_subring_axioms (Fam : AdmissibleFamily M ρ) :
    (∃ C : ℝ, ∀ i : ℕ, Fam.memberNorm i 1 ≤ C) ∧
    (∃ C : ℝ, ∀ i : ℕ, Fam.memberNorm i 0 ≤ C) ∧
    (∀ f g : ∀ i : ℕ, (Fam.member i).test.carrier,
      (∃ C : ℝ, ∀ i, Fam.memberNorm i (f i) ≤ C) →
      (∃ C : ℝ, ∀ i, Fam.memberNorm i (g i) ≤ C) →
      (∃ C : ℝ, ∀ i, Fam.memberNorm i (f i * g i) ≤ C) ∧
      (∃ C : ℝ, ∀ i, Fam.memberNorm i (f i + g i) ≤ C)) ∧
    (∀ f : ∀ i : ℕ, (Fam.member i).test.carrier,
      (∃ C : ℝ, ∀ i, Fam.memberNorm i (f i) ≤ C) →
      ∃ C : ℝ, ∀ i, Fam.memberNorm i (-f i) ≤ C) := by
  refine ⟨⟨1, fun i ↦ ?_⟩, ⟨0, fun i ↦ ?_⟩, ?_, ?_⟩
  · exact normalizedSpectralNorm_le _ _ _ _ _ zero_le_one fun x ↦ (map_one x.seminorm).le
  · exact ((memberNorm_bounds Fam i).2.2.2.2 0).mpr rfl |>.le
  · rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    have hC₀ := ((memberNorm_bounds Fam 0).1 (f 0)).trans (hC 0)
    refine ⟨⟨C * D, fun i ↦ ?_⟩, ⟨max C D, fun i ↦ ?_⟩⟩
    · obtain ⟨hn, _, hm, _, _⟩ := memberNorm_bounds Fam i
      exact (hm _ _).trans (mul_le_mul (hC i) (hD i) (hn _) hC₀)
    · exact ((memberNorm_bounds Fam i).2.1 _ _).trans (max_le_max (hC i) (hD i))
  · rintro f ⟨C, hC⟩
    exact ⟨C, fun i ↦ ((memberNorm_bounds Fam i).2.2.2.1 _).le.trans (hC i)⟩

/-- The subring of norm-bounded tuples inside `∏_i A_i`. -/
@[expose] def boundedProductSubring (Fam : AdmissibleFamily M ρ) :
    Subring (∀ i : ℕ, (Fam.member i).test.carrier) where
  carrier := { f | ∃ C : ℝ, ∀ i : ℕ, Fam.memberNorm i (f i) ≤ C }
  mul_mem' hf hg := ((boundedProduct_subring_axioms Fam).2.2.1 _ _ hf hg).1
  one_mem' := (boundedProduct_subring_axioms Fam).1
  add_mem' hf hg := ((boundedProduct_subring_axioms Fam).2.2.1 _ _ hf hg).2
  zero_mem' := (boundedProduct_subring_axioms Fam).2.1
  neg_mem' hf := (boundedProduct_subring_axioms Fam).2.2.2 _ hf

/-- Paper: Complete IV.1.3.1, p. 383. The bounded product ring `P = ∏^{bd}_i A_i` of norm-bounded
families with respect to the normalized spectral norms (IV.1.3.1.1). -/
@[expose] def BoundedProduct (Fam : AdmissibleFamily M ρ) : Type u :=
  boundedProductSubring Fam

instance instCommRingBoundedProduct (Fam : AdmissibleFamily M ρ) :
    CommRing (BoundedProduct Fam) :=
  inferInstanceAs (CommRing (boundedProductSubring Fam))

/-- Sup norm `‖(b_i)‖ = sup_i ‖b_i‖_i` on the bounded product `P = ∏^{bd}_i A_i`. -/
@[expose] def BoundedProduct.norm (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam) : ℝ :=
  sSup (Set.range fun i : ℕ ↦ Fam.memberNorm i (f.val i))

/-- Projection `P →+* A_i` onto the `i`-th member ring. -/
@[expose] def BoundedProduct.eval (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    BoundedProduct Fam →+* (Fam.member i).test.carrier :=
  (Pi.evalRingHom (fun j ↦ (Fam.member j).test.carrier) i).comp (boundedProductSubring Fam).subtype

section

private theorem boundedProduct_coordinate_le (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) (i : ℕ) :
    Fam.memberNorm i (BoundedProduct.eval Fam i f) ≤ BoundedProduct.norm Fam f := by
  obtain ⟨C, hC⟩ := f.property
  exact le_ciSup ⟨C, Set.forall_mem_range.mpr hC⟩ i

private theorem boundedProduct_norm_le (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam)
    (C : ℝ) (hC : ∀ i, Fam.memberNorm i (BoundedProduct.eval Fam i f) ≤ C) :
    BoundedProduct.norm Fam f ≤ C :=
  ciSup_le hC

private theorem boundedProduct_norm_nonneg (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam) :
    0 ≤ BoundedProduct.norm Fam f :=
  ((memberNorm_bounds Fam 0).1 _).trans (boundedProduct_coordinate_le Fam f 0)

private theorem boundedProduct_norm_zero (Fam : AdmissibleFamily M ρ) :
    BoundedProduct.norm Fam 0 = 0 := by
  refine le_antisymm (boundedProduct_norm_le Fam 0 0 fun i ↦ ?_) (boundedProduct_norm_nonneg Fam 0)
  rw [map_zero, ((memberNorm_bounds Fam i).2.2.2.2 0).mpr rfl]

private theorem boundedProduct_norm_neg (Fam : AdmissibleFamily M ρ) (f : BoundedProduct Fam) :
    BoundedProduct.norm Fam (-f) = BoundedProduct.norm Fam f := by
  refine iSup_congr fun i ↦ ?_
  show Fam.memberNorm i (BoundedProduct.eval Fam i (-f)) =
    Fam.memberNorm i (BoundedProduct.eval Fam i f)
  rw [map_neg]
  exact (memberNorm_bounds Fam i).2.2.2.1 _

private theorem boundedProduct_norm_add_le_max (Fam : AdmissibleFamily M ρ)
    (f g : BoundedProduct Fam) :
    BoundedProduct.norm Fam (f + g) ≤ max (BoundedProduct.norm Fam f) (BoundedProduct.norm Fam g) := by
  refine boundedProduct_norm_le Fam _ _ fun i ↦ ?_
  rw [map_add]
  exact ((memberNorm_bounds Fam i).2.1 _ _).trans
    (max_le_max (boundedProduct_coordinate_le Fam f i) (boundedProduct_coordinate_le Fam g i))

end

theorem boundedProduct_metric_axioms (Fam : AdmissibleFamily M ρ) :
    (∀ f : BoundedProduct Fam, BoundedProduct.norm Fam (f - f) = 0) ∧
    (∀ f g : BoundedProduct Fam,
      BoundedProduct.norm Fam (f - g) = BoundedProduct.norm Fam (g - f)) ∧
    (∀ f g h : BoundedProduct Fam,
      BoundedProduct.norm Fam (f - h) ≤
        BoundedProduct.norm Fam (f - g) + BoundedProduct.norm Fam (g - h)) ∧
    (∀ f g : BoundedProduct Fam, BoundedProduct.norm Fam (f - g) = 0 → f = g) := by
  refine ⟨fun f ↦ by rw [sub_self, boundedProduct_norm_zero], fun f g ↦ ?_, ?_, ?_⟩
  · rw [← neg_sub f g, boundedProduct_norm_neg]
  · intro f g h
    rw [← sub_add_sub_cancel f g h]
    exact (boundedProduct_norm_add_le_max Fam _ _).trans
      (max_le_add_of_nonneg (boundedProduct_norm_nonneg Fam _) (boundedProduct_norm_nonneg Fam _))
  · intro f g h
    apply sub_eq_zero.mp
    apply Subtype.ext
    funext i
    have hle := boundedProduct_coordinate_le Fam (f - g) i
    rw [h] at hle
    exact ((memberNorm_bounds Fam i).2.2.2.2 _).mp
      (le_antisymm hle ((memberNorm_bounds Fam i).1 _))

instance instMetricSpaceBoundedProduct (Fam : AdmissibleFamily M ρ) :
    MetricSpace (BoundedProduct Fam) where
  dist f g := BoundedProduct.norm Fam (f - g)
  dist_self := (boundedProduct_metric_axioms Fam).1
  dist_comm := (boundedProduct_metric_axioms Fam).2.1
  dist_triangle := (boundedProduct_metric_axioms Fam).2.2.1
  eq_of_dist_eq_zero := (boundedProduct_metric_axioms Fam).2.2.2 _ _

theorem boundedProduct_isUniformAddGroup (Fam : AdmissibleFamily M ρ) :
    IsUniformAddGroup (BoundedProduct Fam) := by
  refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun a b hab ↦ ?_⟩⟩
  rw [Prod.dist_eq, max_lt_iff] at hab
  show BoundedProduct.norm Fam ((a.1 - a.2) - (b.1 - b.2)) < ε
  have he : (a.1 - a.2) - (b.1 - b.2) = (a.1 - b.1) + -(a.2 - b.2) := by abel
  rw [he]
  refine (boundedProduct_norm_add_le_max Fam _ _).trans_lt ?_
  rw [boundedProduct_norm_neg, max_lt_iff]
  exact hab

section

@[instance_reducible] private def boundedProduct_normedRing (Fam : AdmissibleFamily M ρ) :
    NormedCommRing (BoundedProduct Fam) :=
  { instCommRingBoundedProduct Fam, instMetricSpaceBoundedProduct Fam with
    norm := BoundedProduct.norm Fam
    dist_eq x y := by
      show BoundedProduct.norm Fam (x - y) = BoundedProduct.norm Fam (-x + y)
      rw [add_comm, ← sub_eq_add_neg, ← neg_sub x y, boundedProduct_norm_neg]
    norm_mul_le x y := by
      refine boundedProduct_norm_le Fam _ _ fun i ↦ ?_
      rw [map_mul]
      obtain ⟨hn, _, hm, _, _⟩ := memberNorm_bounds Fam i
      exact (hm _ _).trans (mul_le_mul (boundedProduct_coordinate_le Fam x i)
        (boundedProduct_coordinate_le Fam y i) (hn _) (boundedProduct_norm_nonneg Fam x)) }

end

theorem boundedProduct_isTopologicalRing (Fam : AdmissibleFamily M ρ) :
    IsTopologicalRing (BoundedProduct Fam) := by
  let := boundedProduct_normedRing Fam
  exact NonUnitalSeminormedRing.toIsTopologicalRing

instance instIsUniformAddGroupBoundedProduct (Fam : AdmissibleFamily M ρ) :
    IsUniformAddGroup (BoundedProduct Fam) :=
  boundedProduct_isUniformAddGroup Fam

instance instIsTopologicalRingBoundedProduct (Fam : AdmissibleFamily M ρ) :
    IsTopologicalRing (BoundedProduct Fam) :=
  boundedProduct_isTopologicalRing Fam

theorem vanishingIdeal_axioms (Fam : AdmissibleFamily M ρ) :
    (Filter.Tendsto (fun i : ℕ ↦ Fam.memberNorm i ((0 : BoundedProduct Fam).val i))
      Filter.cofinite (nhds 0)) ∧
    (∀ f g : BoundedProduct Fam,
      Filter.Tendsto (fun i ↦ Fam.memberNorm i (f.val i)) Filter.cofinite (nhds 0) →
      Filter.Tendsto (fun i ↦ Fam.memberNorm i (g.val i)) Filter.cofinite (nhds 0) →
      Filter.Tendsto (fun i ↦ Fam.memberNorm i ((f + g).val i)) Filter.cofinite (nhds 0)) ∧
    (∀ c f : BoundedProduct Fam,
      Filter.Tendsto (fun i ↦ Fam.memberNorm i (f.val i)) Filter.cofinite (nhds 0) →
      Filter.Tendsto (fun i ↦ Fam.memberNorm i ((c * f).val i)) Filter.cofinite (nhds 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h (i : ℕ) : Fam.memberNorm i ((0 : BoundedProduct Fam).val i) = 0 :=
      ((memberNorm_bounds Fam i).2.2.2.2 0).mpr rfl
    simpa only [h] using (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.cofinite (α := ℕ)))
  · intro f g hf hg
    refine squeeze_zero (g := fun i ↦ max (Fam.memberNorm i (f.val i)) (Fam.memberNorm i (g.val i)))
      (fun i ↦ (memberNorm_bounds Fam i).1 _) (fun i ↦ ?_) ?_
    · exact (memberNorm_bounds Fam i).2.1 _ _
    · simpa only [max_self] using hf.max hg
  · intro c f hf
    refine squeeze_zero (g := fun i ↦ BoundedProduct.norm Fam c * Fam.memberNorm i (f.val i))
      (fun i ↦ (memberNorm_bounds Fam i).1 _) (fun i ↦ ?_) ?_
    · obtain ⟨hn, _, hm, _, _⟩ := memberNorm_bounds Fam i
      exact (hm _ _).trans (mul_le_mul_of_nonneg_right (boundedProduct_coordinate_le Fam c i) (hn _))
    · simpa only [mul_zero] using hf.const_mul (BoundedProduct.norm Fam c)

/-- Paper: Complete IV.1.3.1, p. 383. The vanishing ideal
`I = { (b_i) ∈ P : ‖b_i‖_i → 0 }` (limit taken along `Filter.cofinite`). -/
@[expose] def vanishingIdeal (Fam : AdmissibleFamily M ρ) : Ideal (BoundedProduct Fam) where
  carrier := { f | Filter.Tendsto (fun i ↦ Fam.memberNorm i (f.val i)) Filter.cofinite (nhds 0) }
  add_mem' hf hg := (vanishingIdeal_axioms Fam).2.1 _ _ hf hg
  zero_mem' := (vanishingIdeal_axioms Fam).1
  smul_mem' c _ hf := (vanishingIdeal_axioms Fam).2.2 c _ hf

theorem boundedProduct_u_mem (Fam : AdmissibleFamily M ρ) :
    ∃ C : ℝ, ∀ i : ℕ, Fam.memberNorm i ((Fam.member i).pt.coord 1) ≤ C := by
  obtain ⟨r, _, hr⟩ := Fam.cond_b 1
  exact ⟨r, hr⟩

/-- The sequence `u = (u_i) = (h(x_i))` inside the bounded product `P`. -/
@[expose] def BoundedProduct.u (Fam : AdmissibleFamily M ρ) : BoundedProduct Fam :=
  ⟨fun i ↦ (Fam.member i).pt.coord 1, boundedProduct_u_mem Fam⟩

theorem boundedProduct_constB_mem (Fam : AdmissibleFamily M ρ) (b : 𝓞 H) :
    ∃ C : ℝ, ∀ i : ℕ, Fam.memberNorm i ((Fam.member i).test.algebraMapB b) ≤ C := by
  refine ⟨1, fun i ↦ normalizedSpectralNorm_le _ _ _ _ _ zero_le_one fun x ↦ ?_⟩
  exact x.le_one_on_plus _ ((Fam.member i).test.map_mem_plus b)

/-- The diagonal base ring homomorphism `B = 𝓞_H →+* P`. -/
@[expose] def BoundedProduct.algebraMapB (Fam : AdmissibleFamily M ρ) :
    𝓞 H →+* BoundedProduct Fam where
  toFun b := ⟨fun i ↦ (Fam.member i).test.algebraMapB b, boundedProduct_constB_mem Fam b⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

/-- Quotient norm on `P / I`: `‖x̄‖ = inf { ‖g‖_P : mk g = x̄ }`. -/
@[expose] def quotientNorm (Fam : AdmissibleFamily M ρ)
    (x : BoundedProduct Fam ⧸ vanishingIdeal Fam) : ℝ :=
  sInf { r : ℝ | ∃ g : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) g = x ∧
    r = BoundedProduct.norm Fam g }

section

open Filter Topology

private theorem quotientNorm_bddBelow (Fam : AdmissibleFamily M ρ)
    (x : BoundedProduct Fam ⧸ vanishingIdeal Fam) :
    BddBelow {r : ℝ | ∃ g : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) g = x ∧
      r = BoundedProduct.norm Fam g} :=
  ⟨0, by rintro _ ⟨g, _, rfl⟩; exact boundedProduct_norm_nonneg Fam g⟩

private theorem quotientNorm_le_of_eventually_le (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ i in cofinite, Fam.memberNorm i (f.val i) ≤ C) :
    quotientNorm Fam (Ideal.Quotient.mk (vanishingIdeal Fam) f) ≤ C := by
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at hf
  obtain ⟨k, hk⟩ := hf
  let v : ∀ i : ℕ, (Fam.member i).test.carrier := fun i ↦ if k ≤ i then f.val i else 0
  have hv (i : ℕ) : Fam.memberNorm i (v i) ≤ C := by
    dsimp only [v]
    split
    · exact hk i (by assumption)
    · rw [((memberNorm_bounds Fam i).2.2.2.2 0).mpr rfl]
      exact hC
  let g : BoundedProduct Fam := ⟨v, ⟨C, hv⟩⟩
  have hg : Ideal.Quotient.mk (vanishingIdeal Fam) g =
      Ideal.Quotient.mk (vanishingIdeal Fam) f := by
    apply Ideal.Quotient.eq.mpr
    have hfg : ∀ᶠ i in cofinite, Fam.memberNorm i ((g - f).val i) = 0 := by
      rw [Nat.cofinite_eq_atTop]
      refine eventually_atTop.mpr ⟨k, fun i hi ↦ ?_⟩
      apply ((memberNorm_bounds Fam i).2.2.2.2 _).mpr
      show (if k ≤ i then f.val i else 0) - f.val i = 0
      rw [ite_eq_left hi, sub_self]
    exact tendsto_const_nhds.congr' (hfg.mono fun _ h ↦ h.symm)
  refine (csInf_le (quotientNorm_bddBelow Fam _) ⟨g, hg, rfl⟩).trans ?_
  exact boundedProduct_norm_le Fam g C hv

private theorem le_quotientNorm_of_eventually_ge (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) {C : ℝ}
    (hf : ∀ᶠ i in cofinite, C ≤ Fam.memberNorm i (f.val i)) :
    C ≤ quotientNorm Fam (Ideal.Quotient.mk (vanishingIdeal Fam) f) := by
  show C ≤ sInf {r : ℝ | ∃ g : BoundedProduct Fam,
    Ideal.Quotient.mk (vanishingIdeal Fam) g = Ideal.Quotient.mk (vanishingIdeal Fam) f ∧
    r = BoundedProduct.norm Fam g}
  refine le_csInf ⟨_, ⟨f, rfl, rfl⟩⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  apply le_of_forall_gt
  intro r hr
  have hr₀ := (boundedProduct_norm_nonneg Fam g).trans_lt hr
  have hfg : f - g ∈ vanishingIdeal Fam := Ideal.Quotient.eq.mp hg.symm
  have ht : Tendsto (fun i ↦ Fam.memberNorm i ((f - g).val i)) cofinite (𝓝 0) := hfg
  have he := ((tendsto_order.mp ht).2 r hr₀).and hf
  obtain ⟨i, hi, hci⟩ := he.exists
  have hsum : f = (f - g) + g := (sub_add_cancel f g).symm
  have hfi : Fam.memberNorm i (f.val i) ≤
      max (Fam.memberNorm i ((f - g).val i)) (Fam.memberNorm i (g.val i)) := by
    conv_lhs => rw [hsum]
    exact (memberNorm_bounds Fam i).2.1 _ _
  exact hci.trans_lt (hfi.trans_lt (max_lt hi ((boundedProduct_coordinate_le Fam g i).trans_lt hr)))

private theorem quotientNorm_eq_of_tendsto (Fam : AdmissibleFamily M ρ)
    (f : BoundedProduct Fam) {L : ℝ}
    (hf : Tendsto (fun i ↦ Fam.memberNorm i (f.val i)) cofinite (𝓝 L)) :
    quotientNorm Fam (Ideal.Quotient.mk (vanishingIdeal Fam) f) = L := by
  have hL : 0 ≤ L := ge_of_tendsto' hf fun i ↦ (memberNorm_bounds Fam i).1 _
  apply le_antisymm
  · refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    exact (quotientNorm_le_of_eventually_le Fam f (hL.trans hs.le)
      (((tendsto_order.mp hf).2 s hs).mono fun _ h ↦ h.le)).trans_lt hsr
  · refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨s, hrs, hs⟩ := exists_between hr
    exact hrs.trans_le (le_quotientNorm_of_eventually_ge Fam f
      (((tendsto_order.mp hf).1 s hs).mono fun _ h ↦ h.le))

private theorem familyBase_inverse (Fam : AdmissibleFamily M ρ) {b : 𝓞 H} (hb : b ≠ 0) :
    ∃ f : BoundedProduct Fam,
      Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.algebraMapB Fam b) *
        Ideal.Quotient.mk (vanishingIdeal Fam) f = 1 ∧
      quotientNorm Fam (Ideal.Quotient.mk (vanishingIdeal Fam) f) = 1 := by
  obtain ⟨hu, _, hn⟩ := Fam.cond_a b hb
  have hC : ∃ C : ℝ, ∀ i : ℕ, Fam.memberNorm i
      (Ring.inverse ((Fam.member i).test.algebraMapB b)) ≤ C := by
    have ht := (tendsto_order.mp hn).2 2 one_lt_two
    rw [Nat.cofinite_eq_atTop, eventually_atTop] at ht
    obtain ⟨N, hN⟩ := ht
    let s := Finset.range N
    let a := fun i ↦ Fam.memberNorm i (Ring.inverse ((Fam.member i).test.algebraMapB b))
    refine ⟨2 + ∑ i ∈ s, a i, fun i ↦ ?_⟩
    have hnonneg j : 0 ≤ a j := (memberNorm_bounds Fam j).1 _
    by_cases hi : i < N
    · exact (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_range.mpr hi)).trans
        (le_add_of_nonneg_left (by norm_num))
    · exact (hN i (le_of_not_gt hi)).le.trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hnonneg j))
  let f : BoundedProduct Fam :=
    ⟨fun i ↦ Ring.inverse ((Fam.member i).test.algebraMapB b), hC⟩
  refine ⟨f, ?_, quotientNorm_eq_of_tendsto Fam f hn⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (vanishingIdeal Fam))]
  apply Ideal.Quotient.eq.mpr
  have he : ∀ᶠ i in cofinite, Fam.memberNorm i ((BoundedProduct.algebraMapB Fam b * f - 1).val i) = 0 :=
    hu.mono fun i hi ↦ ((memberNorm_bounds Fam i).2.2.2.2 _).mpr (by
      show (Fam.member i).test.algebraMapB b * Ring.inverse ((Fam.member i).test.algebraMapB b) - 1 = 0
      rw [Ring.mul_inverse_cancel _ hi, sub_self])
  exact tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm)

end

section

open Filter Topology

private theorem memberNorm_nhds (Fam : AdmissibleFamily M ρ) (i : ℕ) :
    (nhds (0 : (Fam.member i).test.carrier)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {b | Fam.memberNorm i b < ε}) := by
  refine ⟨fun U ↦ ?_⟩
  exact (normalizedSpectralNorm_spec (Fam.member i).test ((Fam.member i).pt.coord 1)
    (Fam.isUnit_h i) ((Fam.member i).pt.isTopologicallyNilpotent 1)
    ρ Fam.hρ₀ Fam.hρ₁).2.2.2.2.2.2.2 U

private theorem boundedProduct_cauchySeq_coord (Fam : AdmissibleFamily M ρ)
    {x : ℕ → BoundedProduct Fam} (hx : CauchySeq x) (i : ℕ) :
    CauchySeq (fun n ↦ BoundedProduct.eval Fam i (x n)) := by
  let A := (Fam.member i).test.carrier
  have hb := (memberNorm_nhds Fam i).comap (fun x : A × A ↦ x.1 - x.2)
  rw [← uniformity_eq_comap_nhds_zero_swapped A] at hb
  refine hb.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  show Fam.memberNorm i (BoundedProduct.eval Fam i (x m) - BoundedProduct.eval Fam i (x n)) < ε
  rw [← map_sub]
  exact (boundedProduct_coordinate_le Fam (x m - x n) i).trans_lt (hN m hm n hn)

private theorem boundedProduct_cauchySeq_approx (Fam : AdmissibleFamily M ρ)
    {x : ℕ → BoundedProduct Fam} (hx : CauchySeq x)
    {y : ∀ i : ℕ, (Fam.member i).test.carrier}
    (hy : ∀ i, Tendsto (fun n ↦ BoundedProduct.eval Fam i (x n)) atTop (nhds (y i)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ i, Fam.memberNorm i (BoundedProduct.eval Fam i (x n) - y i) ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
  refine ⟨N, fun n hn i ↦ ?_⟩
  have hsub : Tendsto (fun m ↦ BoundedProduct.eval Fam i (x m) - y i) atTop (nhds 0) := by
    simpa only [sub_self] using (hy i).sub_const (y i)
  have hev := hsub.eventually ((memberNorm_nhds Fam i).mem_of_mem hε)
  obtain ⟨m, hmi, hmN⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hni : Fam.memberNorm i
      (BoundedProduct.eval Fam i (x n) - BoundedProduct.eval Fam i (x m)) < ε := by
    rw [← map_sub]
    exact (boundedProduct_coordinate_le Fam (x n - x m) i).trans_lt (hN n hn m hmN)
  rw [← sub_add_sub_cancel (BoundedProduct.eval Fam i (x n)) (BoundedProduct.eval Fam i (x m)) (y i)]
  exact ((memberNorm_bounds Fam i).2.1 _ _).trans (max_le hni.le hmi.le)

private theorem boundedProduct_completeSpace (Fam : AdmissibleFamily M ρ) :
    CompleteSpace (BoundedProduct Fam) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  choose y hy using fun i ↦ cauchySeq_tendsto_of_complete (boundedProduct_cauchySeq_coord Fam hx i)
  obtain ⟨N, hN⟩ := boundedProduct_cauchySeq_approx Fam hx hy 1 zero_lt_one
  have hbound : ∃ C : ℝ, ∀ i, Fam.memberNorm i (y i) ≤ C := by
    refine ⟨max 1 (BoundedProduct.norm Fam (x N)), fun i ↦ ?_⟩
    have h : y i = -(BoundedProduct.eval Fam i (x N) - y i) + BoundedProduct.eval Fam i (x N) := by
      abel
    conv_lhs => rw [h]
    refine ((memberNorm_bounds Fam i).2.1 _ _).trans (max_le_max ?_ (boundedProduct_coordinate_le Fam (x N) i))
    rw [(memberNorm_bounds Fam i).2.2.2.1]
    exact hN N le_rfl i
  let z : BoundedProduct Fam := ⟨y, hbound⟩
  refine ⟨z, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := boundedProduct_cauchySeq_approx Fam hx hy (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop K] with n hn
  show BoundedProduct.norm Fam (x n - z) < ε
  refine (boundedProduct_norm_le Fam _ _ fun i ↦ ?_).trans_lt (half_lt_self hε)
  rw [map_sub]
  exact hK n hn i

end
section

open Filter Topology

attribute [local instance] boundedProduct_normedRing boundedProduct_completeSpace

private theorem vanishingIdeal_isClosed (Fam : AdmissibleFamily M ρ) :
    IsClosed (vanishingIdeal Fam : Set (BoundedProduct Fam)) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  show Tendsto (fun i ↦ Fam.memberNorm i (f.val i)) cofinite (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  have ht : Tendsto (fun i ↦ Fam.memberNorm i (g.val i)) cofinite (𝓝 0) := hg
  filter_upwards [(tendsto_order.mp ht).2 (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((memberNorm_bounds Fam i).1 _)]
  have he : f = (f - g) + g := (sub_add_cancel f g).symm
  conv_lhs => rw [he]
  have hd : BoundedProduct.norm Fam (f - g) < ε / 2 := hfg
  exact (((memberNorm_bounds Fam i).2.1 _ _).trans_lt
    (max_lt ((boundedProduct_coordinate_le Fam (f - g) i).trans_lt hd) hi)).trans (half_lt_self hε)

attribute [local instance] vanishingIdeal_isClosed

private theorem quotientNorm_eq_norm (Fam : AdmissibleFamily M ρ)
    (x : BoundedProduct Fam ⧸ vanishingIdeal Fam) : quotientNorm Fam x = ‖x‖ := by
  apply eq_of_forall_le_iff
  intro r
  have hQ : r ≤ ‖x‖ ↔ ∀ y : BoundedProduct Fam,
      Ideal.Quotient.mk (vanishingIdeal Fam) y = x → r ≤ BoundedProduct.norm Fam y :=
    QuotientAddGroup.le_norm_iff (S := (vanishingIdeal Fam).toAddSubgroup)
  rw [hQ]
  constructor
  · intro hr y hy
    exact hr.trans (csInf_le (quotientNorm_bddBelow Fam x) ⟨y, hy, rfl⟩)
  · intro hr
    obtain ⟨x', hx'⟩ := Ideal.Quotient.mk_surjective x
    show r ≤ sInf {s : ℝ | ∃ g : BoundedProduct Fam, Ideal.Quotient.mk (vanishingIdeal Fam) g = x ∧
      s = BoundedProduct.norm Fam g}
    exact le_csInf ⟨_, ⟨x', hx', rfl⟩⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hr y hy)

private theorem quotient_norm_add_le_max (Fam : AdmissibleFamily M ρ)
    (x y : BoundedProduct Fam ⧸ vanishingIdeal Fam) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨a, ha, hna⟩ := (QuotientAddGroup.norm_lt_iff
    (S := (vanishingIdeal Fam).toAddSubgroup)).mp ((le_max_left _ _).trans_lt hr)
  obtain ⟨b, hb, hnb⟩ := (QuotientAddGroup.norm_lt_iff
    (S := (vanishingIdeal Fam).toAddSubgroup)).mp ((le_max_right _ _).trans_lt hr)
  have he : Ideal.Quotient.mk (vanishingIdeal Fam) (a + b) = x + y := by
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  rw [← he]
  exact (Ideal.Quotient.norm_mk_le _ _).trans_lt
    ((boundedProduct_norm_add_le_max Fam a b).trans_lt (max_lt hna hnb))

private theorem familyU_quotient_unit (Fam : AdmissibleFamily M ρ) :
    ∃ v : (BoundedProduct Fam ⧸ vanishingIdeal Fam)ˣ,
      ↑v = Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.u Fam) ∧
      ‖(↑v : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ ∧
      ‖(↑v⁻¹ : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ⁻¹ := by
  choose w hw using Fam.isUnit_h
  have hi (i : ℕ) : Fam.memberNorm i (↑(w i)⁻¹) ≤ ρ⁻¹ := by
    refine normalizedSpectralNorm_le _ _ _ _ _ (inv_nonneg.mpr Fam.hρ₀.le) fun x ↦ ?_
    have he : x.seminorm (↑(w i) : (Fam.member i).test.carrier) = ρ :=
      (congrArg x.seminorm (hw i)).trans x.normalized
    have h : ρ * x.seminorm (↑(w i)⁻¹) = 1 := by
      calc
        ρ * x.seminorm (↑(w i)⁻¹) = x.seminorm (↑(w i)) * x.seminorm (↑(w i)⁻¹) :=
          congrArg (fun r ↦ r * x.seminorm (↑(w i)⁻¹)) he.symm
        _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    simpa only [one_div] using (le_div_iff₀ Fam.hρ₀).mpr ((mul_comm _ _).trans h).le
  let z : BoundedProduct Fam := ⟨fun i ↦ ↑(w i)⁻¹, ⟨ρ⁻¹, hi⟩⟩
  have hz : BoundedProduct.u Fam * z = 1 := by
    apply Subtype.ext
    funext i
    show (Fam.member i).pt.coord 1 * (↑(w i)⁻¹ : (Fam.member i).test.carrier) = 1
    rw [← hw i, Units.mul_inv]
  let v : (BoundedProduct Fam)ˣ :=
    ⟨BoundedProduct.u Fam, z, hz, (mul_comm _ _).trans hz⟩
  refine ⟨Units.map (Ideal.Quotient.mk (vanishingIdeal Fam)).toMonoidHom v, rfl, ?_, ?_⟩
  · exact (Ideal.Quotient.norm_mk_le _ _).trans
      (boundedProduct_norm_le Fam _ ρ fun i ↦ normalizedSpectralNorm_le _ _ _ _ _ Fam.hρ₀.le
        fun x ↦ x.normalized.le)
  · exact (Ideal.Quotient.norm_mk_le _ _).trans (boundedProduct_norm_le Fam z _ hi)

private theorem familyBase_quotient (Fam : AdmissibleFamily M ρ) :
    ∃ BQ : H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam),
      (∀ b : 𝓞 H, BQ (algebraMap (𝓞 H) H b) =
        Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.algebraMapB Fam b)) ∧
      (∀ b : H, ‖BQ b‖ ≤ 1) ∧ ‖(1 : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ = 1 := by
  let φ := (Ideal.Quotient.mk (vanishingIdeal Fam)).comp (BoundedProduct.algebraMapB Fam)
  have hu (b : (𝓞 H)⁰) : IsUnit (φ b) := by
    obtain ⟨f, hf, _⟩ := familyBase_inverse Fam (nonZeroDivisors.ne_zero b.property)
    exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (vanishingIdeal Fam) f, hf⟩
  let BQ : H →+* _ := IsLocalization.lift hu
  have hB (b : 𝓞 H) : BQ (algebraMap (𝓞 H) H b) = φ b := IsLocalization.lift_eq hu b
  have hle (b : 𝓞 H) : ‖φ b‖ ≤ 1 :=
    (Ideal.Quotient.norm_mk_le _ _).trans (boundedProduct_norm_le Fam _ 1 fun i ↦
      normalizedSpectralNorm_le _ _ _ _ _ zero_le_one fun x ↦ x.le_one_on_plus _
        ((Fam.member i).test.map_mem_plus b))
  have hnorm1 : ‖(1 : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ = 1 := by
    rw [← map_one φ, ← quotientNorm_eq_norm]
    exact quotientNorm_eq_of_tendsto Fam _ (Fam.cond_a 1 one_ne_zero).2.1
  refine ⟨BQ, hB, fun b ↦ ?_, hnorm1⟩
  obtain ⟨⟨a, d⟩, hab⟩ := IsLocalization.surj (S := H) (𝓞 H)⁰ b
  obtain ⟨f, hdy, hny'⟩ := familyBase_inverse Fam (nonZeroDivisors.ne_zero d.property)
  let y := Ideal.Quotient.mk (vanishingIdeal Fam) f
  have hdy' : φ d * y = 1 := hdy
  have hny : ‖y‖ = 1 := (quotientNorm_eq_norm Fam y).symm.trans hny'
  have he : BQ b * φ d = φ a := by
    rw [← hB d, ← hB a, ← map_mul, hab]
  calc
    ‖BQ b‖ = ‖φ a * y‖ := by rw [← he, mul_assoc, hdy', mul_one]
    _ ≤ 1 := (norm_mul_le _ _).trans (by rw [hny, mul_one]; exact hle a)

end
section

open Filter Topology

attribute [local instance] boundedProduct_normedRing boundedProduct_completeSpace vanishingIdeal_isClosed

private theorem family_eval_exists (Fam : AdmissibleFamily M ρ)
    (j : H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam)) (hj : ∀ b, ‖j b‖ ≤ 1)
    (h1 : ‖(1 : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ = 1)
    (x : BoundedProduct Fam ⧸ vanishingIdeal Fam) (hx : ‖x‖ < 1) :
    ∃ E : PowerSeries H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam),
      (∀ b, E (PowerSeries.C b) = j b) ∧ E PowerSeries.X = x ∧ ∀ P, ‖E P‖ ≤ 1 := by
  let Q := BoundedProduct Fam ⧸ vanishingIdeal Fam
  let D : Subring Q :=
    { carrier := {a | ‖a‖ ≤ 1}
      one_mem' := h1.le
      zero_mem' := by simp only [Set.mem_ofPred_eq, norm_zero, zero_le_one]
      mul_mem' := fun ha hb ↦ (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)
      add_mem' := fun ha hb ↦ (quotient_norm_add_le_max Fam _ _).trans (max_le ha hb)
      neg_mem' := fun ha ↦ (norm_neg _).trans_le ha }
  have : CompleteSpace D := (isClosed_le continuous_norm continuous_const :
    IsClosed (D : Set Q)).completeSpace_coe
  have hDist (a : D) : dist a 0 = ‖(a : Q)‖ := dist_zero_right _
  let J (r : ℝ) (hr : 0 ≤ r) : Ideal D :=
    { carrier := {a | ‖(a : Q)‖ ≤ r}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, Subring.coe_zero, norm_zero] using hr
      add_mem' := fun ha hb ↦ (quotient_norm_add_le_max Fam _ _).trans (max_le ha hb)
      smul_mem' := fun a b hb ↦ (norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) a.property).trans hb) }
  have : IsLinearTopology D D := ⟨⟨fun U ↦ by
    constructor
    · intro hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨J (ε / 2) (half_pos hε).le, ?_, fun a ha ↦ hεU ?_⟩
      · refine Metric.mem_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun a ha ↦ ?_⟩
        rw [Metric.mem_ball, hDist] at ha
        exact ha.le
      · rw [Metric.mem_ball, hDist]
        exact (show ‖(a : Q)‖ ≤ ε / 2 from ha).trans_lt (half_lt_self hε)
    · rintro ⟨N, hN, hNU⟩
      exact mem_of_superset hN hNU⟩⟩
  let φ : H →+* D := j.codRestrict D hj
  let _ : UniformSpace H := ⊥
  have : DiscreteUniformity H := ⟨rfl⟩
  have hφ : Continuous φ := continuous_of_discreteTopology
  let a : D := ⟨x, hx.le⟩
  have ha : PowerSeries.HasEval a := by
    refine (PowerSeries.hasEval_def a).mpr ?_
    have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
    exact (IsInducing.subtypeVal.tendsto_nhds_iff).mpr
      (by simpa only [Function.comp_def, Subring.coe_pow, Subring.coe_zero] using
        (show Tendsto (fun n : ℕ ↦ (a : Q) ^ n) atTop (nhds (0 : Q)) from h))
  let E := PowerSeries.eval₂Hom hφ ha
  refine ⟨D.subtype.comp E, fun b ↦ ?_, ?_, fun P ↦ (E P).property⟩
  · exact congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hφ ha) _).trans
      (PowerSeries.eval₂_C _ _ _))
  · exact congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hφ ha) _).trans
      (PowerSeries.eval₂_X _ _))

private theorem unit_mul_zpow_norm (Fam : AdmissibleFamily M ρ)
    (v : (BoundedProduct Fam ⧸ vanishingIdeal Fam)ˣ)
    (h1 : ‖(1 : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ = 1)
    (hv : ‖(↑v : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ)
    (hvi : ‖(↑v⁻¹ : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ⁻¹)
    (n : ℤ) (a : BoundedProduct Fam ⧸ vanishingIdeal Fam) :
    ‖(↑(v ^ n) : BoundedProduct Fam ⧸ vanishingIdeal Fam) * a‖ = ρ ^ n * ‖a‖ := by
  have : NormOneClass (BoundedProduct Fam ⧸ vanishingIdeal Fam) := ⟨h1⟩
  have hbound (m : ℤ) : ‖(↑(v ^ m) : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ ^ m := by
    cases m with
    | ofNat k =>
      show ‖(↑(v ^ (k : ℤ)) : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ ^ (k : ℤ)
      rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hv _)
    | negSucc k =>
      show ‖(↑(v ^ (-(↑(k + 1) : ℤ))) : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤
        ρ ^ (-(↑(k + 1) : ℤ))
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val, ← inv_pow]
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hvi _)
  apply le_antisymm
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
  · have h := (norm_mul_le (↑(v ^ (-n))) (↑(v ^ n) * a)).trans
      (mul_le_mul_of_nonneg_right (hbound (-n)) (norm_nonneg _))
    have he : (↑(v ^ (-n)) : BoundedProduct Fam ⧸ vanishingIdeal Fam) * (↑(v ^ n) * a) = a := by
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
    rw [he, zpow_neg, ← div_eq_inv_mul] at h
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (zpow_pos Fam.hρ₀ n)).mp h)

private theorem family_map_zpow (Fam : AdmissibleFamily M ρ)
    (E : LaurentSeries H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam))
    (v : (BoundedProduct Fam ⧸ vanishingIdeal Fam)ˣ)
    (hx : E (HahnSeries.single 1 1) = ↑v) (n : ℤ) :
    E (HahnSeries.single n 1) = ↑(v ^ n) := by
  let x : (LaurentSeries H)ˣ := Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero)
  have hv : Units.map E.toMonoidHom x = v := Units.ext hx
  calc
    E (HahnSeries.single n 1) = E (↑(x ^ n) : LaurentSeries H) :=
      congrArg E ((RatFunc.single_zpow n).trans (Units.val_zpow_eq_zpow_val x n).symm)
    _ = ↑(v ^ n) := congrArg Units.val
      ((map_zpow (Units.map E.toMonoidHom) x n).trans (congrArg (fun z ↦ z ^ n) hv))

private theorem family_powerSeries_ext (Fam : AdmissibleFamily M ρ)
    (E F : PowerSeries H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam))
    (hC : ∀ b, E (PowerSeries.C b) = F (PowerSeries.C b))
    (hX : E PowerSeries.X = F PowerSeries.X) (hx : ‖E PowerSeries.X‖ ≤ ρ)
    (h1 : ‖(1 : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ = 1)
    (hE : ∀ p, ‖E p‖ ≤ 1) (hF : ∀ p, ‖F p‖ ≤ 1) : E = F := by
  have : NormOneClass (BoundedProduct Fam ⧸ vanishingIdeal Fam) := ⟨h1⟩
  have hp (p : Polynomial H) : E p = F p := by
    have he : E.comp Polynomial.coeToPowerSeries.ringHom = F.comp Polynomial.coeToPowerSeries.ringHom := by
      apply Polynomial.ringHom_ext
      · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C] using hC
      · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using hX
    exact DFunLike.congr_fun he p
  ext p
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_gt fun r hr ↦ ?_) (norm_nonneg _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr Fam.hρ₁
  obtain ⟨q, hq⟩ : (PowerSeries.X : PowerSeries H) ^ n ∣ p - (PowerSeries.trunc n p : PowerSeries H) := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ ?_
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hm, sub_self]
  let t := (PowerSeries.trunc n p : PowerSeries H)
  have he : E p - F p = E (p - t) - F (p - t) := by
    rw [map_sub, map_sub, hp]
    abel
  rw [he, hq, map_mul, map_mul, map_pow, map_pow, ← hX, sub_eq_add_neg]
  refine (quotient_norm_add_le_max Fam _ _).trans_lt (max_lt ?_ ?_)
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hE q))).trans_lt
      ((norm_pow_le _ _).trans_lt ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans_lt hn))
  · rw [norm_neg]
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hF q))).trans_lt
      ((norm_pow_le _ _).trans_lt ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans_lt hn))

private theorem family_laurentNorm (Fam : AdmissibleFamily M ρ)
    (v : (BoundedProduct Fam ⧸ vanishingIdeal Fam)ˣ)
    (h1 : ‖(1 : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ = 1)
    (hvn : ‖(↑v : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ)
    (hvi : ‖(↑v⁻¹ : BoundedProduct Fam ⧸ vanishingIdeal Fam)‖ ≤ ρ⁻¹)
    (e : PowerSeries H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam))
    (E : LaurentSeries H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam))
    (hen : ∀ p, ‖e p‖ ≤ 1) (hEx : E (HahnSeries.single 1 1) = ↑v)
    (he : ∀ p, E (HahnSeries.ofPowerSeries ℤ H p) = e p) (f : HorizontalField H) :
    quotientNorm Fam (E (HorizontalField.toLaurentSeries H f)) = horizontalNorm H ρ f := by
  let Q := BoundedProduct Fam ⧸ vanishingIdeal Fam
  let L := HorizontalField.toLaurentSeries H
  rw [quotientNorm_eq_norm, horizontalNorm]
  split
  · rename_i hf
    rw [hf, map_zero, map_zero, norm_zero]
  · rename_i hf
    let y := L f
    have hy : y ≠ 0 := fun hz ↦ hf (L.injective (hz.trans (map_zero L).symm))
    have hs : IsUnit y.powerSeriesPart := by
      refine PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_)
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, LaurentSeries.powerSeriesPart_coeff,
        Nat.cast_zero, add_zero, ← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hy
    obtain ⟨w, hw⟩ := hs
    have hunit : ‖e y.powerSeriesPart‖ = 1 := by
      have ht : (w : PowerSeries H) * ↑w⁻¹ = 1 := w.mul_inv
      rw [hw] at ht
      refine le_antisymm (hen _) ?_
      calc
        1 = ‖(1 : Q)‖ := h1.symm
        _ = ‖e y.powerSeriesPart * e (↑w⁻¹)‖ := by rw [← map_mul, ht, map_one]
        _ ≤ _ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hen _))
    have hpart : E (L f) = (↑(v ^ y.order) : Q) * e y.powerSeriesPart := by
      show E y = _
      conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart y, map_mul, family_map_zpow Fam E v hEx]
      exact congrArg (fun z : Q ↦ (↑(v ^ y.order) : Q) * z)
        (he y.powerSeriesPart)
    rw [hpart, unit_mul_zpow_norm Fam v h1 hvn hvi, hunit, mul_one]

end

/-- Paper: Complete IV.1.3.1, eq. (IV.1.3.1.2) (`iv:family`), p. 383. Existence and uniqueness of
the isometric ring embedding `H((h)) ↪ P / I` sending `h ↦ ū` and compatible with `B = 𝓞_H`
(isometric for `|h| = ρ` on `H((h))` and the quotient norm on `P / I`). -/
theorem existsUnique_familyBoundaryMap (Fam : AdmissibleFamily M ρ) :
    ∃! ι : HorizontalField H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam),
      ι (HorizontalField.ofPowerSeries H PowerSeries.X) =
        Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.u Fam) ∧
      (∀ b : 𝓞 H,
        ι (algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H b)) =
          Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.algebraMapB Fam b)) ∧
      (∀ f : HorizontalField H, quotientNorm Fam (ι f) = horizontalNorm H ρ f) := by
  let Q := BoundedProduct Fam ⧸ vanishingIdeal Fam
  let := boundedProduct_normedRing Fam
  have := boundedProduct_completeSpace Fam
  have := vanishingIdeal_isClosed Fam
  obtain ⟨v, hv, hvn, hvi⟩ := familyU_quotient_unit Fam
  obtain ⟨j, hj, hjn, h1⟩ := familyBase_quotient Fam
  obtain ⟨e, heC, heX, hen⟩ := family_eval_exists Fam j hjn h1 (v : Q) (hvn.trans_lt Fam.hρ₁)
  have hun : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries H), IsUnit (e y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, heX]
    exact v.isUnit.pow n
  let T := LaurentSeries H
  let E : T →+* Q := IsLocalization.lift hun
  let L := HorizontalField.toLaurentSeries H
  let ι : HorizontalField H →+* Q := E.comp L.toRingHom
  have he (p : PowerSeries H) : ι (HorizontalField.ofPowerSeries H p) = e p :=
    IsLocalization.lift_eq (S := T) hun p
  have hX : ι (HorizontalField.ofPowerSeries H PowerSeries.X) =
      Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.u Fam) := (he _).trans (heX.trans hv)
  have hB (b : 𝓞 H) : ι (algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H b)) =
      Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.algebraMapB Fam b) :=
    (he _).trans ((heC _).trans (hj b))
  have hEx : E (HahnSeries.single 1 1) = (v : Q) := by
    rw [← HahnSeries.ofPowerSeries_X]
    exact (IsLocalization.lift_eq (S := T) hun PowerSeries.X).trans heX
  have hiso (f : HorizontalField H) : quotientNorm Fam (ι f) = horizontalNorm H ρ f :=
    family_laurentNorm Fam v h1 hvn hvi e E hen hEx (IsLocalization.lift_eq (S := T) hun) f
  refine ⟨ι, ⟨hX, hB, hiso⟩, fun ψ ⟨hψX, hψB, hψn⟩ ↦ ?_⟩
  let J := ψ.comp (HorizontalField.ofPowerSeries H)
  have hJC : ∀ b : H, J (PowerSeries.C b) = e (PowerSeries.C b) := by
    have hs : J.comp PowerSeries.C = j := by
      apply IsLocalization.ringHom_ext (𝓞 H)⁰
      ext b
      exact (hψB b).trans (hj b).symm
    intro b
    exact (DFunLike.congr_fun hs b).trans (heC b).symm
  have hJX : J PowerSeries.X = e PowerSeries.X := hψX.trans (hv.symm.trans heX.symm)
  have hJn (p : PowerSeries H) : ‖J p‖ ≤ 1 := by
    rw [← quotientNorm_eq_norm, show J p = ψ (HorizontalField.ofPowerSeries H p) from rfl, hψn,
      ← hiso, quotientNorm_eq_norm, he]
    exact hen p
  have hJe := family_powerSeries_ext Fam J e hJC hJX (hJX.symm ▸ heX.symm ▸ hvn) h1 hJn hen
  have hcomp : ψ.comp L.symm.toRingHom = ι.comp L.symm.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : PowerSeries H))
    apply RingHom.ext
    intro p
    exact (DFunLike.congr_fun hJe p).trans (he p).symm
  apply RingHom.ext
  intro f
  have h := DFunLike.congr_fun hcomp (L f)
  have hf : L.symm.toRingHom (L f) = f := L.symm_apply_apply f
  rwa [RingHom.comp_apply, RingHom.comp_apply, hf] at h

/-- Paper: Complete IV.1.3.1, eq. (IV.1.3.1.2) (`iv:family`), p. 383. The isometric embedding
`H((h)) ↪ P / I` sending `h ↦ ū`. -/
def familyBoundaryMap (Fam : AdmissibleFamily M ρ) :
    HorizontalField H →+* (BoundedProduct Fam ⧸ vanishingIdeal Fam) :=
  (existsUnique_familyBoundaryMap Fam).exists.choose

/-- Characterization of `familyBoundaryMap`: it sends `h ↦ ū`, extends `𝓞_H → P / I`, is
isometric for `|h| = ρ`, and is injective. -/
theorem familyBoundaryMap_spec (Fam : AdmissibleFamily M ρ) :
    familyBoundaryMap Fam (HorizontalField.ofPowerSeries H PowerSeries.X) =
      Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.u Fam) ∧
    (∀ b : 𝓞 H,
      familyBoundaryMap Fam (algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H b)) =
        Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.algebraMapB Fam b)) ∧
    (∀ f : HorizontalField H,
      quotientNorm Fam (familyBoundaryMap Fam f) = horizontalNorm H ρ f) ∧
    Function.Injective (familyBoundaryMap Fam) := by
  have hs := (existsUnique_familyBoundaryMap Fam).exists.choose_spec
  have hn : ∀ f, quotientNorm Fam (familyBoundaryMap Fam f) = horizontalNorm H ρ f := hs.2.2
  refine ⟨hs.1, hs.2.1, hn, (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_⟩
  have hzero : horizontalNorm H ρ 0 = 0 := by simp only [horizontalNorm, ite_true]
  have hq : quotientNorm Fam (0 : BoundedProduct Fam ⧸ vanishingIdeal Fam) = 0 := by
    simpa only [map_zero, hzero] using hn 0
  have he := hn f
  rw [hf, hq] at he
  by_contra hne
  rw [horizontalNorm, ite_eq_right hne] at he
  exact zpow_ne_zero _ Fam.hρ₀.ne' he.symm

end BoundedProductAndFamilyRing

end FamilyRingConstruction

end Masullo.PartIV.Chapter1
