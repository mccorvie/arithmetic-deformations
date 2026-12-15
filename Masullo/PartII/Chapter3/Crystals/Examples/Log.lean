module

public import Masullo.GeneralBases.Sec2b

/-! The finite divided-power logarithm on a GB thickening. -/
noncomputable section
namespace Masullo.ADIV.Torus
open Finset Crystalline
open scoped Pointwise

section
variable {B : Type*} [CommRing B] {I : Ideal B} (γ : DividedPowers I) {N : ℕ}

private def c (B : Type*) [CommRing B] (j : ℕ) : B := (-1 : B) ^ j * j.factorial

private theorem c_next (j : ℕ) : c B (j+1) = -(j+1 : B) * c B j := by
  simp only [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  ring

private theorem kill (hN : (pdSystem γ).level N = ⊥) {n : ℕ} (hn : N ≤ n)
    {x : B} (hx : x ∈ γ.pdFiltration n) : c B n * x = 0 := by
  have h : (n.factorial : B) * x ∈ (pdSystem γ).level n :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hx, rfl⟩
  have hz := (pdSystem γ).anti hn h
  rw [hN, Submodule.mem_bot] at hz
  rw [c, mul_assoc, hz, mul_zero]

private def partialLog (N : ℕ) (x : B) : B :=
  ∑ i ∈ range N, c B i * γ.dpow (i+1) x

private theorem stable (hN : (pdSystem γ).level N = ⊥) {M : ℕ} (hle : N ≤ M)
    {x : B} (hx : x ∈ I) : partialLog γ N x = partialLog γ M x :=
  sum_subset (range_mono hle) fun i _ hi =>
    kill γ hN (le_of_not_gt (mt mem_range.mpr hi)) (γ.dpow_mem_pdFiltration_of_le i.le_succ hx)

-- Multiplication by x raises divided degree by one. This gives the shifted sum
-- for each coefficient after expanding log(1+x+(1+x)y).
private theorem shift (hN : (pdSystem γ).level N = ⊥) {x : B} (hx : x ∈ I) (j : ℕ) :
    (1+x) ^ (j+1) * (∑ i ∈ range N, c B (i+j) * γ.dpow i x) = c B j := by
  let S (j : ℕ) := ∑ i ∈ range N, c B (i+j) * γ.dpow i x
  have hexp (j : ℕ) : S j = c B j + ∑ i ∈ range N, c B (i+j+1) * γ.dpow (i+1) x := by
    have hlast : c B (N+j) * γ.dpow N x = 0 := by
      have h : (N.factorial : B) * γ.dpow N x ∈ (pdSystem γ).level N :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨_, γ.dpow_mem_pdFiltration hx, rfl⟩
      rw [hN, Submodule.mem_bot] at h
      obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right N j)
      rw [c, hd, Nat.cast_mul, mul_assoc, mul_comm (N.factorial : B), mul_assoc _ _ (γ.dpow N x),
        h, mul_zero, mul_zero]
    have h := sum_range_succ' (fun i => c B (i+j) * γ.dpow i x) N
    rw [sum_range_succ, hlast, add_zero, zero_add, γ.dpow_zero hx, mul_one, add_comm] at h
    simpa only [S, Nat.succ_add] using h
  have haux (j : ℕ) :
      (1+x) * S j = c B j +
        ∑ i ∈ range N, (c B (i+j+1) + (i+1 : B) * c B (i+j)) * γ.dpow (i+1) x := by
    rw [add_mul, one_mul]
    conv_lhs => lhs; rw [hexp]
    rw [add_assoc]
    apply congrArg (c B j + ·)
    simp only [S, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hm : x * γ.dpow i x = (i+1 : B) * γ.dpow (i+1) x := by
      simpa only [γ.dpow_one hx, Nat.one_add i, Nat.choose_one_right, Nat.cast_succ]
        using γ.mul_dpow (m := 1) (n := i) hx
    rw [mul_left_comm x, hm]
    ring
  change (1+x) ^ (j+1) * S j = _
  induction j with
  | zero =>
    rw [pow_one, haux, sum_eq_zero, add_zero]
    intro i _
    rw [add_zero, c_next, neg_mul, neg_add_cancel, zero_mul]
  | succ j ih =>
    have h : (1+x) * S (j+1) = -(j+1 : B) * S j := by
      rw [haux, hexp j, mul_add, c_next (B := B) j, mul_sum]
      rw [add_right_inj]
      refine sum_congr rfl fun i _ => ?_
      rw [c_next (B := B) (i+(j+1)), ← Nat.add_assoc]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [pow_succ, mul_assoc, h, mul_left_comm, ih, c_next]

private theorem triangle (N : ℕ) (f : ℕ → ℕ → B) :
    ∑ n ∈ range N, ∑ i ∈ range (n+1), f i (n-i) =
      ∑ j ∈ range N, ∑ i ∈ range (N-j), f i j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => ∑ i ∈ range (n+1-j), f i j),
      show n+1-n = 1 by omega, sum_range_one,
      ← sum_range_reflect (fun i => f i (n-i)) (n+1),
      sum_range_succ (fun i => f (n+1-1-i) (n-(n+1-1-i))),
      Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, ← add_assoc, add_left_inj,
      ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h : j < n := mem_range.mp hj
    rw [show n + 1 - j = n - j + 1 by omega, sum_range_succ]
    rw [show n - (n-j) = j by omega]

private theorem expand (hN : (pdSystem γ).level N = ⊥) {x y : B} (hx : x ∈ I) (hy : y ∈ I) :
    partialLog γ N (x + (1+x)*y) = partialLog γ N x + partialLog γ N y := by
  let f (i j : ℕ) := c B (i+j) * (γ.dpow i x * γ.dpow (j+1) ((1+x)*y))
  have hy' := I.mul_mem_left (1+x) hy
  have hd (n : ℕ) : c B n * γ.dpow (n+1) (x + (1+x)*y) =
      c B n * γ.dpow (n+1) x + ∑ i ∈ range (n+1), f i (n-i) := by
    rw [γ.dpow_add' hx hy', sum_range_succ, Nat.sub_self, γ.dpow_zero hy', mul_one,
      add_comm, mul_add, mul_sum, add_right_inj]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    simp only [f, Nat.add_sub_of_le (show i ≤ n by omega), show n+1-i = n-i+1 by omega]
  simp only [partialLog, hd, sum_add_distrib, triangle N f, add_right_inj]
  refine sum_congr rfl fun j _ => ?_
  have hz : ∑ i ∈ range (N-j), f i j = ∑ i ∈ range N, f i j := by
    refine sum_subset (range_mono (Nat.sub_le N j)) fun i _ hi => ?_
    rw [mem_range] at hi
    exact kill γ hN (by omega : N ≤ i+j) (γ.pdFiltration_mul_le i j
      (Ideal.mul_mem_mul (γ.dpow_mem_pdFiltration hx) (γ.dpow_mem_pdFiltration_of_le j.le_succ hy')))
  rw [hz, ← shift γ hN hx j, mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [f]
  rw [γ.dpow_mul hy]
  ring

end

section
universe u
variable {R : DividedPowerRing.{u}} {S : CrisBase R}

private theorem cut (T : Cris S) : ∃ n : ℕ+, (pdSystem T.B.dividedPowers).level n.val = ⊥ := by
  obtain ⟨m,n,h⟩ := T.bounded
  exact ⟨max m n, factorial_smul_pdFiltration_eq_bot _ m.pos n.pos h⟩

/-- Paper: Complete Example II.3.4.2.4, p. 185. The divided-power logarithm of 1+x
evaluated at any sufficiently large truncation. -/
public def pdLog (T : Cris S) : T.B → T.B :=
  partialLog T.B.dividedPowers (cut T).choose.val

/-- The logarithm takes products of principal units to sums. -/
public theorem pdLog_add (T : Cris S) {x y : T.B} (hx : x ∈ T.B.ideal) (hy : y ∈ T.B.ideal) :
    pdLog T (x + (1+x)*y) = pdLog T x + pdLog T y :=
  expand _ (cut T).choose_spec hx hy

/-- The logarithm commutes with morphisms of thickenings. -/
public theorem pdLog_map {T U : Cris S} (f : T ⟶ U) {x : T.B} (hx : x ∈ T.B.ideal) :
    f.hom (pdLog T x) = pdLog U (f.hom x) := by
  have hy : f.hom x ∈ U.B.ideal := f.pd.ideal_comp (Ideal.mem_map_of_mem _ hx)
  unfold pdLog
  rw [stable _ (cut T).choose_spec (le_max_left _ (cut U).choose.val) hx,
    stable _ (cut U).choose_spec (le_max_right (cut T).choose.val _) hy]
  change f.hom.toRingHom _ = _
  simp only [partialLog, c, map_sum, map_mul, map_pow, map_natCast, map_neg, map_one,
    f.pd.map_dpow hx]
  rfl

/-- On a square-zero PD neighbourhood the logarithm has only its linear term. -/
public theorem pdLog_linear (T : Cris S) {x : T.B} (hx : x ∈ T.B.ideal)
    (h : ∀ k : ℕ, T.B.dividedPowers.dpow (k+2) x = 0) : pdLog T x = x := by
  unfold pdLog partialLog
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (cut T).choose.pos)]
  · rw [c, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul, T.B.dividedPowers.dpow_one hx]
  · intro i _ hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [h k, mul_zero]

end

end Masullo.ADIV.Torus
