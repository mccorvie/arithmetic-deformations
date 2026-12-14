module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-! First Koszul homology in elementary form. An alternating array `c` gives the
boundary `m_i = ∑_l r_l c_{il}`. We prove two facts: weakly regular sequences have no
other relations, and on divided-power symbols over a ring of characteristic `p` the
commuting operators `f_i - τ_i` have vanishing first Koszul homology when the scalars `f_i` do. -/

public section
noncomputable section
namespace Masullo.Koszul
open RingTheory.Sequence
open scoped Pointwise

/-- Alternation of an upper-triangular array. -/
@[expose] def alt {M : Type*} [AddCommGroup M] {n : ℕ} (c : Fin n → Fin n → M) (i l : Fin n) : M :=
  if i < l then c i l else if l < i then -c l i else 0

theorem alt_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] {n : ℕ} (g : M →+ N)
    (c : Fin n → Fin n → M) (i l : Fin n) : g (alt c i l) = alt (fun a b ↦ g (c a b)) i l := by
  unfold alt
  split_ifs <;> simp only [map_neg, map_zero]

theorem alt_add {M : Type*} [AddCommGroup M] {n : ℕ}
    (c d : Fin n → Fin n → M) (i l : Fin n) : alt (c + d) i l = alt c i l + alt d i l := by
  unfold alt
  split_ifs <;> simp only [Pi.add_apply, neg_add, add_zero]

theorem alt_swap {M : Type*} [AddCommGroup M] {n : ℕ}
    (c : Fin n → Fin n → M) (i l : Fin n) : alt c l i = -alt c i l := by
  unfold alt
  rcases lt_trichotomy i l with h | rfl | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false]
  · simp only [lt_irrefl, ite_false, neg_zero]
  · simp only [h, not_lt_of_gt h, ite_true, ite_false, neg_neg]

/-- Double sums against an alternating array vanish for commuting operators. -/
theorem sum_sum_alt {M : Type*} [AddCommGroup M] {n : ℕ}
    (T : Fin n → M →+ M) (hT : ∀ i l x, T i (T l x) = T l (T i x))
    (c : Fin n → Fin n → M) :
    ∑ i, T i (∑ l, T l (alt c i l)) = 0 := by
  simp only [map_sum]
  rw [← Fintype.sum_prod_type' (fun i l ↦ T i (T l (alt c i l)))]
  refine Finset.sum_involution (fun x _ ↦ x.swap) (fun x _ ↦ ?_) (fun x _ hx ↦ ?_)
    (fun x _ ↦ Finset.mem_univ _) (fun x _ ↦ Prod.swap_swap x)
  · simp only [Prod.fst_swap, Prod.snd_swap]
    rw [alt_swap, map_neg, map_neg, hT, neg_add_cancel]
  · intro hs
    apply hx
    have h1 : x.1 = x.2 := congrArg Prod.fst hs |>.symm
    simp only [alt, h1, lt_irrefl, ite_false, map_zero]


private theorem alt_succ_succ {M : Type*} [AddCommGroup M] {n : ℕ} (c : Fin (n+1) → Fin (n+1) → M)
    (i l : Fin n) : alt c i.succ l.succ = alt (fun a b ↦ c a.succ b.succ) i l := by
  simp only [alt, Fin.succ_lt_succ_iff]

private theorem alt_zero_succ {M : Type*} [AddCommGroup M] {n : ℕ} (c : Fin (n+1) → Fin (n+1) → M)
    (l : Fin n) : alt c 0 l.succ = c 0 l.succ := by
  simp only [alt, Fin.succ_pos, ite_true]

private theorem alt_succ_zero {M : Type*} [AddCommGroup M] {n : ℕ} (c : Fin (n+1) → Fin (n+1) → M)
    (i : Fin n) : alt c i.succ 0 = -c 0 i.succ := by
  simp only [alt, Fin.succ_pos, ite_true, Fin.not_lt_zero, ite_false]

private theorem alt_zero_zero {M : Type*} [AddCommGroup M] {n : ℕ} (c : Fin (n+1) → Fin (n+1) → M) :
    alt c 0 0 = 0 := by
  simp only [alt, lt_irrefl, ite_false]

/-- First Koszul homology vanishes for a weakly regular sequence. -/
theorem koszul_h1 {R : Type*} [CommRing R] : ∀ {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (r : Fin n → R), IsWeaklyRegular M (List.ofFn r) → ∀ m : Fin n → M,
    ∑ i, r i • m i = 0 → ∃ c : Fin n → Fin n → M, ∀ i, m i = ∑ l, r l • alt c i l
  | 0, _, _, _, _, _, _, _ => ⟨fun _ _ ↦ 0, fun i ↦ i.elim0⟩
  | n+1, M, _, _, r, hr, m, hm => by
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff] at hr
    obtain ⟨hreg, hrest⟩ := hr
    let N := r 0 • (⊤ : Submodule R M)
    have hq : ∑ i : Fin n, r i.succ • N.mkQ (m i.succ) = 0 := by
      rw [Fin.sum_univ_succ] at hm
      have h0 : N.mkQ (r 0 • m 0) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
      have := congrArg N.mkQ hm
      rw [map_add, h0, zero_add, map_sum, map_zero] at this
      simpa only [map_smul] using this
    obtain ⟨c', hc'⟩ := koszul_h1 (fun i ↦ r i.succ) hrest _ hq
    choose c'' hc'' using fun a b ↦ N.mkQ_surjective (c' a b)
    have hdiff (i : Fin n) : ∃ t, m i.succ - ∑ l, r l.succ • alt c'' i l = r 0 • t := by
      have hmem : m i.succ - ∑ l, r l.succ • alt c'' i l ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
        simp only [map_smul]
        rw [show (fun l ↦ r l.succ • N.mkQ (alt c'' i l)) =
            fun l ↦ r l.succ • alt c' i l by
          funext l
          rw [show N.mkQ (alt c'' i l) = alt (fun a b ↦ N.mkQ (c'' a b)) i l from
            alt_map N.mkQ.toAddMonoidHom c'' i l]
          simp only [hc'']]
        rw [← hc', sub_self]
      obtain ⟨t, _, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
      exact ⟨t, ht.symm⟩
    choose t ht using hdiff
    have hmi (i : Fin n) : m i.succ = ∑ l, r l.succ • alt c'' i l + r 0 • t i :=
      eq_add_of_sub_eq' (ht i)
    have hm0 : m 0 = -∑ i, r i.succ • t i := by
      apply hreg
      have hzero := sum_sum_alt (fun i ↦ DistribSMul.toAddMonoidHom M (r i.succ))
        (fun i l x ↦ smul_comm _ _ x) c''
      simp only [DistribSMul.toAddMonoidHom_apply] at hzero
      rw [Fin.sum_univ_succ] at hm
      simp only [hmi, smul_add, Finset.sum_add_distrib, hzero, zero_add] at hm
      simp only [smul_neg]
      rw [eq_neg_iff_add_eq_zero, ← hm, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    let c : Fin (n+1) → Fin (n+1) → M :=
      Fin.cases (Fin.cases 0 (fun l ↦ -t l)) (fun i ↦ Fin.cases 0 (fun l ↦ c'' i l))
    refine ⟨c, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [Fin.sum_univ_succ, alt_zero_zero, smul_zero, zero_add, hm0, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [alt_zero_succ]
      simp only [c, Fin.cases_zero, Fin.cases_succ, smul_neg]
    · rw [Fin.sum_univ_succ, alt_succ_zero, hmi, add_comm]
      congr 1
      · simp only [c, Fin.cases_zero, Fin.cases_succ, neg_neg]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [alt_succ_succ]
        rfl


section Graded
variable {k : Type*} [CommRing k] {e : ℕ}

/-- Raising operator `z_i · z^[ν] = (ν_i+1) z^[ν+ε_i]` on divided-power symbols. -/
@[expose] noncomputable def tau (i : Fin e) : ((Fin e → ℕ) →₀ k) →ₗ[k] ((Fin e → ℕ) →₀ k) :=
  Finsupp.linearCombination k fun ν ↦
    Finsupp.single (Function.update ν i (ν i + 1)) ((ν i + 1 : ℕ) : k)

theorem tau_single (i : Fin e) (ν : Fin e → ℕ) (a : k) :
    tau i (Finsupp.single ν a) =
      Finsupp.single (Function.update ν i (ν i + 1)) (a * ((ν i + 1 : ℕ) : k)) := by
  rw [tau, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

theorem tau_comm (i l : Fin e) (x : (Fin e → ℕ) →₀ k) : tau i (tau l x) = tau l (tau i x) := by
  by_cases hil : i = l
  · rw [hil]
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single ν a =>
    simp only [tau_single, Function.update_of_ne hil, Function.update_of_ne (Ne.symm hil),
      Function.update_comm hil, mul_right_comm a]

/-- The reduced relation operator `f̄_i − τ_i`. -/
@[expose] noncomputable def bbar (f : Fin e → k) (i : Fin e) :
    ((Fin e → ℕ) →₀ k) →ₗ[k] ((Fin e → ℕ) →₀ k) :=
  f i • LinearMap.id - tau i

theorem bbar_apply (f : Fin e → k) (i : Fin e) (x : (Fin e → ℕ) →₀ k) :
    bbar f i x = f i • x - tau i x := rfl

theorem bbar_comm (f : Fin e → k) (i l : Fin e) (x : (Fin e → ℕ) →₀ k) :
    bbar f i (bbar f l x) = bbar f l (bbar f i x) := by
  simp only [bbar_apply, map_sub, map_smul, smul_sub, tau_comm i l]
  rw [smul_comm (f i) (f l)]
  abel

/-- Sum of residues of the digits. -/
private def dig (p : ℕ) (ν : Fin e → ℕ) : ℕ := ∑ i, ν i % p

private theorem dig_le (p : ℕ) (hp : 0 < p) (ν : Fin e → ℕ) : dig p ν ≤ e * p := by
  calc dig p ν ≤ ∑ _i : Fin e, p := Finset.sum_le_sum fun i _ ↦ (Nat.mod_lt _ hp).le
    _ = e * p := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem succ_mod_of_ne {p a : ℕ} (hp : 1 < p) (h : (a + 1) % p ≠ 0) :
    (a + 1) % p = a % p + 1 := by
  have hlt := Nat.mod_lt a (by omega : 0 < p)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
  rcases Nat.lt_or_ge (a % p + 1) p with h' | h'
  · exact Nat.mod_eq_of_lt h'
  · exfalso
    apply h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp, show a % p + 1 = p by omega, Nat.mod_self]

private theorem dig_update (p : ℕ) (hp : 1 < p) (ν : Fin e → ℕ) (i : Fin e) (h : (ν i + 1) % p ≠ 0) :
    dig p (Function.update ν i (ν i + 1)) = dig p ν + 1 := by
  unfold dig
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Function.update_self, succ_mod_of_ne hp h]
  have : ∑ l ∈ Finset.univ.erase i, Function.update ν i (ν i + 1) l % p =
      ∑ l ∈ Finset.univ.erase i, ν l % p :=
    Finset.sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [this]
  ring

private theorem tau_vanish (p : ℕ) (hp : 1 < p) (hpk : (p : k) = 0) (i : Fin e) (j : ℕ)
    (y : (Fin e → ℕ) →₀ k) (hy : ∀ ν, y ν ≠ 0 → j ≤ dig p ν) (μ : Fin e → ℕ)
    (hμ : dig p μ ≤ j) : tau i y μ = 0 := by
  rw [tau, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs with heq
  · by_cases hdiv : (ν i + 1) % p = 0
    · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hdiv
      rw [hc, Nat.cast_mul, hpk, zero_mul, mul_zero]
    · exfalso
      have h1 := hy ν (Finsupp.mem_support_iff.mp hν)
      have h2 := dig_update p hp ν i hdiv
      rw [heq] at h2
      omega
  · rw [mul_zero]


theorem alt_zero {M : Type*} [AddCommGroup M] {n : ℕ} (i l : Fin n) :
    alt (0 : Fin n → Fin n → M) i l = 0 := by
  unfold alt
  split_ifs <;> simp only [Pi.zero_apply, neg_zero]

private theorem graded_step (p : ℕ) (hp : 1 < p) (hpk : (p : k) = 0) (f : Fin e → k)
    (hf : ∀ a : Fin e → k, ∑ i, f i * a i = 0 → ∃ c : Fin e → Fin e → k,
      ∀ i, a i = ∑ l, f l * alt c i l)
    (j : ℕ) (y : Fin e → ((Fin e → ℕ) →₀ k)) (hy : ∀ i ν, y i ν ≠ 0 → j ≤ dig p ν)
    (hcyc : ∑ i, bbar f i (y i) = 0) :
    ∃ C : Fin e → Fin e → ((Fin e → ℕ) →₀ k),
      (∀ i ν, (y i - ∑ l, bbar f l (alt C i l)) ν ≠ 0 → j + 1 ≤ dig p ν) := by
  have hloc (μ : Fin e → ℕ) : ∃ c : Fin e → Fin e → k,
      (dig p μ = j → ∀ i, y i μ = ∑ l, f l * alt c i l) ∧ ((∀ i, y i μ = 0) → c = 0) := by
    by_cases hz : ∀ i, y i μ = 0
    · refine ⟨0, fun _ i ↦ ?_, fun _ ↦ rfl⟩
      rw [hz i]
      simp only [alt_zero, mul_zero, Finset.sum_const_zero]
    by_cases hd : dig p μ = j
    · have hsum : ∑ i, f i * y i μ = 0 := by
        have h0 := congrArg (fun x : (Fin e → ℕ) →₀ k ↦ x μ) hcyc
        simp only [Finset.sum_apply', bbar_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply,
          tau_vanish p hp hpk _ j _ (hy _) μ hd.le, sub_zero] at h0
        exact h0
      obtain ⟨c, hc⟩ := hf _ hsum
      exact ⟨c, fun _ ↦ hc, fun h ↦ absurd h hz⟩
    · exact ⟨0, fun h ↦ absurd h hd, fun _ ↦ rfl⟩
  choose c hc hc0 using hloc
  let S : Finset (Fin e → ℕ) := Finset.univ.biUnion fun i ↦ (y i).support
  let g : Fin e → Fin e → (Fin e → ℕ) → k := fun a b μ ↦ if dig p μ = j then c μ a b else 0
  have hgS (a b : Fin e) (μ : Fin e → ℕ) (hμ : g a b μ ≠ 0) : μ ∈ S := by
    by_contra hS
    apply hμ
    have hz : ∀ i, y i μ = 0 := fun i ↦ by
      by_contra hne
      exact hS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
    simp only [g, hc0 μ hz, Pi.zero_apply, ite_self]
  let C : Fin e → Fin e → ((Fin e → ℕ) →₀ k) := fun a b ↦ Finsupp.onFinset S (g a b) (hgS a b)
  have hCapp (i l : Fin e) (μ : Fin e → ℕ) :
      alt C i l μ = if dig p μ = j then alt (c μ) i l else 0 := by
    have := alt_map (Finsupp.applyAddHom μ) C i l
    simp only [Finsupp.applyAddHom_apply] at this
    rw [this]
    simp only [C, Finsupp.onFinset_apply, g]
    split_ifs
    · rfl
    · exact alt_zero i l
  have hCsupp (i l : Fin e) (ν : Fin e → ℕ) (hν : alt C i l ν ≠ 0) : j ≤ dig p ν := by
    rw [hCapp] at hν
    split_ifs at hν with h
    · exact h.ge
    · exact absurd rfl hν
  refine ⟨C, fun i ν hν ↦ ?_⟩
  by_contra hlt
  apply hν
  have hle : dig p ν ≤ j := by omega
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finset.sum_apply', bbar_apply, Finsupp.smul_apply,
    smul_eq_mul, tau_vanish p hp hpk _ j _ (hCsupp i _) ν hle, sub_zero, hCapp]
  rcases hle.lt_or_eq with hlt' | heq
  · have hy0 : y i ν = 0 := by
      by_contra hne
      exact absurd (hy i ν hne) (by omega)
    simp only [hlt'.ne, ite_false, mul_zero, Finset.sum_const_zero, hy0, sub_zero]
  · simp only [heq, ite_true]
    rw [← hc ν heq i, sub_self]


theorem graded_h1 (p : ℕ) (hp : 1 < p) (hpk : (p : k) = 0) (f : Fin e → k)
    (hf : ∀ a : Fin e → k, ∑ i, f i * a i = 0 → ∃ c : Fin e → Fin e → k,
      ∀ i, a i = ∑ l, f l * alt c i l)
    (y : Fin e → ((Fin e → ℕ) →₀ k)) (hcyc : ∑ i, bbar f i (y i) = 0) :
    ∃ C : Fin e → Fin e → ((Fin e → ℕ) →₀ k), ∀ i, y i = ∑ l, bbar f l (alt C i l) := by
  have aux : ∀ t j, j + t = e * p + 1 → ∀ y : Fin e → ((Fin e → ℕ) →₀ k),
      (∀ i ν, y i ν ≠ 0 → j ≤ dig p ν) → ∑ i, bbar f i (y i) = 0 →
      ∃ C : Fin e → Fin e → ((Fin e → ℕ) →₀ k), ∀ i, y i = ∑ l, bbar f l (alt C i l) := by
    intro t
    induction t with
    | zero =>
      intro j hj y hy _
      refine ⟨0, fun i ↦ ?_⟩
      simp only [alt_zero, map_zero, Finset.sum_const_zero]
      ext ν
      by_contra hne
      have := hy i ν hne
      have := dig_le p (by omega) ν
      omega
    | succ t ih =>
      intro j hj y hy hcyc
      obtain ⟨C, hC⟩ := graded_step p hp hpk f hf j y hy hcyc
      have hzero := sum_sum_alt (fun i ↦ (bbar f i).toAddMonoidHom)
        (fun i l x ↦ bbar_comm f i l x) C
      simp only [LinearMap.toAddMonoidHom_coe] at hzero
      obtain ⟨C', hC'⟩ := ih (j + 1) (by omega) (fun i ↦ y i - ∑ l, bbar f l (alt C i l)) hC
        (by simp only [map_sub, Finset.sum_sub_distrib, hcyc, hzero, sub_zero])
      refine ⟨C + C', fun i ↦ ?_⟩
      simp only [alt_add, map_add, Finset.sum_add_distrib, ← hC' i]
      abel
  exact aux (e * p + 1) 0 (by omega) y (fun _ _ _ ↦ Nat.zero_le _) hcyc

end Graded

end Masullo.Koszul
