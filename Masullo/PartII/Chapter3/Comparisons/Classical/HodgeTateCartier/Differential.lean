module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Coefficients of exterior forms
on the root algebra, in increasing wedge order. The empty set indexes
functions. The sign computation uses cancellation in pairs even at 2. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

universe u

section Signs

variable {W : Type u} [LinearOrder W] (Z : Type u) [CommRing Z]

/-- Sign for moving the differential of coordinate `i` to its ordered position. -/
@[expose] def wedgeSign (s : Finset W) (i : W) : Z :=
  (-1 : Z) ^ (s.filter (· < i)).card

private theorem sign_sq (s : Finset W) (i : W) :
    wedgeSign Z s i * wedgeSign Z s i = 1 := by
  rw [wedgeSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem sign_insert {s : Finset W} {i : W} (hi : i ∉ s) (j : W) :
    wedgeSign Z (insert i s) j = if i < j then -wedgeSign Z s j else wedgeSign Z s j := by
  unfold wedgeSign
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1), pow_succ,
      mul_neg_one]
  · rfl

private theorem sign_erase {s : Finset W} {i : W} (hi : i ∈ s) (j : W) :
    wedgeSign Z (s.erase i) j = if i < j then -wedgeSign Z s j else wedgeSign Z s j := by
  have e := sign_insert Z (Finset.notMem_erase i s) j
  rw [Finset.insert_erase hi] at e
  rw [e]
  split <;> simp only [neg_neg]

private theorem sign_swap {s : Finset W} {i j : W} (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) :
    wedgeSign Z s i * wedgeSign Z (s.erase i) j =
      -(wedgeSign Z s j * wedgeSign Z (s.erase j) i) := by
  rw [sign_erase Z hi, sign_erase Z hj]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_neg, neg_neg, mul_comm]
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_neg, mul_comm]

private theorem sign_cross {s : Finset W} {i j : W} (hi : i ∉ s) (hj : j ∈ s) :
    wedgeSign Z s j * wedgeSign Z (s.erase j) i =
      -(wedgeSign Z s i * wedgeSign Z (insert i s) j) := by
  rw [sign_erase Z hj, sign_insert Z hi]
  have hne : j ≠ i := fun h => hi (h ▸ hj)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_neg, mul_comm]
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_neg, neg_neg, mul_comm]

end Signs

section Differential

variable {Z W A : Type u} [CommRing Z] [CommRing A] [Algebra Z A] [LinearOrder W]
  (D : W → Derivation Z A A)

/-- Exterior derivative in coordinates. The coefficient at `s` only uses
coefficients of cardinality one less, with the usual alternating signs. -/
@[expose] def d : Module.End Z (Finset W → A) where
  toFun a s := ∑ i ∈ s, wedgeSign Z s i • D i (a (s.erase i))
  map_add' a b := by
    funext s
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' z a := by
    funext s
    simp only [RingHom.id_apply, Pi.smul_apply, Derivation.map_smul_of_tower, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem d_apply (a : Finset W → A) (s : Finset W) :
    d D a s = ∑ i ∈ s, wedgeSign Z s i • D i (a (s.erase i)) := rfl

/-- Commuting partial derivatives give a square-zero differential. -/
theorem d_d (hc : ∀ i j, Function.Commute (D i) (D j)) (a : Finset W → A) :
    d D (d D a) = 0 := by
  funext s
  simp only [d_apply, map_sum, Derivation.map_smul_of_tower, Finset.smul_sum, smul_smul,
    Pi.zero_apply]
  rw [Finset.sum_sigma' (σ := fun _ => W)]
  refine Finset.sum_involution (fun e _ => ⟨e.2, e.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hne,hj⟩ := (show i ∈ s ∧ j ≠ i ∧ j ∈ s by
      simpa only [Finset.mem_sigma, Finset.mem_erase] using h)
    dsimp only
    rw [sign_swap Z hi hj hne, hc i j, Finset.erase_right_comm, neg_smul, neg_add_cancel]
  · rintro ⟨i,j⟩ h _ e
    exact Finset.ne_of_mem_erase (Finset.mem_sigma.mp h).2 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩
  · intro e _
    rfl

variable (x : W → A)

/-- Contraction with the Euler vector field `x i • D i`. -/
@[expose] def contract (Z : Type u) [CommRing Z] [Algebra Z A] (i : W) :
    Module.End Z (Finset W → A) where
  toFun a s := if i ∈ s then 0 else wedgeSign Z s i • (x i * a (insert i s))
  map_add' a b := by
    funext s
    simp only [Pi.add_apply]
    split <;> simp only [add_zero, mul_add, smul_add]
  map_smul' z a := by
    funext s
    simp only [RingHom.id_apply, Pi.smul_apply]
    split
    · rw [smul_zero]
    · rw [mul_smul_comm, smul_comm]

theorem contract_apply (i : W) (a : Finset W → A) (s : Finset W) :
    contract x Z i a s =
      if i ∈ s then 0 else wedgeSign Z s i • (x i * a (insert i s)) := rfl

private theorem cartan_mem (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (a : Finset W → A) {s : Finset W} {i : W} (hi : i ∈ s) :
    d D (contract x Z i a) s = x i * D i (a s) + a s := by
  rw [d_apply, Finset.sum_eq_single_of_mem i hi]
  · rw [contract_apply, ite_eq_right (Finset.notMem_erase i s), Finset.insert_erase hi,
      Derivation.map_smul_of_tower, smul_smul, sign_erase Z hi, ite_eq_right (lt_irrefl i),
      sign_sq, one_smul, Derivation.leibniz, hx, ite_eq_left rfl, smul_eq_mul, smul_eq_mul,
      mul_one]
  · intro j _ hji
    rw [contract_apply, ite_eq_left (Finset.mem_erase.mpr ⟨hji.symm, hi⟩), map_zero, smul_zero]

private theorem cartan_off (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (a : Finset W → A) {s : Finset W} {i : W} (hi : i ∉ s) :
    d D (contract x Z i a) s + contract x Z i (d D a) s = x i * D i (a s) := by
  rw [contract_apply, ite_eq_right hi, d_apply, d_apply, Finset.sum_insert hi,
    Finset.erase_insert hi, sign_insert Z hi, ite_eq_right (lt_irrefl i), mul_add,
    smul_add, mul_smul_comm, smul_smul, sign_sq, one_smul, add_left_comm, Finset.mul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun j hj => ?_)
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [contract_apply, ite_eq_right (fun h => hi (Finset.mem_of_mem_erase h)),
    Derivation.map_smul_of_tower, Derivation.leibniz, hx, ite_eq_right hij, smul_zero,
    add_zero, smul_eq_mul, Finset.erase_insert_of_ne hij, mul_smul_comm, smul_smul,
    smul_smul, sign_cross Z hi hj, neg_smul, neg_add_cancel]

/-- Cartan's formula. The coefficient gains one extra unit of weight
exactly when its wedge contains the coordinate differential. -/
theorem cartan (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (i : W) (a : Finset W → A) (s : Finset W) :
    (d D (contract x Z i a) + contract x Z i (d D a)) s =
      x i * D i (a s) + if i ∈ s then a s else 0 := by
  rw [Pi.add_apply]
  by_cases hi : i ∈ s
  · rw [cartan_mem D x hx a hi, contract_apply, ite_eq_left hi, ite_eq_left hi, add_zero]
  · rw [cartan_off D x hx a hi, ite_eq_right hi, add_zero]

end Differential

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
