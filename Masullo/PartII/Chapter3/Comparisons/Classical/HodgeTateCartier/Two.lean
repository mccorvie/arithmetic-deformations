module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.Homotopy
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. A degree-two interface for
alternating arrays, so no ordering of the PD coordinates has to be chosen
in the statement. Vanishing on the diagonal is imposed also at `p = 2`. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

open MvPolynomial

universe u

section Arrays

variable {W Z A : Type u} [LinearOrder W] [CommRing Z] [CommRing A] [Algebra Z A]
  (D : W → Derivation Z A A)

private theorem d_pair (a : Finset W → A) {i j : W} (h : i < j) :
    d D a {i,j} = D i (a {j}) - D j (a {i}) := by
  have hi : i ∉ ({j} : Finset W) := by simp only [Finset.mem_singleton, h.ne, not_false_eq_true]
  rw [d_apply, Finset.sum_insert hi, Finset.sum_singleton, Finset.erase_insert hi,
    Finset.erase_insert_of_ne h.ne, Finset.erase_singleton]
  simp only [wedgeSign, Finset.filter_insert, Finset.filter_singleton, lt_irrefl,
    not_lt.mpr h.le, h, ↓reduceIte, Finset.card_empty, Finset.insert_empty,
    Finset.card_singleton, pow_zero, one_smul, pow_one, neg_smul, sub_eq_add_neg]

private theorem d_triple (a : Finset W → A) {i j k : W} (h : i < j) (h' : j < k) :
    d D a {i,j,k} = D i (a {j,k}) - D j (a {i,k}) + D k (a {i,j}) := by
  have hi : i ∉ ({j,k} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, h.ne, (h.trans h').ne,
      or_self, not_false_eq_true]
  have hj : j ∉ ({k} : Finset W) := by simp only [Finset.mem_singleton, h'.ne, not_false_eq_true]
  rw [d_apply, Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton,
    Finset.erase_insert hi, Finset.erase_insert_of_ne h.ne, Finset.erase_insert hj,
    Finset.erase_insert_of_ne (h.trans h').ne, Finset.erase_insert_of_ne h'.ne,
    Finset.erase_singleton]
  simp only [wedgeSign, Finset.filter_insert, Finset.filter_singleton, lt_irrefl,
    not_lt.mpr h.le, not_lt.mpr h'.le, not_lt.mpr (h.trans h').le, h, h', h.trans h',
    ↓reduceIte, Finset.card_empty, Finset.insert_empty, Finset.card_singleton,
    Finset.card_pair h.ne, pow_zero, pow_one, neg_smul, neg_one_sq, one_smul,
    sub_eq_add_neg, add_assoc]

private def arrayForm (a : W → W → A) (s : Finset W) : A :=
  if h : s.card = 2 then
    let hn := Finset.card_pos.mp (show 0 < s.card by omega)
    a (s.min' hn) (s.max' hn)
  else 0

private theorem arrayForm_pair (a : W → W → A) {i j : W} (h : i < j) :
    arrayForm a {i,j} = a i j := by
  rw [arrayForm, dite_eq_left (Finset.card_pair h.ne)]
  dsimp only
  rw [Finset.min'_pair, Finset.max'_pair, min_eq_left h.le, max_eq_right h.le]

private theorem sorted_three (s : Finset W) (hs : s.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ s = {i,j,k} := by
  let e := s.orderEmbOfFin hs
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
  have he : Finset.univ.image e = s := Finset.image_orderEmbOfFin_univ s hs
  rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide,
    Finset.image_insert, Finset.image_insert, Finset.image_singleton] at he
  exact he.symm

private theorem arrayForm_closed (a : W → W → A)
    (ha : ∀ i j k, D i (a j k) - D j (a i k) + D k (a i j) = 0) :
    d D (arrayForm a) = 0 := by
  funext s
  rw [Pi.zero_apply]
  by_cases hs : s.card = 3
  · obtain ⟨i,j,k,h,h',rfl⟩ := sorted_three s hs
    rw [d_triple D _ h h', arrayForm_pair a h', arrayForm_pair a (h.trans h'),
      arrayForm_pair a h, ha]
  rw [d_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : (s.erase i).card ≠ 2 := by rw [Finset.card_erase_of_mem hi]; omega
  rw [arrayForm, dite_eq_right h, map_zero, smul_zero]

end Arrays

section Integration

variable {Z W : Type u} [CommRing Z] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
  (D : W → Derivation Z (MvPolynomial W Z ⧸ rootIdeal p y) (MvPolynomial W Z ⧸ rootIdeal p y))
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "b" => algebraMap Z U
local notation "B" => rootBasis p y

variable [Fintype W]

section Ordered

variable [LinearOrder W]

private theorem pair_representative (z : Finset W → Z) {i j : W} (h : i < j) :
    representative p y z {i,j} = b (z {i,j}) * ((x i) ^ (p-1) * (x j) ^ (p-1)) := by
  rw [representative_apply, Finset.prod_insert (by simpa only [Finset.mem_singleton] using h.ne),
    Finset.prod_singleton]

private theorem residue_pair (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (g : W → U) (z : Z)
    {i j : W} (h : i < j) :
    (B).repr (D i (g j) - D j (g i) + b z * ((x i) ^ (p-1) * (x j) ^ (p-1)))
        (cartierIndex p {i,j}) = z := by
  let f (s : Finset W) := ∑ k ∈ s, g k
  have he := congrFun (residue_d p y D hz hx f) {i,j}
  rw [residue_apply, d_pair D f h, Pi.zero_apply] at he
  simp only [f, Finset.sum_singleton] at he
  rw [map_add, Finsupp.add_apply, he, zero_add,
    ← pair_representative p y (fun _ => z) h, repr_representative, Finsupp.single_eq_same]

private theorem integrate_ordered (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (a : W → W → U) (hdiag : ∀ i, a i i = 0) (hskew : ∀ i j, a i j = -a j i)
    (ha : ∀ i j k, D i (a j k) - D j (a i k) + D k (a i j) = 0) :
    ∃! z : W → W → Z, (∀ i, z i i = 0) ∧ (∀ i j, z i j = -z j i) ∧
      ∃ g : W → U, ∀ i j, a i j = D i (g j) - D j (g i) +
        b (z i j) * ((x i) ^ (p-1) * (x j) ^ (p-1)) := by
  let z (i j : W) := (B).repr (a i j) (cartierIndex p {i,j})
  have hzero (i) : z i i = 0 := by
    unfold z
    rw [hdiag, map_zero, Finsupp.zero_apply]
  have hneg (i j) : z i j = -z j i := by
    unfold z
    rw [hskew i j, map_neg, Finsupp.neg_apply, Finset.pair_comm]
  obtain ⟨f,hf⟩ := root_integrate p y D hz hx _ (arrayForm_closed D a ha)
  have e (i j) (h : i < j) :
      a i j = D i (f {j}) - D j (f {i}) +
        b (z i j) * ((x i) ^ (p-1) * (x j) ^ (p-1)) := by
    have he := congrFun hf {i,j}
    rw [arrayForm_pair a h, Pi.add_apply, d_pair D f h, pair_representative p y _ h,
      residue_apply, arrayForm_pair a h] at he
    exact he
  refine ⟨z, ⟨hzero, hneg, fun i => f {i}, fun i j => ?_⟩, ?_⟩
  · rcases lt_trichotomy i j with h|rfl|h
    · exact e i j h
    · rw [hdiag, hzero, map_zero, zero_mul, sub_self, add_zero]
    · rw [hskew i j, e j i h, hneg i j, map_neg, neg_add, neg_sub, neg_mul,
        mul_comm ((x j) ^ (p-1))]
  · rintro w ⟨hw,hw',g,hg⟩
    have ew (i j) (h : i < j) : w i j = z i j := by
      unfold z
      rw [hg i j, residue_pair p y D hz hx g _ h]
    funext i j
    rcases lt_trichotomy i j with h|rfl|h
    · exact ew i j h
    · rw [hw, hzero]
    · rw [hw' i j, hneg i j, ew j i h]

end Ordered

/-- Degree two without a chosen order. The closedness identity is the
usual cyclic sum. The alternating scalar array is unique modulo the
displayed coboundaries, including when `p = 2`. -/
theorem root_integrate_two [DecidableEq W] (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (a : W → W → U) (hdiag : ∀ i, a i i = 0) (hskew : ∀ i j, a i j = -a j i)
    (ha : ∀ i j k, D i (a j k) - D j (a i k) + D k (a i j) = 0) :
    ∃! z : W → W → Z, (∀ i, z i i = 0) ∧ (∀ i j, z i j = -z j i) ∧
      ∃ g : W → U, ∀ i j, a i j = D i (g j) - D j (g i) +
        b (z i j) * ((x i) ^ (p-1) * (x j) ^ (p-1)) := by
  let e := Fintype.equivFin W
  let : LinearOrder W := LinearOrder.lift' e e.injective
  refine integrate_ordered p y D hz ?_ a hdiag hskew ha
  intro i k
  by_cases h : k = i
  · rw [hx, ite_eq_left h, ite_eq_left h]
  · rw [hx, ite_eq_right h, ite_eq_right h]

end Integration

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
