module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Sum.Order

/-!
# Signs for changing the order of simplex factors

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
These are auxiliary sign calculations for a chain model of the totalization.
A cell has dimension `d i` in factor `i`. Orders are explicit so the same cell
can be read in several orders without changing the index type.
-/

public section

namespace Masullo.ADII.Higher.Weighted

variable {I J : Type} [Fintype I] [Fintype J]

/-- Each pair ordered by `r` and reversed by `s` contributes its graded swap sign. -/
@[expose] def koszul (r s : LinearOrder I) (d : I → ℕ) : ℤ :=
  letI : DecidableRel r.lt := r.toDecidableLT
  letI : DecidableRel s.lt := s.toDecidableLT
  ∏ i, ∏ j, if r.lt i j ∧ s.lt j i then (-1 : ℤ) ^ (d i * d j) else 1

/-- Sign for taking the boundary in factor `i` past all preceding factors. -/
@[expose] def prefixSign (r : LinearOrder I) (d : I → ℕ) (i : I) : ℤ :=
  letI : DecidableRel r.lt := r.toDecidableLT
  (-1 : ℤ) ^ (∑ j with r.lt j i, d j)

section Pairs

private theorem sign_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, Int.neg_mul_neg, one_mul, one_pow]

private theorem reverse_lt {r : LinearOrder I} {i j : I} (h : r.lt i j) : ¬r.lt j i :=
  @lt_asymm I r.toPreorder i j h

private theorem no_self_crossing (r : LinearOrder I) (i j : I) : ¬(r.lt i j ∧ r.lt j i) :=
  fun h => reverse_lt h.1 h.2

-- Compare products one unordered pair at a time, using r to choose the orientation.
private theorem prod_pairs_congr (r : LinearOrder I) (f g : I → I → ℤ)
    (hdiag : ∀ i, f i i = g i i)
    (hpair : ∀ i j, r.lt i j → f i j * f j i = g i j * g j i) :
    (∏ i, ∏ j, f i j) = ∏ i, ∏ j, g i j := by
  let _ := r
  have regroup (w : I → I → ℤ) :
      (∏ i, ∏ j, w i j) = ∏ i, ∏ j,
        (if i < j then w i j else 1) * (if j < i then 1 else w j i) := by
    simp only [Finset.prod_mul_distrib]
    rw [Finset.prod_comm (f := fun i j => if j < i then 1 else w j i)]
    simp only [← Finset.prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun i => Fintype.prod_congr _ _ fun j => ?_
    split <;> simp only [mul_one, one_mul]
  rw [regroup f, regroup g]
  refine Fintype.prod_congr _ _ fun i => Fintype.prod_congr _ _ fun j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, h.asymm, ite_true, ite_false, hpair i j h]
  · rw [hdiag]
  · simp only [h, h.asymm, ite_true, ite_false]

end Pairs

/-- No pair crosses when the order is unchanged. -/
@[simp] theorem koszul_refl (r : LinearOrder I) (d : I → ℕ) : koszul r r d = 1 := by
  simp only [koszul, no_self_crossing, ite_false, Finset.prod_const_one]

/-- Reversing a change of order reverses each crossing, with the same sign. -/
theorem koszul_symm (r s : LinearOrder I) (d : I → ℕ) : koszul r s d = koszul s r d := by
  rw [koszul, koszul, Finset.prod_comm]
  refine Fintype.prod_congr _ _ fun i => Fintype.prod_congr _ _ fun j => ?_
  rw [Nat.mul_comm]
  split
  next h => exact (ite_eq_left h.symm).symm
  next h => exact (ite_eq_right (mt And.symm h)).symm

/-- Changing order through an intermediate order gives the direct sign. -/
theorem koszul_cocycle (r s t : LinearOrder I) (d : I → ℕ) :
    koszul r s d * koszul s t d = koszul r t d := by
  simp only [koszul, ← Finset.prod_mul_distrib]
  apply prod_pairs_congr r
  · intro i
    simp only [@lt_irrefl I r.toPreorder, @lt_irrefl I s.toPreorder, false_and, ite_false, one_mul]
  · intro i j hr
    have hne := @ne_of_lt I r.toPreorder i j hr
    rcases @lt_or_gt_of_ne I s i j hne with hs | hs <;>
      rcases @lt_or_gt_of_ne I t i j hne with ht | ht <;>
      simp only [hr, reverse_lt hr, hs, reverse_lt hs, ht, reverse_lt ht, and_self,
        false_and, and_false, ite_true, ite_false, one_mul, mul_one, Nat.mul_comm (d j) (d i),
        sign_mul_self]

/-- The change of order is its own inverse as an integer sign. -/
@[simp] theorem koszul_mul_self (r s : LinearOrder I) (d : I → ℕ) :
    koszul r s d * koszul r s d = 1 := by
  rw [← koszul_refl r d, ← koszul_cocycle r s r d, koszul_symm s r d]

/-- Every change of order has square one. -/
@[simp] theorem koszul_sq (r s : LinearOrder I) (d : I → ℕ) : koszul r s d ^ 2 = 1 := by
  rw [sq, koszul_mul_self]

/-- The sign before a boundary cancels with a second copy of itself. -/
@[simp] theorem prefixSign_mul_self (r : LinearOrder I) (d : I → ℕ) (i : I) :
    prefixSign r d i * prefixSign r d i = 1 :=
  sign_mul_self _

/-- Every prefix sign has square one. -/
@[simp] theorem prefixSign_sq (r : LinearOrder I) (d : I → ℕ) (i : I) :
    prefixSign r d i ^ 2 = 1 := by
  rw [sq, prefixSign_mul_self]

section Boundary

-- Put every prefix contribution in column i so that it can be compared with crossings.
private theorem prefixSign_pairs (r : LinearOrder I) (d : I → ℕ) (i : I) :
    let _ : DecidableRel r.lt := r.toDecidableLT
    let _ : DecidableEq I := r.toDecidableEq
    prefixSign r d i = ∏ a, ∏ b,
      if b = i then (if r.lt a b then (-1 : ℤ) ^ d a else 1) else 1 := by
  simp only [Fintype.prod_ite_eq', prefixSign, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]

end Boundary

/-- Changing order commutes with taking the boundary in factor `i`. The
boundary lowers just that dimension, from `d i` to `d' i`. -/
theorem koszul_mul_prefixSign (r s : LinearOrder I) (d d' : I → ℕ) (i : I)
    (hi : d i = d' i + 1) (hoff : ∀ j ≠ i, d j = d' j) :
    koszul r s d * prefixSign s d i = prefixSign r d i * koszul r s d' := by
  simp only [koszul, prefixSign_pairs, ← Finset.prod_mul_distrib]
  apply prod_pairs_congr r
  · intro a
    simp only [@lt_irrefl I r.toPreorder, @lt_irrefl I s.toPreorder, false_and, ite_false,
      ite_self, one_mul]
  · intro a b hr
    have hab := @ne_of_lt I r.toPreorder a b hr
    rcases @lt_or_gt_of_ne I s a b hab with hs | hs
    · simp only [hr, hs, reverse_lt hr, reverse_lt hs, and_false, false_and, ite_false,
        ite_true, ite_self, one_mul, mul_one]
    · simp only [hr, hs, reverse_lt hr, reverse_lt hs, and_self, ite_true, ite_false,
        ite_self, one_mul, mul_one]
      -- A crossing changes sign only when one of its endpoints is the boundary index.
      by_cases ha : a = i
      · subst a
        rw [ite_eq_left rfl, ite_eq_right hab.symm, hi, ← hoff b hab.symm, Nat.add_mul,
          one_mul, pow_add, mul_assoc, sign_mul_self, mul_one, one_mul]
      rw [ite_eq_right ha, mul_one]
      by_cases hb : b = i
      · subst b
        rw [ite_eq_left rfl, hi, ← hoff a ha, Nat.mul_add, mul_one, pow_add, mul_comm]
      rw [ite_eq_right hb, one_mul, hoff a ha, hoff b hb]

/-- The order induced along an embedding, with the order on the target explicit. -/
@[expose, instance_reducible] def restrictOrder (u : I ↪ J) (r : LinearOrder J) : LinearOrder I :=
  @LinearOrder.lift' I J r u u.injective

/-- Strict comparison in the restricted order is comparison of the images. -/
@[simp] theorem restrictOrder_lt (u : I ↪ J) (r : LinearOrder J) (i j : I) :
    (restrictOrder u r).lt i j ↔ r.lt (u i) (u j) :=
  Iff.rfl

/-- Discarding factors of dimension zero preserves the sign for changing order. -/
theorem koszul_restrict (u : I ↪ J) (r s : LinearOrder J) (d : J → ℕ)
    (hd : ∀ j ∉ Set.range u, d j = 0) :
    koszul r s d = koszul (restrictOrder u r) (restrictOrder u s) (d ∘ u) := by
  symm
  refine Fintype.prod_of_injective u u.injective _ _ ?_ fun i => ?_
  · intro a ha
    apply Finset.prod_eq_one
    intro b _
    simp only [hd a ha, Nat.zero_mul, pow_zero, ite_self]
  · refine Fintype.prod_of_injective u u.injective _ _ ?_ fun j => rfl
    intro b hb
    simp only [hd b hb, Nat.mul_zero, pow_zero, ite_self]

/-- The boundary sign at a retained index is unchanged by discarding zero dimensions. -/
theorem prefixSign_restrict (u : I ↪ J) (r : LinearOrder J) (d : J → ℕ)
    (hd : ∀ j ∉ Set.range u, d j = 0) (i : I) :
    prefixSign r d (u i) = prefixSign (restrictOrder u r) (d ∘ u) i := by
  simp only [prefixSign, Finset.sum_filter]
  symm
  apply congrArg (fun n : ℕ => (-1 : ℤ) ^ n)
  refine Fintype.sum_of_injective u u.injective _ _ ?_ fun j => rfl
  intro b hb
  simp only [hd b hb, ite_self]

/-- Lexicographic sum on the ordinary sum type. The entire left block comes
before the right block, and each block keeps its given order. -/
@[expose, instance_reducible] def sumLexOrder (r : LinearOrder I) (s : LinearOrder J) :
    LinearOrder (I ⊕ J) :=
  @Sum.Lex.linearOrder I J r s

/-- Strict comparison in the block order is the lexicographic sum of the two relations. -/
@[simp] theorem sumLexOrder_lt (r : LinearOrder I) (s : LinearOrder J) (a b : I ⊕ J) :
    (sumLexOrder r s).lt a b ↔ Sum.Lex r.lt s.lt a b :=
  Iff.rfl

/-- Order changes within two consecutive blocks have independent signs. -/
theorem koszul_sumLexOrder (r r' : LinearOrder I) (s s' : LinearOrder J)
    (d : I → ℕ) (e : J → ℕ) :
    koszul (sumLexOrder r s) (sumLexOrder r' s') (Sum.elim d e) =
      koszul r r' d * koszul s s' e := by
  let _ : DecidableRel r.lt := r.toDecidableLT
  let _ : DecidableRel r'.lt := r'.toDecidableLT
  let _ : DecidableRel s.lt := s.toDecidableLT
  let _ : DecidableRel s'.lt := s'.toDecidableLT
  simp only [koszul, Fintype.prod_sum_type, sumLexOrder_lt, Sum.lex_inl_inl, Sum.lex_inr_inr,
    Sum.lex_inr_inl, false_and, and_false, ite_false, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const_one, one_mul, mul_one]

/-- Swapping the blocks while keeping the order inside each gives the graded
swap sign of the two total dimensions. The new order is pulled back along
`Equiv.sumComm` so both orders live on the original sum. -/
theorem koszul_sumComm (r : LinearOrder I) (s : LinearOrder J) (d : I → ℕ) (e : J → ℕ) :
    koszul (sumLexOrder r s)
        (restrictOrder (Equiv.sumComm I J).toEmbedding (sumLexOrder s r)) (Sum.elim d e) =
      (-1 : ℤ) ^ ((∑ i, d i) * (∑ j, e j)) := by
  let _ : DecidableRel r.lt := r.toDecidableLT
  let _ : DecidableRel s.lt := s.toDecidableLT
  simp only [koszul, Fintype.prod_sum_type, restrictOrder_lt, Equiv.coe_toEmbedding,
    Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, sumLexOrder_lt, Sum.lex_inl_inl,
    Sum.lex_inr_inr, Sum.lex_inr_inl, Sum.Lex.sep, no_self_crossing, and_self, ite_true,
    ite_false, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, mul_one]
  simp only [pow_mul, Finset.prod_pow_eq_pow_sum, Finset.prod_pow]

/-- The prefix before an index in the left block lies entirely in that block. -/
@[simp] theorem prefixSign_sumLexOrder_inl (r : LinearOrder I) (s : LinearOrder J)
    (d : I → ℕ) (e : J → ℕ) (i : I) :
    prefixSign (sumLexOrder r s) (Sum.elim d e) (.inl i) = prefixSign r d i := by
  let _ : DecidableRel r.lt := r.toDecidableLT
  simp only [prefixSign, Finset.sum_filter, Fintype.sum_sum_type, sumLexOrder_lt,
    Sum.lex_inl_inl, Sum.lex_inr_inl, Sum.elim_inl, ite_false, Finset.sum_const_zero, add_zero]

/-- A boundary in the right block passes the entire left block first. -/
@[simp] theorem prefixSign_sumLexOrder_inr (r : LinearOrder I) (s : LinearOrder J)
    (d : I → ℕ) (e : J → ℕ) (j : J) :
    prefixSign (sumLexOrder r s) (Sum.elim d e) (.inr j) =
      (-1 : ℤ) ^ (∑ i, d i) * prefixSign s e j := by
  let _ : DecidableRel s.lt := s.toDecidableLT
  simp only [prefixSign, Finset.sum_filter, Fintype.sum_sum_type, sumLexOrder_lt,
    Sum.Lex.sep, Sum.lex_inr_inr, Sum.elim_inl, Sum.elim_inr, ite_true, pow_add]

end Masullo.ADII.Higher.Weighted
