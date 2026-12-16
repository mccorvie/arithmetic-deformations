module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Weighted cancellation of local degrees

In Complete IV.2.3, the degrees indexed by `j` here are those at division level `j + 1`.
The correction `c 0` is at the origin. The signed identity (IV.2.3.2.2) is an input.
The weight convention is on p. 416, and the cancellation argument continues on p. 417.
-/

public section

namespace Masullo.PartIV.Shtukas.HN

open scoped BigOperators

section Local

variable (T I U U' : ℕ → ℤ) (c : ℕ → ℕ)

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
The signed sum of the local degrees is the difference of the two endpoint corrections. -/
theorem localCancellation
    (h : ∀ j, T j + I j - U j - U' j = (c j : ℤ) - (c (j + 1) : ℤ)) (n : ℕ) :
    (∑ j ∈ Finset.range n, (T j + I j - U j - U' j)) = (c 0 : ℤ) - (c n : ℤ) := by
  simp only [h, Finset.sum_range_sub']

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
The terminal correction is nonnegative, so the origin correction bounds the signed sum above. -/
theorem localCancellation_le
    (h : ∀ j, T j + I j - U j - U' j = (c j : ℤ) - (c (j + 1) : ℤ)) (n : ℕ) :
    (∑ j ∈ Finset.range n, (T j + I j - U j - U' j)) ≤ (c 0 : ℤ) := by
  rw [localCancellation T I U U' c h n]
  exact sub_le_self _ (Nat.cast_nonneg _)

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
At a cutoff with zero terminal correction the signed sum equals the origin correction. -/
theorem localCancellation_eq_of_cutoff
    (h : ∀ j, T j + I j - U j - U' j = (c j : ℤ) - (c (j + 1) : ℤ))
    {n : ℕ} (hcut : c n = 0) :
    (∑ j ∈ Finset.range n, (T j + I j - U j - U' j)) = (c 0 : ℤ) := by
  rw [localCancellation T I U U' c h n, hcut, Nat.cast_zero, sub_zero]

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
With zero origin correction the signed sum is nonpositive at any cutoff. -/
theorem localCancellation_nonpos_of_origin
    (h : ∀ j, T j + I j - U j - U' j = (c j : ℤ) - (c (j + 1) : ℤ))
    (n : ℕ) (horigin : c 0 = 0) :
    (∑ j ∈ Finset.range n, (T j + I j - U j - U' j)) ≤ 0 := by
  rw [localCancellation T I U U' c h n, horigin, Nat.cast_zero, sub_nonpos]
  exact Nat.cast_nonneg _

end Local

section

private theorem weighted_sum_sub {ι : Type*} (s : Finset ι) (w : ι → ℝ) (N : ι → ℕ)
    (T I U U' : ι → ℕ → ℤ) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), (T v j + I v j - U v j - U' v j)) : ℤ)) =
      ((∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), T v j) : ℤ)) +
        (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), I v j) : ℤ))) -
      ((∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U v j) : ℤ)) +
        (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U' v j) : ℤ))) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Int.cast_sub, Int.cast_add,
    mul_sub, mul_add, sub_sub]

end

section Weighted

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ) (N : ι → ℕ)
variable (T I U U' : ι → ℕ → ℤ) (c : ι → ℕ → ℕ)

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
With one weight per place, the sum of the signed local degrees is the weighted origin
correction minus the weighted terminal correction. -/
theorem weightedCancellation
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ)) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), (T v j + I v j - U v j - U' v j)) : ℤ)) =
      (∑ v ∈ s, w v * (c v 0 : ℝ)) - (∑ v ∈ s, w v * (c v (N v) : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [localCancellation (T v) (I v) (U v) (U' v) (c v) (h v hv) (N v)]
  simp only [Int.cast_sub, Int.cast_natCast, mul_sub]

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
With nonnegative weights the origin corrections bound the signed sum above. -/
theorem weightedCancellation_le
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hw : ∀ v ∈ s, 0 ≤ w v) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), (T v j + I v j - U v j - U' v j)) : ℤ)) ≤
      ∑ v ∈ s, w v * (c v 0 : ℝ) := by
  rw [weightedCancellation s w N T I U U' c h]
  exact sub_le_self _ (Finset.sum_nonneg fun v hv ↦ mul_nonneg (hw v hv) (Nat.cast_nonneg _))

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
The weighted signed sum equals the weighted origin correction after terminal corrections vanish. -/
theorem weightedCancellation_eq_of_cutoff
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hcut : ∀ v ∈ s, c v (N v) = 0) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), (T v j + I v j - U v j - U' v j)) : ℤ)) =
      ∑ v ∈ s, w v * (c v 0 : ℝ) := by
  apply Finset.sum_congr rfl
  intro v hv
  rw [localCancellation_eq_of_cutoff (T v) (I v) (U v) (U' v) (c v) (h v hv) (hcut v hv),
    Int.cast_natCast]

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
Once the corrections and the degree tails vanish at the chosen cutoffs, the identity holds at
every larger family of cutoffs. -/
theorem weightedCancellation_eq_of_larger_cutoff
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hcut : ∀ v ∈ s, c v (N v) = 0)
    (htail : ∀ v ∈ s, ∀ j, N v ≤ j → T v j = 0 ∧ I v j = 0 ∧ U v j = 0 ∧ U' v j = 0)
    (M : ι → ℕ) (hle : ∀ v ∈ s, N v ≤ M v) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (M v), (T v j + I v j - U v j - U' v j)) : ℤ)) =
      ∑ v ∈ s, w v * (c v 0 : ℝ) := by
  rw [← weightedCancellation_eq_of_cutoff s w N T I U U' c h hcut]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  congr 1
  symm
  apply congrArg (fun d : ℤ ↦ (d : ℝ))
  apply Finset.sum_subset (Finset.range_mono (hle v hv))
  intro j _ hj
  have hj' : N v ≤ j := Nat.le_of_not_gt fun hlt ↦ hj (Finset.mem_range.mpr hlt)
  obtain ⟨hT, hI, hU, hU'⟩ := htail v hv j hj'
  simp only [hT, hI, hU, hU', add_zero, sub_zero]

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
With nonnegative weights and vanishing terminal corrections the weighted signed sum is nonnegative. -/
theorem weightedCancellation_nonneg_of_cutoff
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hw : ∀ v ∈ s, 0 ≤ w v) (hcut : ∀ v ∈ s, c v (N v) = 0) :
    0 ≤ ∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), (T v j + I v j - U v j - U' v j)) : ℤ) := by
  rw [weightedCancellation_eq_of_cutoff s w N T I U U' c h hcut]
  exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (hw v hv) (Nat.cast_nonneg _)

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
With nonnegative weights and zero origin corrections the weighted signed sum is nonpositive. -/
theorem weightedCancellation_nonpos_of_origin
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hw : ∀ v ∈ s, 0 ≤ w v) (horigin : ∀ v ∈ s, c v 0 = 0) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), (T v j + I v j - U v j - U' v j)) : ℤ)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro v hv
  exact mul_nonpos_of_nonneg_of_nonpos (hw v hv) <| Int.cast_nonpos.mpr
    (localCancellation_nonpos_of_origin (T v) (I v) (U v) (U' v) (c v) (h v hv) (N v) (horigin v hv))

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
If both endpoint corrections vanish, the weighted signed sum is zero. -/
theorem weightedCancellation_eq_zero
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hcut : ∀ v ∈ s, c v (N v) = 0) (horigin : ∀ v ∈ s, c v 0 = 0) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), (T v j + I v j - U v j - U' v j)) : ℤ)) = 0 := by
  rw [weightedCancellation_eq_of_cutoff s w N T I U U' c h hcut]
  exact Finset.sum_eq_zero fun v hv ↦ by rw [horigin v hv, Nat.cast_zero, mul_zero]

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
After terminal corrections vanish, the two pairs of weighted degrees differ by the weighted
origin correction. -/
theorem weightedDegree_add_eq_of_cutoff
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hcut : ∀ v ∈ s, c v (N v) = 0) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), T v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), I v j) : ℤ)) =
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U' v j) : ℤ)) +
      (∑ v ∈ s, w v * (c v 0 : ℝ)) := by
  have heq := weightedCancellation_eq_of_cutoff s w N T I U U' c h hcut
  rw [weighted_sum_sub s w N T I U U'] at heq
  exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
The weighted degrees of the sum and intersection are bounded above by the other two weighted
degrees plus the weighted origin correction. -/
theorem weightedDegree_add_le
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hw : ∀ v ∈ s, 0 ≤ w v) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), T v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), I v j) : ℤ)) ≤
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U' v j) : ℤ)) +
      (∑ v ∈ s, w v * (c v 0 : ℝ)) := by
  have hbound := weightedCancellation_le s w N T I U U' c h hw
  rw [weighted_sum_sub s w N T I U U'] at hbound
  exact (sub_le_iff_le_add.mp hbound).trans_eq (add_comm _ _)

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
With nonnegative weights and vanishing terminal corrections, the weighted degrees of the
original pair are at most the weighted degrees of the sum and intersection. -/
theorem weightedDegree_add_ge_of_cutoff
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hw : ∀ v ∈ s, 0 ≤ w v) (hcut : ∀ v ∈ s, c v (N v) = 0) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U' v j) : ℤ)) ≤
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), T v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), I v j) : ℤ)) := by
  have hbound := weightedCancellation_nonneg_of_cutoff s w N T I U U' c h hw hcut
  rw [weighted_sum_sub s w N T I U U'] at hbound
  exact sub_nonneg.mp hbound

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
If the origin corrections vanish, the weighted degrees of the sum and intersection are at most
the other two weighted degrees. -/
theorem weightedDegree_add_le_of_origin
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hw : ∀ v ∈ s, 0 ≤ w v) (horigin : ∀ v ∈ s, c v 0 = 0) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), T v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), I v j) : ℤ)) ≤
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U' v j) : ℤ)) := by
  have hbound := weightedCancellation_nonpos_of_origin s w N T I U U' c h hw horigin
  rw [weighted_sum_sub s w N T I U U'] at hbound
  exact sub_nonpos.mp hbound

/-- Paper: Complete Lemma IV.2.3.2.1 (telescoping step), p. 416.
If both endpoint corrections vanish, the two pairs of weighted degrees are equal. -/
theorem weightedDegree_add_eq_of_endpoints
    (h : ∀ v ∈ s, ∀ j,
      T v j + I v j - U v j - U' v j = (c v j : ℤ) - (c v (j + 1) : ℤ))
    (hcut : ∀ v ∈ s, c v (N v) = 0) (horigin : ∀ v ∈ s, c v 0 = 0) :
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), T v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), I v j) : ℤ)) =
    (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U v j) : ℤ)) +
      (∑ v ∈ s, w v * ((∑ j ∈ Finset.range (N v), U' v j) : ℤ)) := by
  have heq := weightedCancellation_eq_zero s w N T I U U' c h hcut horigin
  rw [weighted_sum_sub s w N T I U U'] at heq
  exact sub_eq_zero.mp heq

end Weighted

end Masullo.PartIV.Shtukas.HN
