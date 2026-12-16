module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.HarderNarasimhan.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas

/-! # Degree maxima for finitely supported modifications

The local degree bounds on each rank slice give the maximum required by Tau Ceti's lattice
Harder–Narasimhan theorem. In the manuscript these bounds come from the poles of the comparison
and its inverse.
-/

public section

namespace Masullo.PartIV.Shtukas.HN

open scoped BigOperators

section

private theorem finite_range_sum_of_finite_range {X ι A : Type*} [AddCommMonoid A]
    (s : Finset ι) (g : X → ι → A) (hg : ∀ i ∈ s, (Set.range fun x ↦ g x i).Finite) :
    (Set.range fun x ↦ ∑ i ∈ s, g x i).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (Set.finite_singleton 0).subset ?_
    rintro _ ⟨x, rfl⟩
    simp only [Finset.sum_empty, Set.mem_singleton_iff]
  | insert i s hi ih =>
    have hhead := hg i (Finset.mem_insert_self i s)
    have htail := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    refine (hhead.image2 (· + ·) htail).subset ?_
    rintro _ ⟨x, rfl⟩
    simp only [Finset.sum_insert hi]
    exact Set.mem_image2_of_mem (Set.mem_range_self x) (Set.mem_range_self x)

private theorem finite_range_int_mul_of_bounded {X : Type*} (w : ℝ) (f : X → ℤ)
    {a b : ℤ} (hf : ∀ x, a ≤ f x ∧ f x ≤ b) :
    (Set.range fun x ↦ w * (f x : ℝ)).Finite :=
  ((Set.finite_Icc a b).image fun z : ℤ ↦ w * (z : ℝ)).subset
    fun _ ⟨x, hx⟩ ↦ ⟨f x, hf x, hx⟩

end

/-- Paper: Complete Theorem IV.2.3.3.1 (degree maximum step), p. 417.
At finitely many modified pairs, two-sided bounds on the local integer degrees give a finite
set of weighted sums for arbitrary real weights and an arbitrary domain. -/
theorem finite_range_weighted_sum_of_bounded {X ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f : X → ι → ℤ) (a b : ι → ℤ) (hf : ∀ x i, i ∈ s → a i ≤ f x i ∧ f x i ≤ b i) :
    (Set.range fun x ↦ ∑ i ∈ s, w i * (f x i : ℝ)).Finite :=
  finite_range_sum_of_finite_range s _ fun i hi ↦
    finite_range_int_mul_of_bounded (w i) (fun x ↦ f x i) (fun x ↦ hf x i hi)

/-- Paper: Complete Theorem IV.2.3.3.1 (degree maximum step), p. 417.
For nonnegative real weights, upper bounds on the local integer degrees give an upper bound
on the weighted sum. -/
theorem bddAbove_range_weighted_sum_of_upper_bounded {X ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (f : X → ι → ℤ) (b : ι → ℤ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ x i, i ∈ s → f x i ≤ b i) :
    BddAbove (Set.range fun x ↦ ∑ i ∈ s, w i * (f x i : ℝ)) := by
  refine ⟨∑ i ∈ s, w i * (b i : ℝ), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hf x i hi))
    (hw i hi)

/-- Paper: Complete Theorem IV.2.3.3.1 (degree maximum step), p. 417.
For nonnegative real weights and upper-bounded local integer degrees, only finitely many
weighted sums lie above any fixed lower threshold. -/
theorem finite_range_weighted_sum_inter_Ici_of_upper_bounded {X ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (f : X → ι → ℤ) (b : ι → ℤ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ x i, i ∈ s → f x i ≤ b i) (t : ℝ) :
    (Set.range (fun x ↦ ∑ i ∈ s, w i * (f x i : ℝ)) ∩ Set.Ici t).Finite := by
  classical
  let total (x : X) : ℝ := ∑ i ∈ s, w i * (f x i : ℝ)
  let Above := {x : X // t ≤ total x}
  have hfinite : (Set.range fun x : Above ↦ total x.1).Finite := by
    apply finite_range_sum_of_finite_range s
    intro i hi
    rcases (hw i hi).eq_or_lt with hzero | hpos
    · rw [← hzero]
      refine (Set.finite_singleton 0).subset ?_
      rintro _ ⟨x, rfl⟩
      simp only [zero_mul, Set.mem_singleton_iff]
    · let others : ℝ := ∑ j ∈ s.erase i, w j * (b j : ℝ)
      refine finite_range_int_mul_of_bounded (w i) (fun x : Above ↦ f x.1 i)
        (a := ⌈(t - others) / w i⌉) (b := b i) fun x ↦ ⟨?_, hf x.1 i hi⟩
      apply Int.ceil_le.mpr
      apply (div_le_iff₀ hpos).mpr
      apply sub_le_iff_le_add.mpr
      calc
        t ≤ total x.1 := x.2
        _ = (∑ j ∈ s.erase i, w j * (f x.1 j : ℝ)) + (f x.1 i : ℝ) * w i := by
          rw [mul_comm (f x.1 i : ℝ)]
          exact (Finset.sum_erase_add _ _ hi).symm
        _ ≤ others + (f x.1 i : ℝ) * w i := by
          refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) le_rfl
          have hjs := Finset.mem_of_mem_erase hj
          exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hf x.1 j hjs)) (hw j hjs)
        _ = (f x.1 i : ℝ) * w i + others := add_comm _ _
  refine hfinite.subset ?_
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  exact ⟨⟨x, hx⟩, rfl⟩

section

variable {L : Type*} [Lattice L]

/-- Paper: Complete Theorem IV.2.3.3.1 (degree maximum step), p. 417.
If each rank slice of each interval `(a, b]` has a finite degree image, degree attains
a maximum on every nonempty such slice. -/
theorem degreeMaxAttained_of_finite_degree_image (D : TauCeti.RankDegree L ℝ)
    (hfinite : ∀ (a b : L) (r : ℕ),
      (D.degree '' {x | a < x ∧ x ≤ b ∧ D.rank x = r}).Finite) : D.DegreeMaxAttained := by
  rw [D.degreeMaxAttained_iff]
  intro a b e hae heb
  let slice := {x : L | a < x ∧ x ≤ b ∧ D.rank x = D.rank e}
  have he : e ∈ slice := ⟨hae, heb, rfl⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, hmax⟩ := Set.exists_max_image (D.degree '' slice) id
    (hfinite a b (D.rank e)) ⟨D.degree e, e, he, rfl⟩
  exact ⟨c, hc.1, hc.2.1, hc.2.2,
    fun x hax hxb hr ↦ hmax (D.degree x) ⟨x, ⟨hax, hxb, hr⟩, rfl⟩⟩

/-- Paper: Complete Theorem IV.2.3.3.1 (degree maximum step), p. 417.
A lattice with finite degree images on interval rank slices has a unique abstract
Harder–Narasimhan series between any ordered endpoints. -/
theorem existsUnique_isHNSeries_of_finite_degree_image (D : TauCeti.RankDegree L ℝ)
    (hfinite : ∀ (a b : L) (r : ℕ),
      (D.degree '' {x | a < x ∧ x ≤ b ∧ D.rank x = r}).Finite) {a b : L} (hab : a ≤ b) :
    ∃! p : LTSeries L, p.head = a ∧ p.last = b ∧ D.IsHNSeries p :=
  (degreeMaxAttained_of_finite_degree_image D hfinite).existsUnique_isHNSeries hab

/-- Paper: Complete Theorem IV.2.3.3.1 (degree maximum step), p. 417.
An abstract degree given by a real weighted sum of local integer degrees yields a unique
Harder–Narasimhan series when the local degrees are bounded on each interval rank slice. -/
theorem existsUnique_isHNSeries_of_bounded_weighted_degree {ι : Type*}
    (D : TauCeti.RankDegree L ℝ) (s : Finset ι) (w : ι → ℝ) (f : L → ι → ℤ)
    (hdegree : ∀ x, D.degree x = ∑ i ∈ s, w i * (f x i : ℝ))
    (hbounds : ∀ (a b : L) (r : ℕ), ∃ lo hi : ι → ℤ,
      ∀ x, a < x → x ≤ b → D.rank x = r → ∀ i ∈ s, lo i ≤ f x i ∧ f x i ≤ hi i)
    {a b : L} (hab : a ≤ b) :
    ∃! p : LTSeries L, p.head = a ∧ p.last = b ∧ D.IsHNSeries p := by
  refine existsUnique_isHNSeries_of_finite_degree_image D (fun u v r ↦ ?_) hab
  let slice := {x : L | u < x ∧ x ≤ v ∧ D.rank x = r}
  obtain ⟨lo, hi, h⟩ := hbounds u v r
  have hfinite := finite_range_weighted_sum_of_bounded s w (fun x : slice ↦ f x.1) lo hi
    (fun x i hmem ↦ h x.1 x.2.1 x.2.2.1 x.2.2.2 i hmem)
  exact hfinite.subset fun _ ⟨x, hx, hdx⟩ ↦ ⟨⟨x, hx⟩, (hdegree x).symm.trans hdx⟩

end

end Masullo.PartIV.Shtukas.HN
