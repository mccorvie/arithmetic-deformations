module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Approximation
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic

/-! Complete I.3.5.7, pp. 114–115. Gluing the principal parts at the
finite set of primes inverted at any given precision. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
local notation "L(" A "," p ")" => AdicCompletion (Ideal.span {((p : ℕ) : A)}) A
local notation "C(" A "," p ")" => Localization.Away (p : L(A,p))
local notation "ι(" A "," p ")" => algebraMap L(A,p) C(A,p)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- Simultaneous approximation by an element of the open factor.
At each prime in the given set the error lies in the integral completion. -/
theorem simultaneous (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hu : ∀ p ∈ s, IsUnit (p : B)) (k : ∀ p : s, B →ₐ[A] C(A,p))
    (z : ∀ p : s, C(A,p)) :
    ∃ x : B, ∀ p : s, z p - k p x ∈ Set.range (ι(A,p)) := by
  classical
  choose x a n h using fun p : s => principal_part p (hu p p.property) (k p) (z p)
  refine ⟨∑ p, x p, fun p => ?_⟩
  rw [← Finset.add_sum_erase _ x (Finset.mem_univ p),map_add,sub_add_eq_sub_sub,map_sum]
  apply (ι(A,p)).range.sub_mem (h p).2
  apply (ι(A,p)).range.sum_mem
  intro q hq
  have ne : q.val ≠ p.val := fun he => (Finset.mem_erase.mp hq).1 (Subtype.ext he)
  exact other_integral (hs q q.property) (hs p p.property) ne (k p) (x q) (a q) (n q) (h q).1

end Masullo.ADII.Scholze.Patching
