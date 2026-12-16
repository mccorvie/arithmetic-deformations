module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Acyclic.Absolutely

/-! Auxiliary ultraproduct and gluing lemmas for descent in the proof of
Complete II.3.8.4.1, p. 211. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeBoolean
open Filter Set

variable {ι : Type*}

section Quotient

variable (A : ι → Type*) [∀ i, CommRing (A i)] (U : Ultrafilter ι)

/-- The ideal of families vanishing on a member of the ultrafilter. -/
def ideal : Ideal (∀ i, A i) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i h => by
      rw [Pi.add_apply, h.1, h.2, add_zero]
  smul_mem' := by
    intro r x hx
    exact Eventually.mono hx fun i h => by
      rw [smul_eq_mul, Pi.mul_apply, h, mul_zero]

/-- Membership in the ultraproduct ideal is tested by the zero set. -/
theorem mem_ideal_iff (x : ∀ i, A i) :
    x ∈ ideal A U ↔ {i | x i = 0} ∈ U := Iff.rfl

/-- Two representatives have equal classes exactly when they agree on a member of the
ultrafilter. -/
theorem mk_eq_iff (x y : ∀ i, A i) :
    Ideal.Quotient.mk (ideal A U) x = Ideal.Quotient.mk (ideal A U) y ↔
      {i | x i = y i} ∈ U := by
  rw [Ideal.Quotient.eq, mem_ideal_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- Over domains the ultraproduct ideal is prime. -/
instance ideal_isPrime [∀ i, IsDomain (A i)] : (ideal A U).IsPrime where
  ne_top' := by
    apply (Ideal.ne_top_iff_one _).mpr
    intro h
    obtain ⟨i, hi⟩ := (show ∀ᶠ i in U, (1 : A i) = 0 from h).exists
    exact one_ne_zero hi
  mem_or_mem' := by
    intro x y h
    have hp : ∀ᶠ i in U, x i * y i = 0 := h
    exact Ultrafilter.eventually_or.mp (hp.mono fun _ hi => mul_eq_zero.mp hi)

/-- An ultraproduct of domains is a domain. -/
theorem quotient_isDomain [∀ i, IsDomain (A i)] :
    IsDomain ((∀ i, A i) ⧸ ideal A U) :=
  Ideal.Quotient.isDomain _

/-- The multiplier witnessing comparability can be chosen componentwise. The
ultrafilter selects one of the two equations for its class. -/
theorem quotient_valuationRing [∀ i, IsDomain (A i)] [∀ i, ValuationRing (A i)] :
    ValuationRing ((∀ i, A i) ⧸ ideal A U) where
  cond' := by
    intro a b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    choose c hc using fun i => ValuationRing.cond (x i) (y i)
    refine ⟨Ideal.Quotient.mk (ideal A U) c, ?_⟩
    rw [← map_mul, ← map_mul, mk_eq_iff, mk_eq_iff]
    exact Ultrafilter.eventually_or.mp (Eventually.of_forall hc)

/-- Absolute integral closedness descends from the full product to the ultraproduct. -/
theorem quotient_aic (h : ∀ i, IsAbsolutelyIntegrallyClosed (A i)) :
    IsAbsolutelyIntegrallyClosed ((∀ i, A i) ⧸ ideal A U) :=
  isAbsolutelyIntegrallyClosed_quotient _ _ (Acyclic.product_aic A h)

end Quotient

/-- A property stable under restriction and gluing along disjoint unions holds globally
if every ultrafilter contains a set where it holds. The complements of the good sets
form a filter, which must be improper by the local hypothesis. -/
theorem univ_of_ultrafilter (P : Set ι → Prop) (empty : P ∅)
    (mono : ∀ s t, s ⊆ t → P t → P s)
    (glue : ∀ s t, Disjoint s t → P s → P t → P (s ∪ t))
    (loc : ∀ U : Ultrafilter ι, ∃ s ∈ U, P s) : P Set.univ := by
  have union (s t : Set ι) (hs : P s) (ht : P t) : P (s ∪ t) := by
    rw [← union_sdiff_self]
    exact glue _ _ disjoint_sdiff_right hs (mono _ _ sdiff_subset ht)
  let F : Filter ι := {
    sets := {s | P sᶜ}
    univ_sets := by simpa only [mem_ofPred_eq, compl_univ] using empty
    sets_of_superset := fun h hsub => mono _ _ (compl_subset_compl.mpr hsub) h
    inter_sets := fun {s t} hs ht => by
      rw [mem_ofPred_eq, compl_inter]
      exact union _ _ hs ht
  }
  by_contra h
  have : F.NeBot := by
    refine ⟨fun he => h ?_⟩
    have h₀ : (∅ : Set ι) ∈ F := he.symm ▸ mem_bot
    exact compl_empty ▸ (show P (∅ : Set ι)ᶜ from h₀)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le F
  obtain ⟨s, hs, hp⟩ := loc U
  have hc : sᶜ ∈ F := show P sᶜᶜ from by rwa [compl_compl]
  exact Ultrafilter.compl_mem_iff_notMem.mp (hU hc) hs

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeBoolean
