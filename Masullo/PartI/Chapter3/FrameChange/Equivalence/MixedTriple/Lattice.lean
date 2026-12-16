module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Evaluation
import TauCeti.RingTheory.AdicCompletion.Finite

/-! ADII Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
A common rescaling for the parameter and a nilpotent diagonal ideal.
Adjoin all elements of J divided by p² inside the rational target. The
nilpotence gives a uniform denominator without a basis of divided powers.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTriple
open TauCeti

local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}

variable {p n : ℕ} {L C : Type} [CommRing L] [CommRing C] [Algebra L C]

private def bounded (p n : ℕ) (J : Ideal L) (z : C) : Prop :=
  ∀ (j : ℕ) (b : L), b ∈ J ^ j →
    ∃ a : L, (p : C) ^ (2 * (n - j)) * (algebraMap L C b * z) = algebraMap L C a

private theorem bounded_mul {J : Ideal L} (hJ : J ^ n = ⊥) {x : C} {a : L}
    (ha : a ∈ J) (hx : (p : C) ^ 2 * x = algebraMap L C a)
    {z : C} (hz : bounded p n J z) : bounded p n J (x * z) := by
  intro j b hb
  by_cases hj : j < n
  · have h : b * a ∈ J ^ (j + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul hb ha
    obtain ⟨r, hr⟩ := hz _ _ h
    refine ⟨r, ?_⟩
    rw [show 2 * (n - j) = 2 * (n - (j + 1)) + 2 by omega, pow_add, ← hr, map_mul, ← hx]
    ring
  · have h : b ∈ (⊥ : Ideal L) := hJ ▸ (Ideal.pow_le_pow_right (le_of_not_gt hj) hb)
    rw [Ideal.mem_bot] at h
    exact ⟨0, by rw [h, map_zero, zero_mul, mul_zero]⟩

private theorem bounded_adjoin (p : ℕ) {J : Ideal L} (hJ : J ^ n = ⊥)
    {x : C} (hx : x ∈ Algebra.adjoin L {z : C | ∃ a ∈ J, (p : C) ^ 2 * z = algebraMap L C a}) :
    ∃ a : L, (p : C) ^ (2 * n) * x = algebraMap L C a := by
  have h : ∀ z : C, bounded p n J z → bounded p n J (x * z) := by
    refine Algebra.adjoin_induction
      (p := fun w _ => ∀ z : C, bounded p n J z → bounded p n J (w * z)) ?_ ?_ ?_ ?_ hx
    · rintro w ⟨a, ha, hw⟩ z hz
      exact bounded_mul hJ ha hw hz
    · intro a z hz j b hb
      rw [← mul_assoc (algebraMap L C b), ← map_mul]
      exact hz j _ (Ideal.mul_mem_right _ _ hb)
    · intro u v _ _ hu hv z hz j b hb
      obtain ⟨a, ha⟩ := hu z hz j b hb
      obtain ⟨c, hc⟩ := hv z hz j b hb
      exact ⟨a + c, by rw [add_mul, mul_add, mul_add, ha, hc, map_add]⟩
    · intro u v _ _ hu hv z hz
      rw [mul_assoc]
      exact hu _ (hv z hz)
  have ho : bounded p n J (1 : C) := by
    intro j b _
    exact ⟨(p : L) ^ (2 * (n - j)) * b, by rw [mul_one, map_mul, map_pow, map_natCast]⟩
  simpa only [Nat.sub_zero, map_one, one_mul, mul_one] using h 1 ho 0 1 (by rw [pow_zero, Ideal.one_eq_top]; trivial)

variable [IsAdicComplete (pI(p, L)) L]

/-- The common denominator embeds the lattice into the image of the coefficient
ring. This also works if some coefficients vanish in the localization. -/
private theorem complete_of_bound [IsNoetherianRing L] (K : Subalgebra L C) (d : ℕ)
    (hd : IsUnit (d : C)) (hb : ∀ x : K, ∃ y, (d : C) * (x : C) = algebraMap L C y) :
    IsAdicComplete (pI(p, K)) K := by
  let f := Algebra.linearMap L C
  let g := (d : L) • K.val.toLinearMap
  have hg (x : K) : g x = (d : C) * (x : C) := by
    rw [LinearMap.smul_apply, Algebra.smul_def, map_natCast]
    rfl
  have hin (x : K) : g x ∈ LinearMap.range f := by
    obtain ⟨y, hy⟩ := hb x
    exact ⟨y, hy.symm.trans (hg x).symm⟩
  have hf : Module.Finite L (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hfin : Module.Finite L K := by
    apply Module.Finite.of_injective (g.codRestrict _ hin)
    intro x y hxy
    have he : g x = g y := congrArg Subtype.val hxy
    rw [hg, hg] at he
    exact Subtype.ext (hd.mul_left_cancel he)
  have h : IsAdicComplete ((pI(p, L)).map (algebraMap L K)) K :=
    (IsAdicComplete.map_algebraMap_iff (pI(p, L)) K).mpr
    (IsAdicComplete.of_finite (pI(p, L)) K)
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

/-- A finite complete lattice in which every element of J becomes a
multiple of p², with a single denominator bound for the whole lattice. -/
public theorem rescale_ideal [IsNoetherianRing L] (hp : IsUnit (p : C))
    {J : Ideal L} (hJ : J ^ n = ⊥) :
    ∃ K : Subalgebra L C, IsAdicComplete (pI(p, K)) K ∧ IsRegular (p : K) ∧
      (∀ a ∈ J, ∃ z : K, algebraMap L K a = p * (p * z)) ∧
      ∀ z : K, ∃ a : L, (p : C) ^ (2 * n) * z.val = algebraMap L C a := by
  let S := {z : C | ∃ a ∈ J, (p : C) ^ 2 * z = algebraMap L C a}
  let K := Algebra.adjoin L S
  have hb (z : K) := bounded_adjoin p hJ z.property
  refine ⟨K, complete_of_bound K (p ^ (2 * n)) ?_ ?_, ?_, ?_, hb⟩
  · rw [Nat.cast_pow]
    exact hp.pow _
  · rw [Nat.cast_pow]
    exact hb
  · apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro x y hxy
    apply Subtype.ext
    apply hp.mul_left_cancel
    have he := congrArg K.val hxy
    rw [map_mul, map_mul, map_natCast] at he
    exact he
  · intro a ha
    obtain ⟨z, hz⟩ := (hp.pow 2).dvd (a := algebraMap L C a)
    let w : K := ⟨z, Algebra.subset_adjoin (show z ∈ S from ⟨a, ha, hz.symm⟩)⟩
    refine ⟨w, Subtype.ext ?_⟩
    change algebraMap L C a = K.val (p * (p * w))
    rw [map_mul, map_mul, map_natCast, hz, pow_two, mul_assoc]
    rfl

end Masullo.ADII.Scholze.MixedTriple
