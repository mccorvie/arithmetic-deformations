module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Colon

/-! Complete I.3.5.7, p. 112. Lift regularity of the relative equations
through nilpotent coefficient ideals by adjoining one scalar at a time. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {A ι : Type} [CommRing A]
local notation "P" => MvPolynomial ι A
local notation "j(" I ")" => Ideal.map (C (σ := ι) (R := A)) I

private theorem cancel {D : Type} [CommRing D] {J : Ideal D} {r y : D}
    (hr : IsRegular (Ideal.Quotient.mk J r)) (hy : r * y ∈ J) : y ∈ J := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hr.left
  exact (map_mul _ _ _).symm.trans
    ((Ideal.Quotient.eq_zero_iff_mem.mpr hy).trans (mul_zero _).symm)

private theorem colon_test (J : Ideal A) (d : A) (y : P) :
    C d * y ∈ j(J) ↔ y ∈ j(J.colon {d}) := by
  simp only [mem_map_C_iff, coeff_C_mul, Submodule.mem_colon_singleton, smul_eq_mul,
    mul_comm d]

private theorem mul_lift (L : Ideal P)
    (hL : ∀ J : Ideal A, L ⊓ j(J) ≤ j(J) * L) (J : Ideal A) (d : A) (y : P) :
    C d * y ∈ j(J) ⊔ L ↔ y ∈ j(J.colon {d}) ⊔ L := by
  constructor
  · intro hy
    obtain ⟨s,hs,t,ht,he⟩ := Submodule.mem_sup.mp hy
    have ht' : t ∈ j(J ⊔ Ideal.span {d}) := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, eq_sub_iff_add_eq'.mpr he]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
        (Ideal.mem_sup_left hs)
    have hm := hL _ (show t ∈ L ⊓ j(J ⊔ Ideal.span {d}) from ⟨ht,ht'⟩)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.sup_mul] at hm
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
    refine Submodule.mem_sup.mpr ⟨y - w, (colon_test J d _).mp ?_, w, hw, sub_add_cancel ..⟩
    rw [mul_sub, ← he, ← add_assoc, add_sub_cancel_right]
    exact Ideal.add_mem _ hs (Ideal.mul_le_left ha)
  · intro hy
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_, (colon_test J d _).mpr hs, _, L.mul_mem_left _ ht, rfl⟩

/-- Successive equations stay regular over nilpotent thickenings if
the preceding equations satisfy the ideal intersection identity. -/
theorem lift_regular (I : Ideal A) (hfg : I.FG) (hn : IsNilpotent I)
    (L : Ideal P) (hL : ∀ J : Ideal A, L ⊓ j(J) ≤ j(J) * L)
    (r : P) (hr : ∀ J : Ideal A, I ≤ J → IsRegular (Ideal.Quotient.mk (j(J) ⊔ L) r))
    (J : Ideal A) : IsRegular (Ideal.Quotient.mk (j(J) ⊔ L) r) := by
  classical
  have aux (n : ℕ) (J : Ideal A) (hj : I ^ n ≤ J) (y : P) (hy : r * y ∈ j(J) ⊔ L) :
      y ∈ j(J) ⊔ L := by
    induction n generalizing J with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top] at hj
      exact cancel (hr J (le_top.trans hj)) hy
    | succ n ih =>
      obtain ⟨s,hs⟩ := (show (I ^ n).FG from hfg.pow)
      have step (t : Finset A) (ht : t ⊆ s)
          (hm : y ∈ j(J ⊔ Ideal.span (t : Set A)) ⊔ L) : y ∈ j(J) ⊔ L := by
        induction t using Finset.induction_on with
        | empty => simpa only [Finset.coe_empty, Ideal.span_empty, sup_bot_eq] using hm
        | @insert d t _ hrec =>
          have hd : d ∈ I ^ n := by
            rw [← hs]
            exact Ideal.subset_span (ht (Finset.mem_insert_self _ _))
          let K := J ⊔ Ideal.span (t : Set A)
          have he : J ⊔ Ideal.span ((insert d t : Finset A) : Set A) = K ⊔ Ideal.span {d} := by
            rw [Finset.coe_insert, Ideal.span_insert, sup_comm (Ideal.span {d}), ← sup_assoc]
          rw [he, Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_right_comm] at hm
          obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
          obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hb
          have hh : r * (a + C d * w) ∈ j(K) ⊔ L :=
            (show j(J) ⊔ L ≤ j(K) ⊔ L from sup_le_sup (Ideal.map_mono le_sup_left) le_rfl) hy
          rw [mul_add, (Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ ha)), mul_left_comm] at hh
          have hi : I ≤ K.colon {d} := by
            intro z hz
            apply Submodule.mem_colon_singleton.mpr
            exact (show J ≤ K from le_sup_left) (hj (by rw [pow_succ']; exact Ideal.mul_mem_mul hz hd))
          have hw := cancel (hr _ hi) ((mul_lift L hL K d _).mp hh)
          exact hrec (fun _ hx => ht (Finset.mem_insert_of_mem hx))
            (Ideal.add_mem _ ha ((mul_lift L hL K d _).mpr hw))
      apply step s (Finset.Subset.refl _)
      rw [hs]
      exact ih _ le_sup_right ((show j(J) ⊔ L ≤ j(J ⊔ I ^ n) ⊔ L from sup_le_sup (Ideal.map_mono le_sup_left) le_rfl) hy)
  obtain ⟨n,hn⟩ := hn
  apply isLeftRegular_iff_isRegular.mp
  intro y z h
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk _ r * _ = Ideal.Quotient.mk _ r * _ at h
  apply Ideal.Quotient.eq.mpr
  exact aux n J (by rw [hn]; exact bot_le) _ (by rw [mul_sub, ← Ideal.Quotient.eq]; simpa only [map_mul] using h)

end Masullo.ADII.Scholze.TaylorCrystal.Relative
