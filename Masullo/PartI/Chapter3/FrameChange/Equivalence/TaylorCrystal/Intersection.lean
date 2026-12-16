module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Flat.Extensions

/-! Complete I.3.5.7, p. 112. Flatness of a possibly infinite
triangular presentation via the ideal intersection criterion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
variable {B : Type} [CommRing B]

private theorem grow (J L : Ideal B) (r : B) (h : L ⊓ J ≤ J * L)
    (hr : IsRegular (Ideal.Quotient.mk (J ⊔ L) r)) :
    (Ideal.span {r} ⊔ L) ⊓ J ≤ J * (Ideal.span {r} ⊔ L) := by
  let π := Ideal.Quotient.mk (J ⊔ L)
  rintro _ ⟨hx, hx'⟩
  obtain ⟨z, hz, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have hz : π c = 0 := by
    apply hr.left
    change π r * π c = π r * 0
    rw [mul_zero, ← map_mul]
    have he : r * c + b ∈ J ⊔ L := Ideal.mem_sup_left hx'
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (by simpa only [add_sub_cancel_right] using (J ⊔ L).sub_mem he (Ideal.mem_sup_right hb))
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [mul_add, add_assoc] at hx' ⊢
  have hJ : r * t + b ∈ J := (J.add_mem_iff_right (J.mul_mem_left r hs)).mp hx'
  apply Ideal.add_mem
  · rw [mul_comm r s]
    exact Ideal.mul_mem_mul hs (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  · exact Ideal.mul_mono_right (le_sup_right : L ≤ Ideal.span {r} ⊔ L)
      (h ⟨L.add_mem (L.mul_mem_left _ ht) hb, hJ⟩)

variable {ι : Type} (r : ι → B) (rank : ι → ℕ)

private theorem intersection {A : Type} [CommRing A] [Algebra A B]
    {κ : Type} (f : κ → Ideal A) (reg : ∀ (I : κ) (s : Finset ι) (i : ι), i ∉ s → (∀ j ∈ s, rank j ≤ rank i) →
      (∀ J : κ, Ideal.span (r '' (s : Set ι)) ⊓ (f J).map (algebraMap A B) ≤
        (f J).map (algebraMap A B) * Ideal.span (r '' (s : Set ι))) →
      IsRegular (Ideal.Quotient.mk ((f I).map (algebraMap A B) ⊔
        Ideal.span (r '' (s : Set ι))) (r i))) (I : κ) :
    Ideal.span (Set.range r) ⊓ (f I).map (algebraMap A B) ≤
      (f I).map (algebraMap A B) * Ideal.span (Set.range r) := by
  classical
  let L (s : Finset ι) := Ideal.span (r '' (s : Set ι))
  have aux (s : Finset ι) (J : κ) :
      L s ⊓ (f J).map (algebraMap A B) ≤ (f J).map (algebraMap A B) * L s := by
    induction s using Finset.strongInductionOn generalizing J
    rename_i s ih
    rcases s.eq_empty_or_nonempty with h | h
    · simp only [h, L, Finset.coe_empty, Set.image_empty, Ideal.span_empty, bot_inf_eq, bot_le]
    obtain ⟨i, hi, hm⟩ := Finset.exists_max_image s rank h
    let t := s.erase i
    have he : L s = Ideal.span {r i} ⊔ L t := by
      conv_lhs => rw [← Finset.insert_erase hi]
      unfold L
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    rw [he]
    exact grow ((f J).map (algebraMap A B)) (L t) (r i) (ih t (Finset.erase_ssubset hi) J)
      (reg J t i (Finset.notMem_erase _ _) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
        (ih t (Finset.erase_ssubset hi)))
  rintro x ⟨hx,hj⟩
  obtain ⟨s, hs, hx⟩ := Submodule.mem_span_finite_of_mem_span hx
  choose f hf using (fun z : ↥s => hs z.property)
  let t := s.attach.image f
  have ht : (s : Set B) ⊆ r '' (t : Set ι) := fun z hz =>
    ⟨f ⟨z,hz⟩, Finset.mem_image.mpr ⟨⟨z,hz⟩, Finset.mem_attach _ _, rfl⟩, hf ⟨z,hz⟩⟩
  exact Ideal.mul_mono_right (Ideal.span_mono (Set.image_subset_range r (t : Set ι)))
    (aux t I ⟨Ideal.span_mono ht hx, hj⟩)

/-- A fixed coefficient ideal only needs regularity on that fibre. -/
theorem intersection_of_prefixes {A : Type} [CommRing A] [Algebra A B]
    (I : Ideal A)
    (reg : ∀ (s : Finset ι) (i : ι), i ∉ s → (∀ j ∈ s, rank j ≤ rank i) →
      IsRegular (Ideal.Quotient.mk (I.map (algebraMap A B) ⊔
        Ideal.span (r '' (s : Set ι))) (r i))) :
    Ideal.span (Set.range r) ⊓ I.map (algebraMap A B) ≤
      I.map (algebraMap A B) * Ideal.span (Set.range r) :=
  intersection r rank (fun _ : Unit => I) (fun _ s i hi hs _ => reg s i hi hs) ()

/-- Universal regularity after scalar quotients suffices even with
infinitely many equations. No noetherian hypothesis is needed. -/
theorem flat_of_prefixes {A : Type} [CommRing A] [Algebra A B] [Module.Flat A B]
    (reg : ∀ (I : Ideal A) (s : Finset ι) (i : ι), i ∉ s → (∀ j ∈ s, rank j ≤ rank i) →
      (∀ J : Ideal A, Ideal.span (r '' (s : Set ι)) ⊓ J.map (algebraMap A B) ≤
        J.map (algebraMap A B) * Ideal.span (r '' (s : Set ι))) →
      IsRegular (Ideal.Quotient.mk (I.map (algebraMap A B) ⊔
        Ideal.span (r '' (s : Set ι))) (r i))) :
    Module.Flat A (B ⧸ Ideal.span (Set.range r)) := by
  let L := Ideal.span (Set.range r)
  let f := L.mkQ.restrictScalars A
  apply Module.Flat.of_surjective_of_ker_inf_smul_top_le f (Submodule.mkQ_surjective L)
  intro I _
  have he : LinearMap.ker f = L.restrictScalars A := by
    rw [show f = L.mkQ.restrictScalars A from rfl, LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
  rw [he, Ideal.smul_top_eq_map, ← Ideal.smul_restrictScalars, Ideal.smul_eq_mul]
  exact intersection r rank id reg I

end Masullo.ADII.Scholze.TaylorCrystal.Relative
