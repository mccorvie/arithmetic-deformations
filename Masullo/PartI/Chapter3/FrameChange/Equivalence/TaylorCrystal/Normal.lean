module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Probe
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Complete I.3.5.7, p. 112. A linear section of a countable
triangular quotient by locally finite successive monic reduction. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial Filter
variable {ι A : Type} [CommRing A]
local notation "P" => MvPolynomial ι A

private def run (t : ℕ → P →ₗ[A] P) : ℕ → P →ₗ[A] P
  | 0 => LinearMap.id
  | n+1 => (run t n).comp (t n)

private theorem eventual (t : ℕ → P →ₗ[A] P) (x : P)
    (hx : ∀ᶠ n in atTop, t n x = x) :
    ∃ y : P, ∀ᶠ n in atTop, run t n x = y := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hx
  refine ⟨run t m x, eventually_atTop.2 ⟨m, ?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [run, LinearMap.comp_apply, hm n hn, ih]

private theorem split_of_operators (r : ι → P) (t : ℕ → P →ₗ[A] P)
    (he : ∀ x : P, ∀ᶠ n in atTop, t n x = x)
    (hk : ∀ (i : ι) (x : P), ∀ᶠ n in atTop, run t n (r i * x) = 0)
    (hs : ∀ n (x : P), t n x - x ∈ Ideal.span (Set.range r)) :
    ∃ u : P →ₗ[A] P, (∀ x ∈ Ideal.span (Set.range r), u x = 0) ∧
      ∀ x, u x - x ∈ Ideal.span (Set.range r) := by
  choose v hv using fun x => eventual t x (he x)
  let u : P →ₗ[A] P := {
    toFun := v
    map_add' := fun x y => by
      obtain ⟨n,h,hx,hy⟩ := ((hv (x+y)).and ((hv x).and (hv y))).exists
      rw [← h, map_add, hx, hy]
    map_smul' := fun a x => by
      obtain ⟨n,h,hx⟩ := ((hv (a • x)).and (hv x)).exists
      rw [← h, map_smul, hx, RingHom.id_apply] }
  refine ⟨u, ?_, ?_⟩
  · have h (x : P) (hx : x ∈ Ideal.span (Set.range r)) (a : P) : u (x * a) = 0 := by
      induction hx using Submodule.span_induction generalizing a with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        obtain ⟨n,h₁,h₂⟩ := ((hv (r i * a)).and (hk i a)).exists
        exact h₁.symm.trans h₂
      | zero => rw [zero_mul, map_zero]
      | add x y _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
      | smul c x _ h => rw [smul_eq_mul, mul_comm c, mul_assoc]; exact h _
    intro x hx
    simpa only [mul_one] using h x hx 1
  · intro x
    obtain ⟨n,hn⟩ := (hv x).exists
    change v x - x ∈ _
    rw [← hn]
    clear hn
    induction n generalizing x with
    | zero => rw [run, LinearMap.id_apply, sub_self]; exact Ideal.zero_mem _
    | succ n ih =>
      rw [run, LinearMap.comp_apply, ← sub_add_sub_cancel _ (t n x) x]
      exact Ideal.add_mem _ (ih _) (hs n x)

private theorem bounded (rank : ι → ℕ) (x : P) :
    ∀ᶠ n in atTop, ∀ i, rank i = n → probe A i x = Polynomial.C x := by
  induction x using MvPolynomial.induction_on with
  | C a => exact Eventually.of_forall fun _ _ _ => probe_C _ _
  | add x y hx hy =>
    filter_upwards [hx,hy] with n hx hy i hi
    rw [map_add, hx i hi, hy i hi, map_add]
  | mul_X x j hx =>
    filter_upwards [hx, eventually_gt_atTop (rank j)] with n hx hn i hi
    rw [map_mul, hx i hi, probe_other _ _ (by rintro rfl; exact hn.ne hi), map_mul]

/-- An infinite family of triangular equations, monic up to a unit
in successive distinct variables, has a split module quotient. -/
theorem split_triangular (r : ι → P) (rank : ι → ℕ) (hin : Function.Injective rank)
    (hprev : ∀ i j, rank i < rank j → probe A j (r i) = Polynomial.C (r i))
    (hm : ∀ i, ∃ f : Polynomial P, f.Monic ∧ 0 < f.degree ∧
      f ∣ probe A i (r i) ∧ probe A i (r i) ∣ f) :
    ∃ u : P →ₗ[A] P, (∀ x ∈ Ideal.span (Set.range r), u x = 0) ∧
      ∀ x, u x - x ∈ Ideal.span (Set.range r) := by
  classical
  choose f hf hd h₁ h₂ using hm
  let t : ℕ → P →ₗ[A] P := fun n =>
    if h : ∃ i, rank i = n then remainder h.choose (f h.choose) else LinearMap.id
  have ht (i : ι) : t (rank i) = remainder i (f i) := by
    have h : ∃ j, rank j = rank i := ⟨i,rfl⟩
    rw [show t (rank i) = _ from dite_eq_left h, hin h.choose_spec]
  refine split_of_operators r t ?_ ?_ ?_
  · intro x
    filter_upwards [bounded rank x] with n hn
    by_cases h : ∃ i, rank i = n
    · obtain ⟨i,rfl⟩ := h
      rw [ht]
      exact remainder_id _ _ (hf i) (hd i) _ (hn i rfl)
    · exact LinearMap.congr_fun (show t n = LinearMap.id from dite_eq_right h) x
  · intro i x
    filter_upwards [eventually_ge_atTop (rank i + 1)] with n hn
    induction n, hn using Nat.le_induction generalizing x with
    | base =>
      rw [run, LinearMap.comp_apply, ht, remainder_zero _ _ (hf i) _ (h₁ i), map_zero]
    | succ n hn ih =>
      rw [run, LinearMap.comp_apply]
      by_cases h : ∃ j, rank j = n
      · obtain ⟨j,rfl⟩ := h
        rw [ht, remainder_mul _ _ _ _ (hprev i j hn)]
        exact ih _
      · rw [show t n = LinearMap.id from dite_eq_right h]
        exact ih _
  · intro n x
    by_cases h : ∃ i, rank i = n
    · obtain ⟨i,rfl⟩ := h
      rw [ht]
      obtain ⟨z,hz⟩ := remainder_sub _ _ _ (h₂ i) x
      rw [hz]
      exact Ideal.mul_mem_right z _ (Ideal.subset_span (Set.mem_range_self i))
    · rw [show t n = LinearMap.id from dite_eq_right h, LinearMap.id_apply, sub_self]
      exact Ideal.zero_mem _

end Masullo.ADII.Scholze.TaylorCrystal.Relative
