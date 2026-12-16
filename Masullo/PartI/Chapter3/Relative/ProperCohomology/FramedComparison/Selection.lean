module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Test

/-! Complete I.3.5.5.1. Restrict the calculation for the full starred
block to an ordered subset of the coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

variable {e m : ℕ} {X Y X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] (a : Fin e ↪o Fin m)
local notation "I[" n "]" => Fin n ↪o Fin e
local notation "J[" n "]" => Fin n ↪o Fin m

section
variable {n : ℕ}

private def expandForm (j : Y →+ Y') (x : I[n] → Y) (k : J[n]) : Y' := by
  classical
  exact if h : ∃ i : I[n], i.trans a = k then j (x h.choose) else 0

private theorem expandForm_apply (j : Y →+ Y') (x : I[n] → Y) (i : I[n]) :
    expandForm a j x (i.trans a) = j (x i) := by
  have h : ∃ k : I[n], k.trans a = i.trans a := ⟨i,rfl⟩
  rw [expandForm, dite_eq_left h]
  have he : h.choose = i := by
    apply DFunLike.ext; intro l
    exact a.injective (DFunLike.congr_fun h.choose_spec l)
  rw [he]

private theorem omitted (k : J[n+1]) (hk : ¬ ∃ i : I[n+1], i.trans a = k) (u : Fin (n+1))
    (h : ∃ i : I[n], i.trans a = u.succAboveOrderEmb.trans k) :
    ∀ i, a i ≠ k u := by
  rintro i hi
  obtain ⟨r,hr⟩ := h
  have h' (b : Fin (n+1)) : ∃ c, a c = k b := by
    by_cases hb : b = u
    · exact ⟨i,hb.symm ▸ hi⟩
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hb
    exact ⟨r l,DFunLike.congr_fun hr l⟩
  choose f hf using h'
  have hm : StrictMono f := by
    intro s t hst
    rw [← a.lt_iff_lt, hf, hf]
    exact k.strictMono hst
  exact hk ⟨OrderEmbedding.ofStrictMono f hm, by apply DFunLike.ext; intro l; exact hf l⟩

private theorem diff_expand (D : Fin e → Y → Y) (D' : Fin m → Y' →+ Y') (j : Y →+ Y')
    (hd : ∀ i x, j (D i x) = D' (a i) (j x))
    (hz : ∀ k, (∀ i, a i ≠ k) → ∀ x, D' k (j x) = 0)
    (x : I[n] → Y) (k : J[n+1]) :
    diff (fun i => D' i) n (expandForm a j x) k = expandForm a j (diff D n x) k := by
  by_cases hk : ∃ i : I[n+1], i.trans a = k
  · obtain ⟨i,rfl⟩ := hk
    rw [expandForm_apply, diff, diff, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_zsmul, hd]
    exact congrArg (fun y => (-1 : ℤ)^u.val • D' (a (i u)) y)
      (expandForm_apply a j x (u.succAboveOrderEmb.trans i))
  rw [expandForm, dite_eq_right hk, diff]
  apply Finset.sum_eq_zero
  intro u _
  by_cases h : ∃ i : I[n], i.trans a = u.succAboveOrderEmb.trans k
  · obtain ⟨i,hi⟩ := h
    rw [← hi, expandForm_apply, hz _ (omitted a k hk u ⟨i,hi⟩), smul_zero]
  · rw [expandForm, dite_eq_right h, map_zero, smul_zero]

private theorem diff_project (D : Fin e → Y → Y) (D' : Fin m → Y' → Y') (q : Y' →+ Y)
    (hd : ∀ i x, q (D' (a i) x) = D i (q x)) (x : J[n] → Y') (i : I[n+1]) :
    diff D n (fun k => q (x (k.trans a))) i = q (diff D' n x (i.trans a)) := by
  rw [diff, diff, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^u.val • ·) (hd (i u) _).symm

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A split inclusion of
augmented coefficient rings gives a retract on the selected exterior
symbols when all the omitted derivatives annihilate the included ring. -/
theorem fibreExact_select {f : X → Y} {D : Fin e → Y → Y} {u : X → X} {v : Y → Y}
    {f' : X' → Y'} (D' : Fin m → Y' →+ Y') {u' : X' → X'} (v' : Y' →+ Y')
    (p : X' →+ X) (q : Y' →+ Y) (i : X →+ X') (j : Y →+ Y')
    (hi : ∀ x, p (i x) = x) (hj : ∀ y, q (j y) = y)
    (hpu : ∀ x, p (u' x) = u (p x)) (hqv : ∀ x, q (v' x) = v (q x))
    (hjv : ∀ x, j (v x) = v' (j x))
    (hf : ∀ x, q (f' x) = f (p x)) (hf' : ∀ x, j (f x) = f' (i x))
    (hd : ∀ k x, q (D' (a k) x) = D k (q x)) (hd' : ∀ k x, j (D k x) = D' (a k) (j x))
    (hz : ∀ k, (∀ l, a l ≠ k) → ∀ x, D' k (j x) = 0)
    (h : FibreExact f' (fun k => D' k) u' v') : FibreExact f D u v := by
  have cyc {n : ℕ} (x : I[n] → Y) (hx : ∀ k, ∃ y, diff D n x k = v y) (k : J[n+1]) :
      ∃ y, diff (fun l => D' l) n (expandForm a j x) k = v' y := by
    rw [diff_expand a D D' j hd' hz]
    by_cases hk : ∃ l : I[n+1], l.trans a = k
    · obtain ⟨l,rfl⟩ := hk
      obtain ⟨y,hy⟩ := hx l
      exact ⟨j y,(expandForm_apply a j _ l).trans ((congrArg j hy).trans (hjv y))⟩
    · exact ⟨0, by rw [expandForm, dite_eq_right hk, map_zero]⟩
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨y,hy⟩
    obtain ⟨z,hz⟩ := h.1 (i x) ⟨j y, (hf' x).symm.trans ((congrArg j hy).trans (hjv _))⟩
    exact ⟨p z, (hpu z).symm.trans ((congrArg p hz).trans (hi x))⟩
  · intro x hx
    obtain ⟨z,hz⟩ := h.2.1 _ (cyc x hx)
    refine ⟨p z, fun k => ?_⟩
    obtain ⟨y,hy⟩ := hz (k.trans a)
    have hq := congrArg q hy
    rw [map_sub, hf, expandForm_apply, hj, hqv] at hq
    exact ⟨q y,hq⟩
  · intro n x hx
    obtain ⟨z,hz⟩ := h.2.2 n _ (cyc x hx)
    refine ⟨fun k => q (z (k.trans a)), fun k => ?_⟩
    obtain ⟨y,hy⟩ := hz (k.trans a)
    have hq := congrArg q hy
    rw [map_sub, ← diff_project a D _ q hd, expandForm_apply, hj, hqv] at hq
    exact ⟨q y,hq⟩

end Masullo.ADII.Scholze.RelativeTotal.Framed
