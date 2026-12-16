module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.PrismTilt
public import Mathlib.Algebra.Polynomial.Monic

/-! Complete II.3.8.4.1. The equation needed for Laurent approximation
can be tested directly on the common residue ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Absolute
open Polynomial TauCeti

private theorem residue {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (h : ∀ f : R[X], f.Monic → 1 ≤ f.natDegree → ∃ z, f.eval z = 0)
    (a b : R) : ∃ z : R, a * z - z ^ p - b = 0 := by
  cases subsingleton_or_nontrivial R with
  | inl hR => exact ⟨0, Subsingleton.elim _ _⟩
  | inr hR =>
    let g : R[X] := C a * X - C b
    have hn : g.natDegree < p := by
      apply lt_of_le_of_lt _ hp.one_lt
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simpa only [pow_one] using natDegree_C_mul_X_pow_le a 1
      · simp
    have hd : g.natDegree < (X ^ p : R[X]).natDegree := by rwa [natDegree_X_pow]
    obtain ⟨z, hz⟩ := h (X^p - g) (monic_X_pow_sub (by
      simpa only [degree_X_pow] using degree_lt_degree hd)) (by
        rw [natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_pow]
        exact hp.pos)
    simp only [g, eval_sub, eval_pow, eval_X, eval_mul, eval_C, sub_eq_zero] at hz
    exact ⟨z, by rw [hz, sub_sub_cancel, sub_self]⟩

variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})

/-- The common residue ring is simultaneously B/p and (T/p)/(e).
A monic root property on B/p solves the scaled equation modulo e. -/
public theorem root_mod
    (h : ∀ f : (ModP (T ⧸ P.ideal) p)[X], f.Monic → 1 ≤ f.natDegree → ∃ z, f.eval z = 0)
    (a b : ModP T p) : ∃ z : ModP T p, π D.gen ∣ a * z - z ^ p - b := by
  let J := P.ideal.map π
  let q := Ideal.Quotient.mk J
  let e := PrismTilt.swap P
  obtain ⟨y, hy⟩ := residue hp.out h (e (q a)) (e (q b))
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (e.symm y)
  have he : e (q z) = y := by
    change e (Ideal.Quotient.mk J z) = y
    rw [hz, e.apply_symm_apply]
  have hJ : a * z - z ^ p - b ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    change e (q _) = e 0
    simp only [map_zero, map_sub, map_mul, map_pow, he, hy]
  rw [show J = Ideal.span {π D.gen} by
    dsimp only [J]
    rw [D.ideal_eq, Ideal.map_span, Set.image_singleton]] at hJ
  exact ⟨z, Ideal.mem_span_singleton.mp hJ⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Absolute
