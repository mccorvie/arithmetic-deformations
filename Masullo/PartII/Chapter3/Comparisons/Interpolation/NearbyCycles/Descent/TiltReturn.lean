module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAdjust
import Mathlib.Algebra.Divisibility.Prod

/-! Complete II.3.8.4.1. Reflecting a patched primitive from
the two charts in the target degree. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action
attribute [local instance] Row.ring

variable {p : ℕ} [hp : Fact p.Prime] {X Y Z W : Row.{u} p}
    {z : X.X.A} {t q : ℕ} {x : X.B}

open TiltSpread

private theorem joint {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {i : R →+* A} {j : R →+* B} (h : Joint i j) (d : R) :
    ArcUntilt.Covers d (i.prod j) := by
  intro V _ _ _ _ ρ _ _
  rcases h V ρ with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      a.comp (RingHom.fst A B), Function.injective_id, inferInstance, ha⟩
  · exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      a.comp (RingHom.snd A B), Function.injective_id, inferInstance, ha⟩

private theorem target {u : Link X Y}
    (h : Solves Y (u.h.g z) t q (u.l x)) :
    u.h.g X.a ^ (3*q) ∣ u.h.g (X.δ x - X.a ^ t * z ^ q) := by
  rw [u.map_a, map_sub, ← u.natural, map_mul, map_pow, u.map_a, map_pow]
  exact h

include hp in
/-- An approximation in the two charts with the same representative
yields one over the base, paying three orders before the final power. -/
public theorem descend {i : Link X Y} {j : Link X Z} {k K : ℕ}
    (h : Joint i.h.g j.h.g) (ht : (3+t)*K < p^k)
    (h₁ : Solves Y (i.h.g z) t (p^k) (i.l x))
    (h₂ : Solves Z (j.h.g z) t (p^k) (j.l x)) :
    ∃ n v : ℕ, v*K < p^n ∧ X.a ^ v * z ^ p^n ∈ residual X.X.d X.X.U (3*p^n) := by
  have hh : (i.h.g.prod j.h.g) X.a ^ (3*p^k) ∣
      (i.h.g.prod j.h.g) (X.δ x - X.a ^ t * z ^ p^k) :=
    prod_dvd_iff.mpr ⟨target (u := i) h₁, target (u := j) h₂⟩
  obtain ⟨r, hr⟩ := reflect p (joint h _) hh
  refine ⟨k+r, (3+t)*p^r, ?_, mem_residual.mpr ⟨_,
    (X.image _).mpr ⟨(X.b^3*x)^p^r, rfl⟩, ?_⟩⟩
  · rw [Nat.mul_right_comm, pow_add]
    exact Nat.mul_lt_mul_of_pos_right ht (pow_pos hp.out.pos _)
  rcases subsingleton_or_nontrivial X.X.A with hA | hA
  · exact ⟨0, Subsingleton.elim _ _⟩
  let : CharP X.X.A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr X.X.charA
  rw [mul_sub, sub_pow_char_pow, ← mul_assoc (X.a ^ 3) (X.a ^ t), ← pow_add,
    mul_pow (_ ^ (3+t)), ← pow_mul, ← pow_mul, Nat.mul_assoc, ← pow_add p k r] at hr
  rw [X.power, X.linear_pow]
  exact hr

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
