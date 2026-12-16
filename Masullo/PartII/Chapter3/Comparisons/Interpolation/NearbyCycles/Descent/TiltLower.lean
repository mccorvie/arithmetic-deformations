module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltReturn

/-! Complete II.3.8.4.1. Overlap corrections from an
approximation in the preceding cochain degree. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action
attribute [local instance] Row.ring

variable {p : ℕ} [hp : Fact p.Prime] {X Y Z W : Row.{u} p}
    {z : X.X.A} {t q : ℕ} {x : X.B}

/-- A cocycle on the overlap is approximated by the difference of
closed cochains from the two sides, at any specified scale. -/
@[expose] public def Lower (a : Link Y W) (b : Link Z W) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ e, W.a ^ (3*q) ∣ W.δ e → ∀ K : ℕ,
    ∃ (r s : ℕ) (u : Y.B) (v : Z.B), s*K < p^r ∧ Y.δ u = 0 ∧ Z.δ v = 0 ∧
      W.b ^ (3*(q*p^r)) ∣ (a.l u - b.l v) - W.b ^ s * e ^ p^r

/-- The preceding degree suffices if its boundaries split into
differences of closed cochains. Raising the parameter to q gives
precision 3q, and tightening the loss by q compensates for the change. -/
public theorem lower_of_approx {R : Type u} [CommRing R] [Algebra R W.B]
    {d : R} {V : Submodule R W.B} {a : Link Y W} {b : Link Z W}
    (hd : algebraMap R W.B d = W.b)
    (hs : ∀ c ∈ V, ∃ u v, Y.δ u = 0 ∧ Z.δ v = 0 ∧ a.l u - b.l v = c)
    (h : ∀ q : ℕ, 0 < q → ∀ e, W.a ^ (3*q) ∣ W.δ e → Approx p (d^q) V e) :
    Lower a b := by
  intro q hq e he K
  obtain ⟨r, s, hst, h₁⟩ := h q hq e he (q*K)
  obtain ⟨c, hc, h₂⟩ := mem_residual.mp h₁
  obtain ⟨u, v, hu, hv, rfl⟩ := hs c hc
  refine ⟨r, q*s, u, v, ?_, hu, hv, ?_⟩
  · rwa [Nat.mul_comm q s, Nat.mul_assoc]
  rw [map_pow, hd, ← pow_mul, ← pow_mul, ← Nat.mul_assoc, Nat.mul_comm q 3,
    Nat.mul_assoc] at h₂
  exact h₂

include hp in
/-- At the augmentation, the differential is the covering map. Direct
divisibility reflection gives the overlap condition with zero corrections. -/
public theorem lower_of_cover {a : Link Y W} {b : Link Z W}
    (f : W.B →+* W.X.A) (hf : ArcUntilt.Covers W.b f)
    (he : f W.b = W.a) (hδ : ∀ x, W.δ x = f x) : Lower a b := by
  intro q _ e h K
  rw [hδ, ← he, ← map_pow] at h
  obtain ⟨r, s, ht, hv⟩ := reflect_factor p hf (dvd_refl _) h K
  refine ⟨r, s, 0, 0, ht, map_zero _, map_zero _, ?_⟩
  rw [map_zero, map_zero, sub_zero, zero_sub, dvd_neg, ← Nat.mul_assoc, pow_mul]
  exact hv

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
