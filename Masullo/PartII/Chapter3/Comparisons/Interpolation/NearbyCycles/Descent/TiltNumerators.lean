module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurFace

/-! Complete II.3.8.4.1. Transfer of exactness to additive maps on
Laurent sections, without imposing a choice of scalar action on the sections. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {R M N K L V W : Type u} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup K]
    [Module R M] [Module R N] [Module R K] [CommRing L] [CommRing V] [CommRing W]
    {d : R} {x : L} {y : V} {z : W} {a : M →+ L} {b : N →+ V} {c : K →+ W}
    {f : M →ₗ[R] N} {g : N →ₗ[R] K} {F : L →+ V} {G : V →+ W}

/-- Description of sections by bounded numerators, permitting torsion. -/
@[expose] public def Numerators (d : R) (x : L) (a : M →+ L) : Prop :=
  IsUnit x ∧ (∀ (n : ℕ) (m : M), a (d^n • m) = a m * x^n) ∧
    (∀ l : L, ∃ (n : ℕ) (m : M), l * x^n = a m) ∧
    ∀ m : M, a m = 0 → ∃ n : ℕ, d^n • m = 0

/-- A differential agrees with its integral model on numerators and
commutes with multiplication by the denominator. -/
@[expose] public def Represents (x : L) (y : V) (a : M →+ L) (b : N →+ V)
    (f : M →ₗ[R] N) (F : L →+ V) : Prop :=
  (∀ m, F (a m) = b (f m)) ∧ ∀ (n : ℕ) l, F (l * x^n) = F l * y^n

private theorem divide (hF : Represents x y a b f F) (hx : IsUnit x) (hy : IsUnit y)
    (v : V) (k : ℕ) (m : M) (hm : b (f m) = v * y^k) : ∃ l, F l = v := by
  obtain ⟨w, hw⟩ := (hx.pow k).exists_right_inv
  refine ⟨a m * w, (hy.pow k).mul_right_cancel ?_⟩
  rw [← hF.2, mul_assoc, mul_comm w, hw, mul_one, hF.1, hm]

/-- Killing integral cohomology by d gives exactness of the actual
maps on sections. A further power may be needed to close a numerator. -/
public theorem Numerators.exact (ha : Numerators d x a) (hb : Numerators d y b)
    (hc : Numerators d z c) (hF : Represents x y a b f F) (hG : Represents y z b c g G)
    (h : ∀ m, g (f m) = 0) (hk : ∀ n, g n = 0 → ∃ m, f m = d • n) :
    Function.Exact F G := by
  intro v
  constructor
  · intro hv
    obtain ⟨n, w, hw⟩ := hb.2.2.1 v
    have hw' : c (g w) = 0 := by rw [← hG.1, ← hw, hG.2, hv, zero_mul]
    obtain ⟨k, he⟩ := hc.2.2.2 _ hw'
    obtain ⟨m, hm⟩ := hk (d^k • w) (by rw [map_smul, he])
    refine divide hF ha.1 hb.1 v (n+(k+1)) m ?_
    rw [hm, smul_smul, ← pow_succ', hb.2.1, ← hw, mul_assoc, ← pow_add]
  · rintro ⟨l, rfl⟩
    obtain ⟨n, m, hm⟩ := ha.2.2.1 l
    apply (hc.1.pow n).mul_right_cancel
    rw [← hG.2, ← hF.2, hm, hF.1, hG.1, h, map_zero, zero_mul]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
