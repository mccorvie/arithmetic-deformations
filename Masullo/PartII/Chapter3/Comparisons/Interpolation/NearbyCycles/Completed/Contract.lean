module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import Mathlib.Algebra.CharP.Lemmas

/-! Complete II.3.8.4.1. The contraction in Bhatt–Scholze, Lemma 9.2,
on a principal ideal. Derived completeness suffices even without separatedness. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed

open TauCeti
variable {p : ℕ} {R : Type*} [CommRing R]

/-- Subtracting pth powers works also in the zero ring. -/
public theorem power_sub (hp : p.Prime) (hz : (p : R) = 0) (x y : R) :
    (x - y)^p = x^p - y^p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (x - y) y
  rw [hz, zero_mul, zero_mul, zero_mul, add_zero, sub_add_cancel] at hr
  exact eq_sub_of_add_eq hr.symm

private theorem step (hp : p.Prime) (t : R) :
    ∃ w : ℕ → R, t * w 0 = t^(p-1) ∧ ∀ n, t * w (n+1) = w n * t^p := by
  refine ⟨fun n => t^(p-2) * (t^(p-1))^n, ?_, ?_⟩
  · dsimp only
    have eqn : p - 2 + 1 = p - 1 := by have := hp.one_lt; omega
    rw [pow_zero, mul_one, ← pow_succ', eqn]
  · intro n
    dsimp only
    rw [pow_succ _ n, ← mul_assoc (t^(p-2)), mul_left_comm t, ← pow_succ',
      Nat.sub_add_cancel hp.pos]

private theorem contract (hp : p.Prime) (hz : (p : R) = 0)
    {t : R} (h : Function.Bijective (telescope R t)) (x : R) :
    ∃ y : R, t * x = t * y - (t * y)^p := by
  obtain ⟨w, hw, hs⟩ := step hp t
  let b : ℕ → R := Nat.rec x (fun n a => w n * a^p)
  obtain ⟨c, hc⟩ := h.surjective b
  have eqn (n : ℕ) : c n - t * c (n+1) = b n := by
    simpa only [telescope_apply, smul_eq_mul] using congrFun hc n
  have he : (fun n => c (n+1)) = (fun n => w n * (c n)^p) := by
    apply h.injective
    funext n
    rw [telescope_apply,telescope_apply,smul_eq_mul,smul_eq_mul]
    change c (n+1) - t * c (n+2) = w n * c n ^ p - t * (w (n+1) * c (n+1)^p)
    rw [eqn (n+1), ← mul_assoc, hs, mul_assoc, ← mul_sub, ← mul_pow, ← power_sub hp hz, eqn]
  refine ⟨c 0, ?_⟩
  have h₀ : c 0 - t * c 1 = x := eqn 0
  have h₁ : c 1 = w 0 * c 0^p := congrFun he 0
  rw [← h₀, h₁, ← mul_assoc t, hw, mul_sub, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hp.pos, mul_pow]

/-- The two properties of the open ideal used in the Laurent calculation.
They pass to filtered unions even if the union is incomplete. -/
@[expose] public def Contracts (p : ℕ) (t : R) : Prop :=
  (∀ x : R, ∃ y : R, t * x = t * y - (t * y)^p) ∧
  ∀ x : R, IsUnit (1 - (t * x)^(p-1))

/-- Frobenius contracts the open ideal in every derived complete ring. -/
public theorem contracts_of_complete (hp : p.Prime) (hz : (p : R) = 0)
    {t : R} (h : IsDerivedComplete (Ideal.span {t}) R) : Contracts p t := by
  refine ⟨contract hp hz (h.bijective (Ideal.mem_span_singleton_self t)), fun x => ?_⟩
  have h₁ : (t * x)^(p-1) ∈ Ideal.span {t} :=
    Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t))
      _ (Nat.sub_pos_of_lt hp.one_lt)
  simpa only [smul_eq_mul, mul_one] using h.isUnit_one_sub_smul h₁ (1 : R)

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
