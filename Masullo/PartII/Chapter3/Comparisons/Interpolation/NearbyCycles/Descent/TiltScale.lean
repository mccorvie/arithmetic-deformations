module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltResidual

/-! Complete II.3.8.4.1. Synchronizing two Frobenius scales
with any prescribed precision and lower bound on the scale. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {d : R} {U : Submodule R A} {p : ℕ} [hp : Fact p.Prime] {z : A}

local notation "j" => algebraMap R A

/-- Increasing the loss at fixed scale preserves a congruence. -/
public theorem pad {k t r : ℕ} (h : j d ^ t * z ^ p^k ∈ residual d U (3*p^k))
    (ht : t ≤ r) : j d ^ r * z ^ p^k ∈ residual d U (3*p^k) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm t, pow_add, mul_assoc]
  exact pow_mem h _ _

include hp in
/-- The approximation holds at every sufficiently large Frobenius scale. -/
public theorem Approx.eventual (hz : Approx p d U z) (hU : Stable p U) (hpA : (p : A) = 0)
    (K : ℕ) : ∃ k : ℕ, ∀ m ≥ k, ∃ t : ℕ, t*K < p^m ∧
      j d ^ t * z ^ p^m ∈ residual d U (3*p^m) := by
  obtain ⟨k, t, ht, h⟩ := hz K
  refine ⟨k, ?_⟩
  intro m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hh := raise hU hpA h r
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc, ← pow_add] at hh
  refine ⟨t*p^r, ?_, hh⟩
  rw [Nat.mul_right_comm, pow_add]
  exact Nat.mul_lt_mul_of_pos_right ht (pow_pos hp.out.pos _)

include hp in
/-- Synchronize two approximations on possibly different charts. -/
public theorem sync {R' B : Type u} [CommRing R'] [CommRing B] [Algebra R' B]
    {e : R'} {V : Submodule R' B} {y : B}
    (hU : Stable p U) (hV : Stable p V) (ha : (p : A) = 0) (hb : (p : B) = 0)
    (hx : Approx p d U z) (hy : Approx p e V y) (K N : ℕ) :
    ∃ k t : ℕ, N < p^k ∧ t*K < p^k ∧ j d ^ t * z ^ p^k ∈ residual d U (3*p^k) ∧
      algebraMap R' B e ^ t * y ^ p^k ∈ residual e V (3*p^k) := by
  obtain ⟨k₁, h₁⟩ := hx.eventual hU ha K
  obtain ⟨k₂, h₂⟩ := hy.eventual hV hb K
  let k := k₁ + k₂ + N
  obtain ⟨t₁, ht₁, hx'⟩ := h₁ k (by unfold k; omega)
  obtain ⟨t₂, ht₂, hy'⟩ := h₂ k (by unfold k; omega)
  refine ⟨k, max t₁ t₂, ?_, ?_, pad hx' (le_max_left _ _), pad hy' (le_max_right _ _)⟩
  · exact lt_of_le_of_lt (by unfold k; omega : N ≤ k) ((Nat.lt_two_pow_self (n := k)).trans_le
      (Nat.pow_le_pow_left hp.out.two_le _))
  · rcases le_total t₁ t₂ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

include hp in
/-- Scaled liftability is additive, even when the initial choices of
approximation have different exponents. -/
public theorem Approx.add {y : A} (hx : Approx p d U z) (hy : Approx p d U y)
    (hU : Stable p U) (ha : (p : A) = 0) : Approx p d U (z+y) := by
  intro K
  obtain ⟨k, t, _, ht, h₁, h₂⟩ := sync hU hU ha ha hx hy K 0
  refine ⟨k, t, ht, ?_⟩
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (_ * _) (0 : A)]
    exact Submodule.zero_mem _
  let : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr ha
  rw [add_pow_char_pow, mul_add]
  exact Submodule.add_mem _ h₁ h₂

include hp in
/-- A finite sum of approximable terms is approximable. -/
public theorem sum {I : Type*} (s : Finset I) (x : I → A)
    (hU : Stable p U) (ha : (p : A) = 0) (hx : ∀ i, Approx p d U (x i)) :
    Approx p d U (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact of_residual p (Submodule.zero_mem _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i).add ih hU ha

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
