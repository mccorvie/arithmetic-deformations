module

public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-! Complete A.7.3.6, p. 578. Control of the full δ-orbit of a
fraction before evaluating in an infinitesimal neighbourhood. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open TauCeti DeltaRing

variable {A : Type*} [CommRing A] (p : ℕ) [DeltaRing p A]

private theorem correction (U : Subring A) {x y : A} (hx : x ∈ U) (hy : y ∈ U) :
    addCorrection p x y ∈ U := by
  rw [← show U.subtype (addCorrection p ⟨x,hx⟩ ⟨y,hy⟩) = addCorrection p x y from
    map_addCorrection U.subtype _ _]
  exact Subtype.property _

private theorem nat_mem (U : Subring A) (i : ℕ) : (i : A) ∈ U := by
  rw [← map_natCast U.subtype]
  exact (i : U).property

private def step (U : Subring A) : Subring A where
  carrier := {x | x ∈ U ∧ delta p x ∈ U}
  zero_mem' := ⟨U.zero_mem, by rw [delta_zero]; exact U.zero_mem⟩
  one_mem' := ⟨U.one_mem, by rw [delta_one]; exact U.zero_mem⟩
  neg_mem' := by
    rintro x ⟨hx,hd⟩
    refine ⟨U.neg_mem hx, ?_⟩
    rw [delta_neg]
    exact U.sub_mem (U.neg_mem hd) (correction p U hx (U.neg_mem hx))
  add_mem' := by
    rintro x y ⟨hx,hd⟩ ⟨hy,he⟩
    refine ⟨U.add_mem hx hy, ?_⟩
    rw [delta_add]
    exact U.add_mem (U.add_mem hd he) (correction p U hx hy)
  mul_mem' := by
    rintro x y ⟨hx,hd⟩ ⟨hy,he⟩
    refine ⟨U.mul_mem hx hy, ?_⟩
    rw [delta_mul]
    exact U.add_mem (U.add_mem (U.mul_mem (U.pow_mem hx _) he)
      (U.mul_mem (U.pow_mem hy _) hd)) (U.mul_mem (U.mul_mem (nat_mem U p) hd) he)

/-- Elements whose first n iterates, including the original value, lie in U. -/
def through (U : Subring A) : ℕ → Subring A
  | 0 => U
  | n+1 => step p (through U n)

variable {p} {U : Subring A} {n : ℕ} {x y : A}

theorem zero_iff : x ∈ through p U 0 ↔ x ∈ U := Iff.rfl

theorem succ_iff :
    x ∈ through p U (n+1) ↔ x ∈ through p U n ∧ delta p x ∈ through p U n := Iff.rfl

theorem from_iterates (h : ∀ i : ℕ, (delta p)^[i] x ∈ U) (n : ℕ) : x ∈ through p U n := by
  induction n generalizing x with
  | zero => exact h 0
  | succ n ih => exact succ_iff.mpr ⟨ih h, ih fun i => h (i+1)⟩

theorem to_iterate (h : x ∈ through p U n) : (delta p)^[n] x ∈ U := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih => exact ih (succ_iff.mp h).2

variable [hp : Fact p.Prime]

private theorem frobenius_through (h : ∀ n, x ∈ through p U n) (n : ℕ) :
    frobenius p A x ∈ through p U n := by
  rw [frobenius_apply]
  exact (through p U n).add_mem ((through p U n).pow_mem (h n) _)
    ((through p U n).mul_mem (nat_mem (through p U n) p) (succ_iff.mp (h (n+1))).2)

/-- To control the inverse of a δ-integral element it suffices to
control the inverses of its Frobenius translates. -/
theorem inverse (h : x * y = 1) (hx : ∀ n, x ∈ through p U n)
    (hy : ∀ i : ℕ, (frobenius p A)^[i] y ∈ U) (n : ℕ) : y ∈ through p U n := by
  induction n generalizing x y with
  | zero => exact hy 0
  | succ n ih =>
    have he : frobenius p A x * frobenius p A y = 1 := by rw [← map_mul, h, map_one]
    have hf := ih he (frobenius_through hx) (fun i => hy (i+1))
    have hg : delta p y = -(y ^ p * delta p x) * frobenius p A y := by
      have ht : frobenius p A x * delta p y = -(y ^ p * delta p x) := by
        have hd : delta p (x * y) = 0 := by rw [h, delta_one]
        rw [delta_mul] at hd
        rw [frobenius_apply]
        linear_combination hd
      rw [← ht, mul_right_comm, he, one_mul]
    refine succ_iff.mpr ⟨ih h hx hy, ?_⟩
    rw [hg]
    exact (through p U n).mul_mem ((through p U n).neg_mem ((through p U n).mul_mem
      ((through p U n).pow_mem (ih h hx hy) _) (succ_iff.mp (hx (n+1))).2)) hf

/-- Start with the divided powers obtained by repeatedly taking zᵖ/p.
All of them have integral δ-orbit whenever they themselves are
integral and the original element has integral δ-orbit. -/
theorem divisions (hr : IsUnit (p : A)) (c : ℕ → A)
    (hc : ∀ i, c i ^ p = p * c (i+1)) (h : ∀ i, c i ∈ U)
    (h₀ : ∀ n, c 0 ∈ through p U n) (n i : ℕ) : c i ∈ through p U n := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    let V := through p U n
    have hf (j : ℕ) : ∃ b ∈ V, frobenius p A (c j) = p * b := by
      induction j with
      | zero =>
        refine ⟨c 1 + delta p (c 0), V.add_mem (ih 1) (succ_iff.mp (h₀ (n+1))).2, ?_⟩
        rw [frobenius_apply, hc, mul_add]
      | succ j hj =>
        obtain ⟨b,hb,hφ⟩ := hj
        refine ⟨(p : A) ^ (p-2) * b ^ p,
          V.mul_mem (V.pow_mem (nat_mem V _) _) (V.pow_mem hb _), hr.mul_left_cancel ?_⟩
        have ht := congrArg (frobenius p A) (hc j)
        rw [map_mul, map_natCast, map_pow, hφ, mul_pow] at ht
        rw [← ht, ← mul_assoc (p : A) (_ ^ _) _, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_add,
          Nat.add_sub_of_le hp.out.two_le]
    obtain ⟨b,hb,he⟩ := hf i
    have hd : delta p (c i) = b - c (i+1) := by
      apply hr.mul_left_cancel
      rw [← frobenius_sub_pow, he, hc, mul_sub]
    refine succ_iff.mpr ⟨ih i, ?_⟩
    rw [hd]
    exact V.sub_mem hb (ih _)

/-- An ideal preserved by Frobenius in the ambient rational ring
needs only to evaluate integrally at order zero. -/
theorem of_ideal (hr : IsUnit (p : A)) (I : Ideal A) (hI : ∀ z ∈ I, z ∈ U)
    (hf : ∀ z ∈ I, frobenius p A z ∈ I) (hx : x ∈ I) (n : ℕ) :
    x ∈ through p U n := by
  induction n generalizing x with
  | zero => exact hI _ hx
  | succ n ih =>
    refine succ_iff.mpr ⟨ih hx, ih ?_⟩
    have he : (p : A) * delta p x ∈ I := by
      rw [← frobenius_sub_pow]
      exact I.sub_mem (hf _ hx) (Ideal.pow_mem_of_mem I hx _ hp.out.pos)
    obtain ⟨b,hb⟩ := hr.exists_left_inv
    simpa only [← mul_assoc, hb, one_mul] using I.mul_mem_left b he

/-- The normalized numerator φ(x)/p belongs to the same integral
δ-subring as the iterated divided powers. -/
theorem normalized (hr : IsUnit (p : A)) (c : ℕ → A)
    (hc : ∀ i, c i ^ p = p * c (i+1)) (h : ∀ i, c i ∈ U)
    (h₀ : ∀ n, c 0 ∈ through p U n)
    (hy : frobenius p A (c 0) = p * y) (n : ℕ) : y ∈ through p U n := by
  have he : y = c 1 + delta p (c 0) := by
    apply hr.mul_left_cancel
    rw [← hy, frobenius_apply, hc, mul_add]
  rw [he]
  exact (through p U n).add_mem (divisions hr c hc h h₀ n 1)
    (succ_iff.mp (h₀ (n+1))).2

end Masullo.ADI.Scholze.Construction.IntegralOrbit
