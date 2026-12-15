module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Exterior
import Mathlib.Tactic.Abel

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3023–3058).
Complete, Theorems I.1.6.3.1, p. 44 (1:thm:hab-independence, lines 3130–3138)
and I.3.1.3.1, p. 77 (1:thm:hab-rat, lines 5719–5750).

We use an initial lift and a list of successive differences. Simultaneous translation
only changes the initial lift. Cochains are extended by zero to lists of every other
length, as in AdditiveBar.Vector. Repeating a vertex inserts a zero difference.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open AdditiveBar

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}

section Families
variable {m : ℕ}
local notation "A" => (Fin m → K)

/-- An ordinary scalar polynomial on the test space. -/
@[expose] def Scalar (p : A → K) : Prop :=
  ∃ q : MvPolynomial (Fin m) K, ∀ a, MvPolynomial.eval a q = p a

theorem scalarConst (c : K) : Scalar (fun _ : A => c) :=
  ⟨MvPolynomial.C c, fun _ => MvPolynomial.eval_C c⟩

/-- A family in a module is polynomial when tested against all linear forms. -/
@[expose] def Family (x : A → E) : Prop :=
  ∀ u : Module.Dual K E, Scalar (fun a => u (x a))

theorem scalarSub {p q : A → K} (hp : Scalar p) (hq : Scalar q) :
    Scalar (fun a => p a - q a) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  exact ⟨p - q, fun a => by rw [map_sub, hp, hq]⟩

theorem scalarMul {p q : A → K} (hp : Scalar p) (hq : Scalar q) :
    Scalar (fun a => p a * q a) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  exact ⟨p * q, fun a => by rw [map_mul, hp, hq]⟩

theorem Family.add {x y : A → E} (hx : Family x) (hy : Family y) :
    Family (fun a => x a + y a) := by
  intro u
  obtain ⟨p, hp⟩ := hx u
  obtain ⟨q, hq⟩ := hy u
  exact ⟨p + q, fun a => by simp only [map_add, hp, hq]⟩

theorem Family.map {x : A → T} (hx : Family x) (u : T →ₗ[K] E) :
    Family (fun a => u (x a)) := fun l => hx (l.comp u)

end Families

/-- Joint polynomiality of initial lift and increments under polynomial substitution. -/
@[expose] def Polynomial (F : E → List E → K) : Prop :=
  ∀ {m : ℕ} (b : (Fin m → K) → E), Family b →
    ∀ l : List ((Fin m → K) → E), (∀ x ∈ l, Family x) →
      Scalar (fun a => F (b a) (l.map (· a)))

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. Normalized polynomial
functions on tuples of lifts modulo simultaneous translation by the tangent group. -/
structure Cochain (i : T →ₗ[K] E) (n : ℤ) (F : E → List E → K) : Prop where
  degree : ∀ b xs, (xs.length : ℤ) ≠ n → F b xs = 0
  normal : ∀ b xs, 0 ∈ xs → F b xs = 0
  invariant : ∀ t b xs, F (b + i t) xs = F b xs
  poly : Polynomial F

/-- Add a preceding increment into the first slot, dropping a final one. -/
@[expose] def merge (x : E) (p : List E → K) : List E → K
  | [] => p []
  | y :: ys => p ((x + y) :: ys)

/-- The alternating sum of the noninitial faces, starting with positive sign. -/
@[expose] def rest (p : List E → K) : List E → K
  | [] => 0
  | x :: xs => merge x p xs - rest (fun ys => p (x :: ys)) xs

/-- Omit the first vertex, then merge neighbours in turn, then drop the last edge. -/
@[expose] def delta (F : E → List E → K) (b : E) : List E → K
  | [] => 0
  | x :: xs => F (b + x) xs - rest (F b) (x :: xs)

theorem rest_sub (p q : List E → K) (xs : List E) :
    rest (fun ys => p ys - q ys) xs = rest p xs - rest q xs := by
  induction xs generalizing p q with
  | nil => simp [rest]
  | cons x xs ih =>
    have hm : merge x (fun ys => p ys - q ys) xs = merge x p xs - merge x q xs := by
      cases xs <;> rfl
    rw [rest, hm, ih (fun ys => p (x :: ys)) (fun ys => q (x :: ys)), rest, rest]
    abel

theorem rest_mul (c : K) (p : List E → K) (xs : List E) :
    rest (fun ys => c * p ys) xs = c * rest p xs := by
  induction xs generalizing p with
  | nil => simp [rest]
  | cons x xs ih =>
    rw [rest, rest, ih (fun ys => p (x :: ys)), mul_sub]
    cases xs <;> rfl

theorem rest_zero (xs : List E) : rest (fun _ => (0 : K)) xs = 0 := by
  simpa only [sub_self] using rest_sub (fun _ => (0 : K)) (fun _ => 0) xs

theorem delta_zero : delta (0 : E → List E → K) = 0 := by
  funext b xs
  cases xs <;> simp [delta, Pi.zero_def, rest_zero]

theorem delta_sub (f g : E → List E → K) : delta (f - g) = delta f - delta g := by
  funext b xs
  cases xs <;> simp only [Pi.sub_def, delta, rest_sub] <;> abel

theorem delta_smul (c : K) (f : E → List E → K) : delta (c • f) = c • delta f := by
  funext b xs
  cases xs <;> simp only [Pi.smul_def, smul_eq_mul, delta, rest_mul, mul_sub, mul_zero]

section

private theorem merge_rest (x : E) (p : List E → K) (xs : List E) :
    merge x (rest p) xs = rest (merge x p) xs := by
  match xs with
  | [] => rfl
  | [y] => rfl
  | y :: z :: zs => simp only [merge, rest, add_assoc]

private theorem rest_rest (p : List E → K) (xs : List E) : rest (rest p) xs = 0 := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have h : (fun ys => rest p (x :: ys)) =
        fun ys => merge x p ys - rest (fun zs => p (x :: zs)) ys := by
      funext ys
      rw [rest]
    rw [rest, h, rest_sub, merge_rest, ih, sub_zero, sub_self]

end

theorem delta_delta (f : E → List E → K) : delta (delta f) = 0 := by
  funext b xs
  match xs with
  | [] => rfl
  | [x] => simp [delta, rest, merge]
  | x :: y :: ys =>
    have h : (fun zs => delta f b (x :: zs)) =
        fun zs => f (b + x) zs - rest (f b) (x :: zs) := by
      funext zs
      rw [delta]
    have hb := rest_rest (f b) (x :: y :: ys)
    rw [rest, merge] at hb
    rw [delta, rest, h, rest_sub, merge, delta, delta, add_assoc, sub_eq_zero.mp hb]
    simp only [Pi.zero_apply]
    abel


theorem cochain_zero : Cochain i n 0 where
  degree _ _ _ := rfl
  normal _ _ _ := rfl
  invariant _ _ _ := rfl
  poly _ _ _ _ := scalarConst _

theorem Cochain.sub (hf : Cochain i n f) (hg : Cochain i n g) : Cochain i n (f - g) where
  degree b xs h := by simp only [Pi.sub_apply, hf.degree b xs h, hg.degree b xs h, sub_zero]
  normal b xs h := by simp only [Pi.sub_apply, hf.normal b xs h, hg.normal b xs h, sub_zero]
  invariant t b xs := by simp only [Pi.sub_apply, hf.invariant, hg.invariant]
  poly b hb l hl := scalarSub (hf.poly b hb l hl) (hg.poly b hb l hl)

theorem Cochain.smul (hf : Cochain i n f) (c : K) : Cochain i n (c • f) where
  degree b xs h := by simp only [Pi.smul_apply, hf.degree b xs h, smul_zero]
  normal b xs h := by simp only [Pi.smul_apply, hf.normal b xs h, smul_zero]
  invariant t b xs := by simp only [Pi.smul_apply, hf.invariant]
  poly b hb l hl := scalarMul (scalarConst c) (hf.poly b hb l hl)

section

private theorem rest_degree {p : List E → K}
    (hp : ∀ xs : List E, (xs.length : ℤ) ≠ n → p xs = 0) (x : E) (xs : List E)
    (h : (xs.length : ℤ) ≠ n) : rest p (x :: xs) = 0 := by
  induction xs generalizing p n x with
  | nil => rw [rest, rest, merge, hp _ h, sub_zero]
  | cons y ys ih =>
    rw [rest, merge, hp ((x + y) :: ys) h, ih (n := n - 1) (p := fun l => p (x :: l)), sub_zero]
    · exact fun l hl => hp _ (by simp only [List.length_cons]; omega)
    · simp only [List.length_cons] at h
      omega

private theorem rest_head {p : List E → K}
    (hp : ∀ xs : List E, 0 ∈ xs → p xs = 0) (xs : List E) :
    rest p (0 :: xs) = p xs := by
  have hz : (fun ys => p (0 :: ys)) = fun _ => 0 := funext fun _ => hp _ (by simp)
  rw [rest, hz, rest_zero, sub_zero]
  cases xs <;> simp [merge]

private theorem rest_normal {p : List E → K}
    (hp : ∀ xs : List E, 0 ∈ xs → p xs = 0) (x : E) (xs : List E)
    (h : 0 ∈ xs) : rest p (x :: xs) = 0 := by
  induction xs generalizing p x with
  | nil => simp at h
  | cons y ys ih =>
    have hx : ∀ l : List E, 0 ∈ l → p (x :: l) = 0 :=
      fun _ he => hp _ (List.mem_cons_of_mem _ he)
    rw [rest, merge]
    rcases List.mem_cons.mp h with h | h
    · subst y
      rw [rest_head (p := fun l => p (x :: l)) hx, add_zero, sub_self]
    · rw [hp _ (List.mem_cons_of_mem _ h), ih (p := fun l => p (x :: l)) hx y h, sub_zero]

private theorem rest_family {m : ℕ} (p : (Fin m → K) → List E → K)
    (l : List ((Fin m → K) → E)) (hl : ∀ x ∈ l, Family x)
    (hp : ∀ z, (∀ x ∈ z, Family x) → Scalar (fun a => p a (List.map (· a) z))) :
    Scalar (fun a => rest (p a) (l.map (· a))) := by
  induction l generalizing p with
  | nil => exact scalarConst 0
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp hl
    simp only [List.map_cons, rest]
    apply scalarSub
    · cases xs with
      | nil => exact hp [] (by simp)
      | cons y ys =>
        obtain ⟨hy, hys⟩ := List.forall_mem_cons.mp hxs
        exact hp ((fun a => x a + y a) :: ys) (List.forall_mem_cons.mpr ⟨hx.add hy, hys⟩)
    · exact ih (fun a zs => p a (x a :: zs)) hxs
        (fun z hz => hp (x :: z) (List.forall_mem_cons.mpr ⟨hx, hz⟩))

end

theorem Cochain.delta (hf : Cochain i n f) : Cochain i (n+1) (delta f) where
  degree b xs h := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have h' : (xs.length : ℤ) ≠ n := by simp only [List.length_cons] at h; omega
      rw [TangentNerve.delta, hf.degree _ _ h', rest_degree (hf.degree b) _ _ h', sub_zero]
  normal b xs h := by
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [TangentNerve.delta]
      rcases List.mem_cons.mp h with h | h
      · subst x
        rw [rest_head (hf.normal b), add_zero, sub_self]
      · rw [hf.normal _ _ h, rest_normal (hf.normal b) _ _ h, sub_zero]
  invariant t b xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [TangentNerve.delta, TangentNerve.delta, add_right_comm, hf.invariant,
        show f (b + i t) = f b from funext (hf.invariant t b)]
  poly := by
    intro m b hb l hl
    cases l with
    | nil => exact scalarConst 0
    | cons x xs =>
      obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp hl
      exact scalarSub (hf.poly _ (hb.add hx) xs hxs)
        (rest_family (fun a => f (b a)) _ hl (hf.poly b hb))


end Masullo.ADII.Hab.TangentNerve
