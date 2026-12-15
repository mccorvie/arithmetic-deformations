module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Vector
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
ADII v1, Theorem 10.5.1, p. 38 (`thm:hab-rat`, lines 3054–3058).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5744–5750).

Polynomial families of increments. To track polynomiality under insertion,
allow the auxiliary translation parameter to vary along with the increments.
Differentiating in it commutes with the twisted differential. Its primitive
with zero constant coefficient is again polynomial in all the arguments.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.AdditiveBar.Vector

variable {K : Type*} [CommRing K] {d : ℕ}
local notation "V[" m "]" => (Fin (m) → K)
local notation "L[" m "]" => List V[m]

variable {m : ℕ}
local notation "A" => (Fin m → K)

/-- Polynomial functions of an auxiliary tuple of scalars. -/
def Scalar (f : A → K) : Prop :=
  ∃ p : MvPolynomial (Fin m) K, ∀ a, MvPolynomial.eval a p = f a

/-- Every component of every increment is polynomial in the parameters. -/
def Args (l : List (A → V[d])) : Prop :=
  ∀ x ∈ l, ∀ i, Scalar (fun a => x a i)

/-- Evaluate a list of families at one parameter. -/
@[expose] def atPoint (l : List (A → V[d])) (a : A) : L[d] := l.map (· a)

/-- Polynomial cochain on vectors. Testing on all polynomial substitutions
includes the list of independent coordinate vectors in every arity. -/
def Poly (f : L[d] → K) : Prop :=
  ∀ {r : ℕ} (l : List ((Fin r → K) → V[d])), Args l → Scalar (fun a => f (atPoint l a))

/-- Joint polynomiality in the translation parameter and in the increments. -/
def Joint (F : K → L[d] → K) : Prop :=
  ∀ {r : ℕ} (t : (Fin r → K) → K), Scalar t →
    ∀ (l : List ((Fin r → K) → V[d])), Args l → Scalar (fun a => F (t a) (atPoint l a))

section

open MvPolynomial

theorem scalar_const (c : K) : Scalar (fun _ : A => c) := ⟨C c, fun _ => eval_C c⟩

private theorem scalar_var (i : Fin m) : Scalar (fun a : A => a i) :=
  ⟨X i, fun _ => eval_X i⟩

private theorem scalar_add {f g : (Fin m → K) → K} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun a => f a + g a) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun a => by rw [map_add, hp, hq]⟩

private theorem scalar_sub {f g : (Fin m → K) → K} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun a => f a - g a) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun a => by rw [map_sub, hp, hq]⟩

private theorem scalar_mul {f g : (Fin m → K) → K} (hf : Scalar f) (hg : Scalar g) :
    Scalar (fun a => f a * g a) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun a => by rw [map_mul, hp, hq]⟩

private theorem args_cons {x : A → V[d]} {l : List (A → V[d])} :
    Args (x :: l) ↔ (∀ i, Scalar (fun a => x a i)) ∧ Args l := by
  simp [Args]

end

section

variable {f g : List (Fin d → K) → K}

theorem poly_zero : Poly (fun _ : L[d] => (0 : K)) := fun _ _ => scalar_const 0

theorem Poly.sub (hf : Poly f) (hg : Poly g) : Poly (fun ys => f ys - g ys) :=
  fun l hl => scalar_sub (hf l hl) (hg l hl)

theorem Joint.at_time {F : K → L[d] → K} (hF : Joint F) (t : K) : Poly (F t) :=
  fun l hl => hF (fun _ => t) (scalar_const _) l hl

theorem Poly.restrict {p : L[d+1] → K} (hp : Poly p) : Poly (Vector.restrict p) := by
  intro m l hl
  have h : Args (l.map (fun x a => embed (x a))) := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [embed, Fin.cons_zero] using (scalar_const (m := m) (0 : K))
    · simpa only [embed, Fin.cons_succ] using hl y hy j
  simpa only [atPoint, Vector.restrict, List.map_map, Function.comp_def] using hp _ h

theorem Poly.inflate (hf : Poly f) : Poly (Vector.inflate f) := by
  intro m l hl
  have h : Args (l.map (fun x a => Fin.tail (x a))) := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl y hy i.succ
  simpa only [atPoint, Vector.inflate, List.map_map, Function.comp_def] using hf _ h

theorem Poly.cup (hf : Poly f) : Poly (Vector.cup f) := by
  intro m l hl
  cases l with
  | nil => exact scalar_const 0
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := args_cons.mp hl
    exact scalar_mul (hx 0) (hf.inflate xs hxs)

end

section

private theorem rest_family (p : A → L[d] → K) (l : List (A → V[d])) (hl : Args l)
    (hp : ∀ z, Args z → Scalar (fun a : A => p a (atPoint z a))) :
    Scalar (fun a => rest (p a) (atPoint l a)) := by
  induction l generalizing p with
  | nil => exact scalar_const 0
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := args_cons.mp hl
    simp only [atPoint, List.map_cons, rest]
    apply scalar_sub
    · cases xs with
      | nil => exact hp [] (by simp [Args])
      | cons y ys =>
        obtain ⟨hy, hys⟩ := args_cons.mp hxs
        exact hp ((fun a => x a + y a) :: ys)
          (args_cons.mpr ⟨fun i => scalar_add (hx i) (hy i), hys⟩)
    · exact ih (fun a zs => p a (x a :: zs)) hxs
        (fun z hz => hp (x :: z) (args_cons.mpr ⟨hx, hz⟩))

private theorem insert_family (p : A → L[d+1] → K) (t : A → K) (ht : Scalar t)
    (l : List (A → V[d+1])) (hl : Args l)
    (hp : ∀ z, Args z → Scalar (fun a : A => p a (atPoint z a))) :
    Scalar (fun a => insert (p a) (t a) (atPoint l a)) := by
  induction l generalizing p t with
  | nil =>
    refine hp [fun a => axis (t a)] (args_cons.mpr ⟨?_, by simp [Args]⟩)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [axis, Fin.cons_zero] using ht
    · simpa only [axis, Fin.cons_succ, Pi.zero_apply] using (scalar_const (m := m) (0 : K))
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := args_cons.mp hl
    simp only [atPoint, List.map_cons, insert]
    apply scalar_sub
    · refine hp ((fun a => axis (t a)) :: x :: xs) (args_cons.mpr ⟨?_, hl⟩)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [axis, Fin.cons_zero] using ht
      · simpa only [axis, Fin.cons_succ, Pi.zero_apply] using (scalar_const (m := m) (0 : K))
    · refine ih (fun a zs => p a (erase (x a) :: zs)) _ (scalar_add ht (hx 0)) hxs ?_
      intro z hz
      refine hp ((fun a => erase (x a)) :: z) (args_cons.mpr ⟨?_, hz⟩)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [erase, Fin.cons_zero] using (scalar_const (m := m) (0 : K))
      · simpa only [erase, Fin.cons_succ, Fin.tail] using hx j.succ

end

theorem Poly.insert {p : L[d+1] → K} (hp : Poly p) : Joint (Vector.insert p) :=
  fun t ht l hl => insert_family (fun _ => p) t ht l hl (fun z hz => hp z hz)

theorem Joint.twisted {F : K → L[d+1] → K} (hF : Joint F) : Joint (Vector.twisted F) := by
  intro m t ht l hl
  cases l with
  | nil => exact scalar_const 0
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := args_cons.mp hl
    exact scalar_sub (hF _ (scalar_add ht (hx 0)) xs hxs)
      (rest_family (fun a => F (t a)) _ hl (hF t ht))

theorem Poly.diff {p : L[d] → K} (hp : Poly p) : Poly (Vector.diff p) := by
  intro m l hl
  cases l with
  | nil => exact scalar_const 0
  | cons x xs =>
    exact scalar_sub (hp xs (args_cons.mp hl).2)
      (rest_family (fun _ => p) _ hl (fun z hz => hp z hz))


section

open MvPolynomial

/-- In each arity the cochain is represented by an actual polynomial in the
coordinates of the list of increments. -/
theorem Poly.represented {f : L[d] → K} (hf : Poly f) (r : ℕ) :
    ∃ p : MvPolynomial (Fin r × Fin d) K, ∀ x : Fin r → V[d],
      eval (fun i => x i.1 i.2) p = f (List.ofFn x) := by
  let e := Fintype.equivFin (Fin r × Fin d)
  let l := List.ofFn (fun i : Fin r => fun a : Fin _ → K => fun j : Fin d => a (e (i, j)))
  have hl : Args l := by
    intro x hx j
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact scalar_var _
  obtain ⟨p, hp⟩ := hf l hl
  refine ⟨rename e.symm p, fun x => ?_⟩
  rw [eval_rename, hp]
  simp [atPoint, l, List.map_ofFn, Function.comp_def]

/-- Equivalence with using one ordinary multivariate polynomial per arity. -/
theorem poly_iff {f : L[d] → K} : Poly f ↔
    ∀ r : ℕ, ∃ p : MvPolynomial (Fin r × Fin d) K, ∀ x : Fin r → V[d],
      eval (fun i => x i.1 i.2) p = f (List.ofFn x) := by
  refine ⟨fun hf => hf.represented, ?_⟩
  intro h m l hl
  obtain ⟨p, hp⟩ := h l.length
  let y (a : Fin m → K) (i : Fin l.length × Fin d) := l.get i.1 a i.2
  have eq : (fun a => f (atPoint l a)) = fun a => eval (y a) p := by
    funext a
    have hpa := hp (fun i => l.get i a)
    have he : List.ofFn (fun i => l.get i a) = atPoint l a := by
      simpa only [atPoint, Function.comp_def, List.ofFn_get] using (List.map_ofFn (f := l.get) (g := fun x => x a)).symm
    rw [he] at hpa
    exact hpa.symm
  rw [eq]
  clear hp eq
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact scalar_const _
  | add p q hp hq => simp only [map_add]; exact scalar_add hp hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact scalar_mul hp (hl _ (List.get_mem l i.1) i.2)

theorem Poly.smul {f : L[d] → K} (hf : Poly f) (c : K) : Poly (c • f) := by
  intro m l hl
  exact scalar_mul (scalar_const c) (hf l hl)

/-- The scalar cochain supported on the empty list. -/
@[expose] def onEmpty (c : K) : L[d] → K
  | [] => c
  | _ :: _ => 0

theorem poly_onEmpty (c : K) : Poly (onEmpty (d := d) c) := by
  intro m l _
  cases l with
  | nil => exact scalar_const c
  | cons _ _ => exact scalar_const 0

private theorem represent_time {F : K → L[d] → K} (hF : Joint F)
    (l : List (A → V[d])) (hl : Args l) :
    ∃ p : Polynomial (MvPolynomial (Fin m) K),
      ∀ (a : A) t, (p.map (eval a)).eval t = F t (atPoint l a) := by
  let l' := l.map (fun x (b : Fin (m + 1) → K) => x (Fin.tail b))
  have hl' : Args l' := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, hp⟩ := hl y hy i
    exact ⟨rename Fin.succ p, fun b => by rw [eval_rename, hp]; rfl⟩
  obtain ⟨p, hp⟩ := hF _ (scalar_var 0) l' hl'
  refine ⟨MvPolynomial.finSuccEquiv K m p, fun a t => ?_⟩
  rw [← eval_eq_eval_mv_eval', hp]
  simp [l', atPoint, Function.comp_def]

private theorem scalar_eval {t : A → K} (ht : Scalar t)
    (p : Polynomial (MvPolynomial (Fin m) K)) :
    Scalar (fun a => (p.map (eval a)).eval (t a)) := by
  obtain ⟨q, hq⟩ := ht
  refine ⟨p.eval q, fun a => ?_⟩
  rw [← Polynomial.eval_map_apply, hq]

private theorem at_fixed {F : K → L[d] → K} (hF : Joint F) (xs : L[d]) :
    ∃ p : Polynomial K, ∀ t, p.eval t = F t xs := by
  let l := xs.map (fun x (_ : Fin 0 → K) => x)
  have hl : Args l := by
    intro x hx i
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact scalar_const _
  obtain ⟨p, hp⟩ := represent_time hF l hl
  refine ⟨p.map (eval 0), fun t => ?_⟩
  rw [hp]
  simp [atPoint, l, Function.comp_def]

end

variable [Algebra ℚ K]

section

open Polynomial

private theorem vanishing_on_progression [Nontrivial K] (p : Polynomial K) (a : K)
    (h : ∀ i : ℕ, p.eval (a + i) = 0) (k : ℕ) (hk : p.natDegree < k) : p = 0 := by
  induction k generalizing p a with
  | zero => omega
  | succ k ih =>
    have ht : p.IsRoot a := by simpa [IsRoot] using h 0
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr ht
    by_cases hq : q = 0
    · rw [hq, mul_zero]
    rw [(monic_X_sub_C _).natDegree_mul' hq, natDegree_X_sub_C] at hk
    suffices q = 0 by rw [this, mul_zero]
    refine ih q (a + 1) (fun i => ?_) (by omega)
    have hu : IsUnit ((i + 1 : ℕ) : K) := by
      rw [← map_natCast (algebraMap ℚ K)]
      exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero i)).map _
    have hx := h (i + 1)
    rw [eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hx
    have he : a + 1 + i = a + ((i + 1 : ℕ) : K) := by
      rw [Nat.cast_succ, add_assoc, add_comm (1 : K)]
    rw [he]
    exact (hu.mul_right_inj).mp (by rw [hx, mul_zero])

/-- Even in the presence of zero divisors, the integer points determine a
polynomial over a ℚ-algebra because their nonzero differences are units. -/
theorem eval_ext {p q : Polynomial K} (h : ∀ t, p.eval t = q.eval t) : p = q := by
  cases subsingleton_or_nontrivial K with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    apply sub_eq_zero.mp
    exact vanishing_on_progression _ 0 (fun i => by rw [eval_sub, h, sub_self]) _ (Nat.lt_succ_self _)

private theorem eval_fin_ext {r : ℕ} {p q : MvPolynomial (Fin r) K}
    (h : ∀ a, MvPolynomial.eval a p = MvPolynomial.eval a q) : p = q := by
  induction r with
  | zero =>
    obtain ⟨x, rfl⟩ := (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm.surjective p
    obtain ⟨y, rfl⟩ := (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm.surjective q
    simp only [MvPolynomial.isEmptyRingEquiv_symm_apply, MvPolynomial.eval_C] at h ⊢
    rw [h 0]
  | succ r ih =>
    apply (MvPolynomial.finSuccEquiv K r).injective
    ext i : 2
    apply ih
    intro a
    have he := eval_ext (p := (MvPolynomial.finSuccEquiv K r p).map (MvPolynomial.eval a))
      (q := (MvPolynomial.finSuccEquiv K r q).map (MvPolynomial.eval a)) (fun t => by
        rw [← MvPolynomial.eval_eq_eval_mv_eval', ← MvPolynomial.eval_eq_eval_mv_eval', h])
    rw [← coeff_map, ← coeff_map, he]

/-- Evaluation on lists is faithful over an arbitrary commutative ℚ-algebra.
Thus the function model retains all formal polynomial coefficients. -/
theorem Poly.unique_polynomial {f : L[d] → K} (hf : Poly f) (r : ℕ) :
    ∃! p : MvPolynomial (Fin r × Fin d) K, ∀ x : Fin r → V[d],
      MvPolynomial.eval (fun i => x i.1 i.2) p = f (List.ofFn x) := by
  obtain ⟨p, hp⟩ := hf.represented r
  refine ⟨p, hp, fun q hq => ?_⟩
  let e := Fintype.equivFin (Fin r × Fin d)
  apply MvPolynomial.rename_injective e e.injective
  apply eval_fin_ext
  intro a
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  exact (hq (fun i j => a (e (i,j)))).trans (hp _).symm

/-- Formal differentiation in the single auxiliary parameter. -/
def Deriv (F G : K → L[d] → K) : Prop :=
  ∀ xs, ∃ p : Polynomial K, (∀ t, p.eval t = F t xs) ∧
    ∀ t, p.derivative.eval t = G t xs

variable {F G : K → List (Fin d → K) → K}

theorem Deriv.zero (h : Deriv F G) (hF : ∀ t, F t = 0) : ∀ t, G t = 0 := by
  intro t
  funext xs
  obtain ⟨p, hp, hg⟩ := h xs
  have he : p = 0 := eval_ext fun a => by rw [hp, hF, Pi.zero_apply, eval_zero]
  rw [← hg, he, map_zero, eval_zero, Pi.zero_apply]

theorem Deriv.constant (h : Deriv F G) (hG : ∀ t, G t = 0) :
    F = fun _ => F 0 := by
  funext t xs
  obtain ⟨p, hp, hg⟩ := h xs
  have he : p.derivative = 0 :=
    eval_ext fun a => by rw [hg, hG, Pi.zero_apply, eval_zero]
  let : HasUniqueDiv K := .of_module_rat K
  rw [← hp, ← hp, eq_C_of_derivative_eq_zero he, eval_C, eval_C]

theorem Deriv.sub {F' G' : K → L[d] → K} (h : Deriv F G) (h' : Deriv F' G') :
    Deriv (fun t xs => F t xs - F' t xs) (fun t xs => G t xs - G' t xs) := by
  intro xs
  obtain ⟨p, hp, hg⟩ := h xs
  obtain ⟨q, hq, hh⟩ := h' xs
  exact ⟨p - q, fun t => by rw [eval_sub, hp, hq], fun t => by rw [map_sub, eval_sub, hg, hh]⟩

theorem deriv_const (f : L[d] → K) : Deriv (fun _ => f) (fun _ => 0) :=
  fun xs => ⟨C (f xs), fun _ => eval_C, fun _ => by rw [derivative_C, eval_zero]; rfl⟩

theorem deriv_linear (f : L[d] → K) : Deriv (fun t xs => t * f xs) (fun _ => f) :=
  fun xs => ⟨X * C (f xs), fun _ => by rw [eval_mul, eval_X, eval_C],
    fun _ => by simp⟩

private theorem deriv_rest (h : Deriv F G) (xs : L[d]) :
    ∃ p : Polynomial K, (∀ t, p.eval t = rest (F t) xs) ∧
      ∀ t, p.derivative.eval t = rest (G t) xs := by
  induction xs generalizing F G with
  | nil => exact ⟨0, fun _ => eval_zero, fun _ => by rw [map_zero, eval_zero]; rfl⟩
  | cons x xs ih =>
    obtain ⟨p, hp, hg⟩ : ∃ p : Polynomial K, (∀ t, p.eval t = merge x (F t) xs) ∧
        ∀ t, p.derivative.eval t = merge x (G t) xs := by
      cases xs with
      | nil => exact h []
      | cons y ys => exact h ((x + y) :: ys)
    obtain ⟨q, hq, hh⟩ := ih (F := fun t ys => F t (x :: ys))
      (G := fun t ys => G t (x :: ys)) (fun ys => h (x :: ys))
    exact ⟨p - q, fun _ => by rw [eval_sub, hp, hq, rest],
      fun _ => by rw [map_sub, eval_sub, hg, hh, rest]⟩

/-- Translation commutes with differentiation. -/
theorem Deriv.twisted {U W : K → L[d+1] → K} (h : Deriv U W) :
    Deriv (Vector.twisted U) (Vector.twisted W) := by
  intro xs
  cases xs with
  | nil => exact ⟨0, fun _ => eval_zero, fun _ => by rw [map_zero, eval_zero]; rfl⟩
  | cons x xs =>
    obtain ⟨p, hp, hg⟩ := h xs
    obtain ⟨q, hq, hh⟩ := deriv_rest h (x :: xs)
    refine ⟨p.comp (X + C (x 0)) - q, ?_, ?_⟩
    · intro t
      rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, hp, hq, Vector.twisted]
    · intro t
      rw [map_sub, derivative_comp, map_add, derivative_X, derivative_C, add_zero, one_mul,
        eval_sub, eval_comp, eval_add, eval_X, eval_C, hg, hh, Vector.twisted]

private theorem deriv_vanish (h : Deriv F G) (xs : L[d]) (hz : ∀ t, F t xs = 0) (t : K) :
    G t xs = 0 := by
  obtain ⟨p, hp, hg⟩ := h xs
  have he : p = 0 := eval_ext fun a => by rw [hp, hz, eval_zero]
  rw [← hg, he, map_zero, eval_zero]

private theorem primitive_vanish (h : Deriv F G) (xs : L[d]) (hz : ∀ t, G t xs = 0)
    (h0 : F 0 xs = 0) (t : K) : F t xs = 0 := by
  obtain ⟨p, hp, hg⟩ := h xs
  have he : p.derivative = 0 := eval_ext fun a => by rw [hg, hz, eval_zero]
  let : HasUniqueDiv K := .of_module_rat K
  rw [← h0, ← hp, ← hp, eq_C_of_derivative_eq_zero he, eval_C, eval_C]

theorem Deriv.valid {n : ℤ} (h : Deriv F G) (hF : ∀ t, Valid n (F t)) (t : K) :
    Valid n (G t) where
  degree xs ha := deriv_vanish h xs (fun a => (hF a).degree xs ha) t
  normal xs ha := deriv_vanish h xs (fun a => (hF a).normal xs ha) t

theorem Deriv.valid_primitive {n : ℤ} (h : Deriv F G) (hG : ∀ t, Valid n (G t))
    (h0 : F 0 = 0) (t : K) : Valid n (F t) where
  degree xs ha := primitive_vanish h xs (fun a => (hG a).degree xs ha) (congrFun h0 xs) t
  normal xs ha := primitive_vanish h xs (fun a => (hG a).normal xs ha) (congrFun h0 xs) t

/-- The derivative in the parameter is polynomial in all increments. -/
theorem Joint.derivative (hF : Joint F) : ∃ G, Joint G ∧ Deriv F G := by
  choose p hp using at_fixed hF
  refine ⟨fun t xs => (p xs).derivative.eval t, ?_, fun xs => ⟨p xs, hp xs, fun _ => rfl⟩⟩
  intro m t ht l hl
  obtain ⟨q, hq⟩ := represent_time hF l hl
  have he : ∀ a, p (atPoint l a) = q.map (MvPolynomial.eval a) :=
    fun a => eval_ext fun u => by rw [hp, hq]
  simp only [he, derivative_map]
  exact scalar_eval ht _

private theorem integrate_over (K : Type*) [Field K] [CharZero K]
    {B : Type*} [CommRing B] [Algebra K B] (p : Polynomial B) :
    ∃ q : Polynomial B, q.derivative = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', h₁, h₂⟩ := hp
    obtain ⟨q', h₃, h₄⟩ := hq
    exact ⟨p' + q', by rw [map_add, h₁, h₃], by rw [eval_add, h₂, h₄, zero_add]⟩
  | monomial k a =>
    refine ⟨monomial (k + 1) (a * algebraMap K B (k + 1 : K)⁻¹), ?_, ?_⟩
    · have hk : (k + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [derivative_monomial_succ, mul_assoc, ← map_one (algebraMap K B),
        ← map_natCast (algebraMap K B) k, ← map_add, ← map_mul, inv_mul_cancel₀ hk,
        map_one, mul_one]
    · rw [← coeff_zero_eq_eval_zero, coeff_monomial_succ]

/-- A primitive vanishing at zero exists jointly in the increments. -/
theorem Joint.primitive (hF : Joint F) : ∃ G, Joint G ∧ Deriv G F ∧ G 0 = 0 := by
  choose p hp using at_fixed hF
  choose q hq hz using fun xs => integrate_over ℚ (p xs)
  refine ⟨fun t xs => (q xs).eval t, ?_, ?_, funext hz⟩
  · intro m t ht l hl
    obtain ⟨u, hu⟩ := represent_time hF l hl
    obtain ⟨v, hv, h0⟩ := integrate_over ℚ u
    have he (a : Fin m → K) : q (atPoint l a) = v.map (MvPolynomial.eval a) := by
      have hd : (q (atPoint l a) - v.map (MvPolynomial.eval a)).derivative = 0 := by
        rw [map_sub, hq, derivative_map, hv, sub_eq_zero]
        exact eval_ext fun s => by rw [hp, hu]
      apply sub_eq_zero.mp
      let : HasUniqueDiv K := .of_module_rat K
      rw [eq_C_of_derivative_eq_zero hd, coeff_zero_eq_eval_zero, eval_sub, hz,
        eval_zero_map, h0, map_zero, sub_zero, map_zero]
    simp only [he]
    exact scalar_eval ht _
  · exact fun xs => ⟨q xs, fun _ => rfl, by rw [hq]; exact hp xs⟩

end

end Masullo.ADII.Hab.AdditiveBar.Vector
