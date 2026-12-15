module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel

/-!
ADII v1, Theorem 10.5.1, p. 38 (`thm:hab-rat`, lines 3054–3058).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5744–5750).

For splitting off one coordinate, use an auxiliary translation action on
the affine line. We work on lists of increments, allowing all degrees at once.
The positive first sign agrees with the rank-one differential. The homotopy
inserts the arrow from the origin to the current point on the line.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.AdditiveBar.Vector

variable {K : Type*} [CommRing K] {d : ℕ}
local notation "V[" m "]" => (Fin (m) → K)
local notation "L[" m "]" => List V[m]

/-- Merge a preceding increment into the first one, or drop it at the end. -/
@[expose] def merge (x : V[d]) (f : L[d] → K) : L[d] → K
  | [] => f []
  | y :: ys => f ((x + y) :: ys)

/-- All cofaces except the first, starting with a positive sign for the merge.
The recursion passes to the next adjacent pair with the opposite sign. -/
@[expose] def rest (f : L[d] → K) : L[d] → K
  | [] => 0
  | x :: xs => merge x f xs - rest (fun ys => f (x :: ys)) xs

/-- Ordinary inhomogeneous bar differential with trivial coefficients. -/
@[expose] def diff (f : L[d] → K) : L[d] → K
  | [] => 0
  | x :: xs => f xs - rest f (x :: xs)

/-- Bar differential with the first coordinate translating the auxiliary parameter. -/
@[expose] def twisted (f : K → L[d+1] → K) (t : K) : L[d+1] → K
  | [] => 0
  | x :: xs => f (t + x 0) xs - rest (f t) (x :: xs)

/-- Set the first coordinate of a vector to zero. -/
@[expose] def erase (x : V[d+1]) : V[d+1] := Fin.cons 0 (Fin.tail x)

/-- The point of the first coordinate line with parameter `t`. -/
@[expose] def axis (t : K) : V[d+1] := Fin.cons t 0

/-- Sum over insertions of the arrow from the origin. The earlier increments
are projected to the stabilizer and the later ones are unchanged. -/
@[expose] def insert (f : L[d+1] → K) (t : K) : L[d+1] → K
  | [] => f [axis t]
  | x :: xs => f (axis t :: x :: xs) - insert (fun ys => f (erase x :: ys)) (t + x 0) xs

theorem rest_sub (f g : L[d] → K) (xs : L[d]) :
    rest (fun ys => f ys - g ys) xs = rest f xs - rest g xs := by
  induction xs generalizing f g with
  | nil => simp [rest]
  | cons x xs ih =>
    have hm : merge x (fun ys => f ys - g ys) xs = merge x f xs - merge x g xs := by
      cases xs <;> rfl
    rw [rest, hm, ih (fun ys => f (x :: ys)) (fun ys => g (x :: ys)), rest, rest]
    abel

theorem diff_sub (f g : L[d] → K) : diff (f - g) = diff f - diff g := by
  funext xs
  change diff (fun ys => f ys - g ys) xs = diff f xs - diff g xs
  cases xs with
  | nil => simp [diff]
  | cons x xs => rw [diff, rest_sub, diff, diff]; abel

theorem twisted_sub (f g : K → L[d+1] → K) :
    twisted (fun t ys => f t ys - g t ys) =
      fun t xs => twisted f t xs - twisted g t xs := by
  funext t xs
  cases xs with
  | nil => simp [twisted]
  | cons x xs => rw [twisted, rest_sub, twisted, twisted]; abel

theorem twisted_const (f : L[d+1] → K) : twisted (fun _ => f) = fun _ => diff f := by
  funext t xs
  cases xs <;> rfl

section

private theorem merge_rest (x : V[d]) (f : L[d] → K) (xs : L[d]) :
    merge x (rest f) xs = rest (merge x f) xs := by
  match xs with
  | [] => rfl
  | [y] => rfl
  | y :: z :: zs => simp only [merge, rest, add_assoc]

private theorem rest_rest (f : L[d] → K) (xs : L[d]) : rest (rest f) xs = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have h : (fun ys => rest f (x :: ys)) =
        fun ys => merge x f ys - rest (fun zs => f (x :: zs)) ys := by
      funext ys
      rw [rest]
    rw [rest, h, rest_sub, merge_rest, ih, sub_zero, sub_self]

end

/-- The twisted cofaces square to zero by associativity of addition. -/
theorem twisted_twisted (f : K → L[d+1] → K) :
    twisted (twisted f) = fun _ _ => 0 := by
  funext t xs
  match xs with
  | [] => rfl
  | [x] => simp [twisted, rest, merge]
  | x :: y :: ys =>
    have h : (fun zs => twisted f t (x :: zs)) =
        fun zs => f (t + x 0) zs - rest (f t) (x :: zs) := by
      funext zs
      rw [twisted]
    have hb := rest_rest (f t) (x :: y :: ys)
    rw [rest, merge] at hb
    rw [twisted, rest, h, rest_sub, merge, twisted, twisted, Pi.add_apply, add_assoc]
    rw [sub_eq_zero.mp hb]
    abel

/-- The ordinary cofaces square to zero. -/
theorem diff_diff (f : L[d] → K) : diff (diff f) = fun _ => 0 := by
  funext xs
  match xs with
  | [] => rfl
  | [x] => simp [diff, rest, merge]
  | x :: y :: ys =>
    have h : (fun zs => diff f (x :: zs)) = fun zs => f zs - rest f (x :: zs) := by
      funext zs
      rw [diff]
    have hb := rest_rest f (x :: y :: ys)
    rw [rest, merge] at hb
    rw [diff, rest, h, rest_sub, merge, diff, diff, sub_eq_zero.mp hb]
    abel

section

private theorem insert_sub (f g : L[d+1] → K) (t : K) (xs : L[d+1]) :
    insert (fun ys => f ys - g ys) t xs = insert f t xs - insert g t xs := by
  induction xs generalizing f g t with
  | nil => rfl
  | cons x xs ih =>
    rw [insert, ih (fun ys => f (erase x :: ys)) (fun ys => g (erase x :: ys)), insert, insert]
    abel

private theorem erase_add (x y : V[d+1]) : erase (x + y) = erase x + erase y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [erase, Fin.tail]

private theorem erase_axis (x : V[d+1]) (t : K) :
    erase x + axis (t + x 0) = axis t + x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [erase, axis, Fin.tail]

private theorem rest_insert (f : L[d+1] → K) (t : K) (x : V[d+1]) (xs : L[d+1]) :
    rest (insert f t) (x :: xs) =
      -f ((axis t + x) :: xs) + rest (fun zs => f (axis t :: zs)) (x :: xs) +
      insert (merge (erase x) f) (t + x 0) xs +
      rest (insert (fun zs => f (erase x :: zs)) (t + x 0)) xs := by
  have h : (fun zs => insert f t (x :: zs)) =
      fun zs => f (axis t :: x :: zs) - insert (fun us => f (erase x :: us)) (t + x 0) zs := by
    funext zs
    rw [insert]
  match xs with
  | [] => simp only [rest, merge, insert, erase_axis]; abel
  | y :: ys =>
    rw [rest, h, rest_sub]
    simp only [merge, rest, insert, erase_add, erase_axis, Pi.add_apply, add_assoc]
    abel

private theorem insert_rest (f : L[d+1] → K) (t : K) (xs : L[d+1]) :
    insert (rest f) t xs + rest (insert f t) xs = f (xs.map erase) := by
  induction xs generalizing t f with
  | nil => simp [insert, rest, merge]
  | cons x xs ih =>
    have h : (fun ys => rest f (erase x :: ys)) =
        fun ys => merge (erase x) f ys - rest (fun zs => f (erase x :: zs)) ys := by
      funext ys
      rw [rest]
    rw [insert, h, insert_sub, rest_insert, rest, merge, List.map_cons]
    have hi := ih (fun zs => f (erase x :: zs)) (t + x 0)
    rw [← hi]
    abel

end

/-- Translation groupoid homotopy. In the auxiliary parameter the identity
retracts onto the value at the origin with the first coordinate erased. -/
theorem insert_twisted (f : K → L[d+1] → K) (t : K) (xs : L[d+1]) :
    insert (twisted f 0) t xs + twisted (insert (f 0)) t xs =
      f t xs - f 0 (xs.map erase) := by
  have hi := insert_rest (f 0) t xs
  cases xs with
  | nil => simp [insert, twisted, axis, rest, merge]
  | cons x xs =>
    have h : (fun ys => twisted f 0 (erase x :: ys)) =
        fun ys => f 0 ys - rest (f 0) (erase x :: ys) := by
      funext ys
      simp [twisted, erase]
    rw [insert, h, insert_sub, twisted, twisted, ← hi, insert]
    simp only [axis, Fin.cons_zero, zero_add]
    abel

/-- A normalized homogeneous cochain, extended by zero on other lengths.
Using integer degrees here makes degree minus one literally zero. -/
structure Valid (n : ℤ) (f : L[d] → K) : Prop where
  degree : ∀ xs, (xs.length : ℤ) ≠ n → f xs = 0
  normal : ∀ xs, 0 ∈ xs → f xs = 0

variable {n : ℤ} {f g : List (Fin d → K) → K}

theorem Valid.sub (hf : Valid n f) (hg : Valid n g) : Valid n (fun xs => f xs - g xs) where
  degree xs h := by rw [hf.degree xs h, hg.degree xs h, sub_zero]
  normal xs h := by rw [hf.normal xs h, hg.normal xs h, sub_zero]

theorem Valid.cons (hf : Valid n f) (x : V[d]) :
    Valid (n - 1) (fun xs => f (x :: xs)) where
  degree xs h := hf.degree _ (by simp only [List.length_cons]; omega)
  normal xs h := hf.normal _ (List.mem_cons_of_mem _ h)

theorem insert_zero (t : K) (xs : L[d+1]) : insert (fun _ => 0) t xs = 0 := by
  induction xs generalizing t with
  | nil => rfl
  | cons _ _ ih => rw [insert, ih, sub_zero]

theorem Valid.insert {f' : L[d+1] → K} (hf : Valid n f') (t : K) :
    Valid (n - 1) (Vector.insert f' t) where
  degree xs h := by
    induction xs generalizing f' n t with
    | nil =>
      rw [Vector.insert]
      exact hf.degree _ (by simp only [List.length_cons] at *; omega)
    | cons x xs ih =>
      rw [Vector.insert, hf.degree _ (by simp only [List.length_cons] at *; omega),
        ih (hf.cons (erase x)) _ (by simp only [List.length_cons] at *; omega), sub_zero]
  normal xs h := by
    induction xs generalizing f' n t with
    | nil => simp at h
    | cons x xs ih =>
      rw [Vector.insert, hf.normal _ (List.mem_cons_of_mem _ h)]
      rcases List.mem_cons.mp h with h | h
      · subst x
        have he : erase (0 : V[d+1]) = 0 := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [erase, Fin.tail]
        have hz : (fun ys => f' ((0 : V[d+1]) :: ys)) = fun _ => 0 := by
          funext ys
          exact hf.normal _ (by simp)
        rw [he, hz]
        rw [insert_zero, sub_zero]
      · rw [ih (hf.cons (erase x)) _ h, sub_zero]

section

private theorem rest_zero (xs : L[d]) : rest (fun _ => (0 : K)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rest, ih, sub_zero]
    cases xs <;> rfl

private theorem rest_zero_head (hf : Valid n f) (xs : L[d]) :
    rest f (0 :: xs) = f xs := by
  have h : (fun ys => f (0 :: ys)) = fun _ => 0 := by
    funext ys
    exact hf.normal _ (by simp)
  rw [rest, h, rest_zero, sub_zero]
  cases xs <;> simp [merge]

private theorem rest_normal (hf : Valid n f) (x : V[d]) (xs : L[d]) (h : 0 ∈ xs) :
    rest f (x :: xs) = 0 := by
  induction xs generalizing n f x with
  | nil => simp at h
  | cons y ys ih =>
    rw [rest, merge]
    rcases List.mem_cons.mp h with h | h
    · subst y
      rw [rest_zero_head (hf.cons x), add_zero, sub_self]
    · rw [hf.normal _ (List.mem_cons_of_mem _ h), ih (hf.cons x) y h, sub_zero]

private theorem rest_degree (hf : Valid n f) (x : V[d]) (xs : L[d])
    (h : (xs.length : ℤ) ≠ n) : rest f (x :: xs) = 0 := by
  induction xs generalizing n f x with
  | nil => rw [rest, rest, merge, hf.degree _ h, sub_zero]
  | cons y ys ih =>
    rw [rest, merge, hf.degree ((x + y) :: ys) h, ih (hf.cons x) y (by simp only [List.length_cons] at h; omega),
      sub_zero]

end

theorem valid_twisted {F : K → L[d+1] → K} (hF : ∀ t, Valid n (F t)) (t : K) :
    Valid (n + 1) (twisted F t) where
  degree xs h := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have h' : (xs.length : ℤ) ≠ n := by simp only [List.length_cons] at h; omega
      rw [twisted, (hF _).degree _ h', rest_degree (hF t) _ _ h', sub_zero]
  normal xs h := by
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [twisted]
      rcases List.mem_cons.mp h with h | h
      · subst x
        rw [rest_zero_head (hF t), Pi.zero_apply, add_zero, sub_self]
      · rw [(hF _).normal _ h, rest_normal (hF t) _ _ h, sub_zero]

theorem Valid.diff (hf : Valid n f) : Valid (n + 1) (Vector.diff f) where
  degree xs h := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have h' : (xs.length : ℤ) ≠ n := by simp only [List.length_cons] at h; omega
      rw [Vector.diff, hf.degree _ h', rest_degree hf _ _ h', sub_zero]
  normal xs h := by
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [Vector.diff]
      rcases List.mem_cons.mp h with h | h
      · subst x
        rw [rest_zero_head hf, sub_self]
      · rw [hf.normal _ h, rest_normal hf _ _ h, sub_zero]

/-- Include the remaining coordinates as the stabilizer of zero. -/
@[expose] def embed (x : V[d]) : V[d+1] := Fin.cons 0 x

/-- Extend a cochain by ignoring the first coordinate. -/
@[expose] def inflate (f : L[d] → K) (xs : L[d+1]) : K := f (xs.map Fin.tail)

/-- Restrict a cochain to vectors with first coordinate zero. -/
@[expose] def restrict (f : L[d+1] → K) (xs : L[d]) : K := f (xs.map embed)

/-- Cup product with the first linear coordinate. -/
@[expose] def cup (f : L[d] → K) : L[d+1] → K
  | [] => 0
  | x :: xs => x 0 * inflate f xs

theorem inflate_restrict (p : L[d+1] → K) (xs : L[d+1]) :
    inflate (restrict p) xs = p (xs.map erase) := by
  rw [inflate, restrict, List.map_map]
  rfl

theorem restrict_inflate (p : L[d] → K) : restrict (inflate p) = p := by
  funext xs
  have h : (Fin.tail ∘ embed : V[d] → V[d]) = id := by
    funext x j
    simp [Fin.tail, embed]
  rw [restrict, inflate, List.map_map, h, List.map_id]

section

private theorem map_rest {e : ℕ} (u : V[e] → V[d]) (hu : ∀ x y, u (x + y) = u x + u y)
    (p : L[d] → K) (xs : L[e]) :
    rest (fun ys => p (ys.map u)) xs = rest p (xs.map u) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [rest, List.map_cons, rest]
    have h := ih (fun ys => p (u x :: ys))
    simp only [List.map_cons, h]
    cases xs <;> simp [merge, hu]

private theorem embed_add (x y : V[d]) : embed (x + y) = embed x + embed y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [embed]

private theorem valid_map {e : ℕ} (u : V[e] → V[d]) (hu : u 0 = 0) (hf : Valid n f) :
    Valid n (fun ys => f (ys.map u)) where
  degree xs h := hf.degree _ (by rwa [List.length_map])
  normal xs h := hf.normal _ (List.mem_map.mpr ⟨_, h, hu⟩)

end

theorem Valid.restrict {p : L[d+1] → K} (hp : Valid n p) : Valid n (Vector.restrict p) := by
  apply valid_map embed _ hp
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [embed]

theorem Valid.inflate (hp : Valid n f) : Valid n (Vector.inflate f) :=
  valid_map Fin.tail rfl hp

theorem Valid.cup (hp : Valid n f) : Valid (n + 1) (Vector.cup f) where
  degree xs h := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [Vector.cup, hp.inflate.degree xs (by simp only [List.length_cons] at h; omega), mul_zero]
  normal xs h := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [Vector.cup]
      rcases List.mem_cons.mp h with h | h
      · subst x
        rw [Pi.zero_apply, zero_mul]
      · rw [hp.inflate.normal _ h, mul_zero]

theorem diff_inflate (p : L[d] → K) : diff (inflate p) = inflate (diff p) := by
  funext xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold inflate
    rw [diff, map_rest Fin.tail (fun _ _ => rfl), List.map_cons, diff]

theorem restrict_twisted (F : K → L[d+1] → K) :
    restrict (twisted F 0) = diff (restrict (F 0)) := by
  funext xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    unfold restrict
    rw [diff, map_rest embed embed_add, List.map_cons, twisted]
    simp [embed]

theorem restrict_diff (p : L[d+1] → K) : restrict (diff p) = diff (restrict p) := by
  simpa only [twisted_const] using restrict_twisted (fun _ => p)

theorem diff_zero : diff (fun _ : L[d] => (0 : K)) = fun _ => 0 := by
  funext xs
  cases xs <;> simp [diff, rest_zero]

theorem rest_mul (q : L[d] → K) (t : K) (xs : L[d]) :
    rest (fun ys => t * q ys) xs = t * rest q xs := by
  induction xs generalizing q with
  | nil => simp [rest]
  | cons x xs ih =>
    rw [rest, rest, ih (fun ys => q (x :: ys)), mul_sub]
    cases xs <;> rfl

theorem diff_smul (q : L[d] → K) (t : K) : diff (t • q) = t • diff q := by
  funext xs
  cases xs with
  | nil => simp [diff]
  | cons x xs =>
    change diff (fun ys => t * q ys) (x :: xs) = t * diff q (x :: xs)
    rw [diff, diff, rest_mul, mul_sub]

theorem Valid.smul (hf : Valid n f) (t : K) : Valid n (t • f) where
  degree xs h := by rw [Pi.smul_apply, hf.degree _ h, smul_zero]
  normal xs h := by rw [Pi.smul_apply, hf.normal _ h, smul_zero]

/-- The twisted boundary of a linear multiple of a cocycle gives the cup product. -/
theorem twisted_linear (p : L[d] → K) (hp : diff p = 0) :
    twisted (fun t xs => t * inflate p xs) = fun _ => cup p := by
  have h : diff (inflate p) = 0 := by rw [diff_inflate, hp]; rfl
  funext t xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hx := congrFun h (x :: xs)
    rw [diff, Pi.zero_apply] at hx
    rw [twisted, cup, rest_mul, ← sub_eq_zero.mp hx, add_mul, add_sub_cancel_left]

end Masullo.ADII.Hab.AdditiveBar.Vector
