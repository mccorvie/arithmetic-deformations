module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Cohomology
import Mathlib.Tactic.Abel

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3033–3038).
Complete, Theorem I.3.1.3.1, p. 77 (1:thm:hab-rat, lines 5725–5730).

The prism inserts an edge from the tangent projection of a vertex to the
vertex itself. Earlier edges are projected, later edges stay unchanged.
The recursion uses the diagonal invariance to start each term at zero.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open AdditiveBar

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}

section Insertion
variable (P : E →ₗ[K] E)

/-- Signed prism sum with the distinguished edge in every possible position. -/
@[expose] def insert (q : List E → K) (b : E) : List E → K
  | [] => q [b - P b]
  | x :: xs => q ((b - P b) :: x :: xs) -
      insert (fun ys => q (P x :: ys)) (b + x) xs

theorem insert_sub (q r : List E → K) (b : E) (xs : List E) :
    insert P (fun ys => q ys - r ys) b xs = insert P q b xs - insert P r b xs := by
  induction xs generalizing q r b with
  | nil => rfl
  | cons x xs ih =>
    rw [insert, ih (fun ys => q (P x :: ys)) (fun ys => r (P x :: ys)), insert, insert]
    abel

theorem insert_smul (c : K) (q : List E → K) (b : E) (xs : List E) :
    insert P (c • q) b xs = c • insert P q b xs := by
  induction xs generalizing q b with
  | nil => rfl
  | cons x xs ih =>
    rw [insert, insert, smul_sub, ← ih (fun ys => q (P x :: ys))]
    rfl

theorem insert_zero (b : E) (xs : List E) : insert P (fun _ => (0 : K)) b xs = 0 := by
  simpa only [sub_self] using insert_sub P (fun _ => (0 : K)) (fun _ => 0) b xs

private theorem rest_insert (q : List E → K) (b x : E) (xs : List E) :
    rest (insert P q b) (x :: xs) =
      -q ((b - P b + x) :: xs) + rest (fun zs => q ((b - P b) :: zs)) (x :: xs) +
      insert P (merge (P x) q) (b + x) xs +
      rest (insert P (fun zs => q (P x :: zs)) (b + x)) xs := by
  have h : (fun zs => insert P q b (x :: zs)) =
      fun zs => q ((b - P b) :: x :: zs) - insert P (fun us => q (P x :: us)) (b + x) zs := by
    funext zs
    rw [insert]
  have e : P x + (b + x - P (b + x)) = b - P b + x := by rw [map_add]; abel
  match xs with
  | [] => simp only [rest, merge, insert, e]; abel
  | y :: ys =>
    rw [rest, h, rest_sub]
    simp only [merge, rest, insert, map_add, add_assoc, show P x + (b + x - (P b + P x)) =
      b - P b + x from by abel]
    abel

private theorem insert_rest (q : List E → K) (b : E) (xs : List E) :
    insert P (rest q) b xs + rest (insert P q b) xs = q (xs.map P) := by
  induction xs generalizing b q with
  | nil => simp [insert, rest, merge]
  | cons x xs ih =>
    have h : (fun ys => rest q (P x :: ys)) =
        fun ys => merge (P x) q ys - rest (fun zs => q (P x :: zs)) ys := by
      funext ys
      rw [rest]
    rw [insert, h, insert_sub, rest_insert, rest, merge, List.map_cons]
    have hi := ih (fun zs => q (P x :: zs)) (b + x)
    rw [← hi]
    abel

private theorem insert_degree {q : List E → K}
    (hq : ∀ xs : List E, (xs.length : ℤ) ≠ n → q xs = 0)
    (b : E) (xs : List E) (h : (xs.length : ℤ) ≠ n - 1) :
    insert P q b xs = 0 := by
  induction xs generalizing q b n with
  | nil =>
    rw [insert]
    exact hq _ (by simp only [List.length_cons] at *; omega)
  | cons x xs ih =>
    rw [insert, hq _ (by simp only [List.length_cons] at *; omega),
      ih (n := n-1) (q := fun l => q (P x :: l)), sub_zero]
    · exact fun l hl => hq _ (by simp only [List.length_cons]; omega)
    · simp only [List.length_cons] at h
      omega

private theorem insert_normal {q : List E → K} (hq : ∀ xs : List E, 0 ∈ xs → q xs = 0)
    (b : E) (xs : List E) (h : 0 ∈ xs) : insert P q b xs = 0 := by
  induction xs generalizing q b with
  | nil => simp at h
  | cons x xs ih =>
    rw [insert, hq _ (List.mem_cons_of_mem _ h)]
    rcases List.mem_cons.mp h with h | h
    · subst x
      have hz : (fun ys => q (0 :: ys)) = fun _ => 0 := funext fun _ => hq _ (by simp)
      rw [map_zero, hz, insert_zero, sub_zero]
    · rw [ih (q := fun l => q (P x :: l)) (fun _ he => hq _ (List.mem_cons_of_mem _ he)) _ h,
        sub_zero]

private theorem insert_invariant (q : List E → K) (z : E) (hz : P z = z)
    (b : E) (xs : List E) : insert P q (b + z) xs = insert P q b xs := by
  have h (x : E) : x + z - P (x + z) = x - P x := by rw [map_add, hz]; abel
  induction xs generalizing q b with
  | nil => rw [insert, insert, h]
  | cons x xs ih => rw [insert, insert, h, add_right_comm b z x, ih]

private theorem insert_poly {m : ℕ} (q : (Fin m → K) → List E → K)
    (hq : ∀ l : List ((Fin m → K) → E), (∀ x ∈ l, Family x) →
      Scalar (fun a => q a (l.map (· a)))) (b : (Fin m → K) → E) (hb : Family b)
    (l : List ((Fin m → K) → E)) (hl : ∀ x ∈ l, Family x) :
    Scalar (fun a => insert P (q a) (b a) (l.map (· a))) := by
  induction l generalizing q b with
  | nil =>
    exact hq [fun a => b a - P (b a)]
      (List.forall_mem_cons.mpr ⟨hb.map (LinearMap.id - P), by simp⟩)
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp hl
    exact scalarSub
      (hq ((fun a => b a - P (b a)) :: x :: xs)
        (List.forall_mem_cons.mpr ⟨hb.map (LinearMap.id - P), hl⟩))
      (ih (fun a ys => q a (P (x a) :: ys)) (fun z hz =>
        hq ((fun a => P (x a)) :: z) (List.forall_mem_cons.mpr ⟨hx.map P, hz⟩)) _ (hb.add hx) hxs)

end Insertion


/-- Restriction to the tangent group uses the zero normal section. -/
theorem tangentCompatible (i : T →ₗ[K] E) : Compatible LinearMap.id i i :=
  fun t => ⟨t, rfl⟩

/-- Projecting all edge increments is compatible with the diagonal. -/
theorem projectionCompatible (i : T →ₗ[K] E) (p : E →ₗ[K] T) : Compatible i LinearMap.id p :=
  fun t => ⟨p (i t), rfl⟩

variable (p : E →ₗ[K] T)

/-- The homotopy is polynomial, normalized, and defined on simultaneous translation classes. -/
theorem Cochain.insert (hf : Cochain i n f) (h : p.comp i = LinearMap.id) :
    Cochain i (n-1) (insert (i.comp p) (f 0)) where
  degree := insert_degree _ (hf.degree 0)
  normal := insert_normal _ (hf.normal 0)
  invariant t := insert_invariant _ _ _ (congrArg i (LinearMap.congr_fun h t))
  poly := by
    intro m b hb l hl
    exact insert_poly _ (fun _ => f 0) (hf.poly (fun _ => 0) (fun _ => scalarConst _)) b hb l hl

theorem Cochain.on_image (hf : Cochain i n f) (t : T) : f (i t) = f 0 := by
  funext xs
  simpa only [zero_add] using hf.invariant t 0 xs

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The explicit cochain
homotopy from the identity to extension after restriction. For a retraction
`p`, the other composite is literally the identity. -/
theorem prism (hf : Cochain i n f) :
    insert (i.comp p) (delta f 0) + delta (insert (i.comp p) (f 0)) =
      f - pull p (pull i f) := by
  let P := i.comp p
  funext b xs
  have hi := insert_rest P (f 0) b xs
  have hb : f (b - P b) = f b := by
    funext l
    simpa only [map_neg, sub_eq_add_neg, P, LinearMap.comp_apply] using hf.invariant (-(p b)) b l
  have he : pull p (pull i f) b xs = f 0 (xs.map P) := by
    rw [pull, pull, hf.on_image, List.map_map]
    rfl
  simp only [Pi.add_apply, Pi.sub_apply, he]
  change insert P (delta f 0) b xs + delta (insert P (f 0)) b xs = _
  cases xs with
  | nil => simp [insert, delta, rest, merge, hb]
  | cons x xs =>
    have h : (fun ys => delta f 0 (P x :: ys)) =
        fun ys => f 0 ys - rest (f 0) (P x :: ys) := by
      funext ys
      rw [delta, zero_add, show f (P x) = f 0 from hf.on_image (p x)]
    rw [insert, h, insert_sub, delta, delta, ← hi, insert, zero_add, hb]
    abel

theorem pull_retract (h : p.comp i = LinearMap.id) (F : T → List T → K) :
    pull i (pull p F) = F := by
  have he : p ∘ i = id := funext fun t => LinearMap.congr_fun h t
  funext b xs
  rw [pull, pull, List.map_map, he, List.map_id, show p (i b) = b from congrFun he b]

local notation "H[" j "," k "]" => (cycles (j) (k) ⧸ boundaries (j) (k))

/-- Restricting to the tangent group computes cohomology in all degrees. -/
def restrictEquiv (h : p.comp i = LinearMap.id) (n : ℤ) :
    H[i,n] ≃ₗ[K] H[(LinearMap.id : T →ₗ[K] T),n] :=
  LinearEquiv.ofLinearMap (pullH (tangentCompatible i) n) (pullH (projectionCompatible i p) n)
    (LinearMap.ext fun x => pullH_retract _ _ h x)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨f, hf, he, rfl⟩ := cls_surj x
      rw [LinearMap.comp_apply, LinearMap.id_apply, pullH_cls, pullH_cls, eq_comm, cls_eq]
      refine ⟨_, hf.insert p h, ?_⟩
      have ht := prism p hf
      rw [he, show insert (i.comp p) ((0 : E → List E → K) 0) = 0 from
        funext fun b => funext (insert_zero _ b), zero_add] at ht
      exact ht)

theorem restrictEquiv_apply (h : p.comp i = LinearMap.id) (x : H[i,n]) :
    restrictEquiv p h n x = pullH (tangentCompatible i) n x := by rfl

end Masullo.ADII.Hab.TangentNerve
