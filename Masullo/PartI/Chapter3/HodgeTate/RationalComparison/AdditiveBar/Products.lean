module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Splitting
import Mathlib.Tactic.Abel

/-!
ADII v1, Theorem 10.5.1, p. 38 (`thm:hab-rat`, lines 3054–3058).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5744–5750).

In a chosen frame, degree `n` classes are indexed by subsets of `n`
coordinates. The coefficient array uses the characteristic functions
of these subsets. Reading the coordinates from left to right gives the
ordered cup products. No division by the order of a symmetric group is needed.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.AdditiveBar.Vector

variable {K : Type*} [CommRing K] {d : ℕ}
local notation "V[" m "]" => (Fin (m) → K)
local notation "L[" m "]" => List V[m]

variable {n : ℤ}

/-- Number of selected coordinates in a characteristic function. -/
@[expose] def weight (s : Fin d → Bool) : ℤ := ∑ i, if s i then (1 : ℤ) else 0

local notation "I[" r "," k "]" => {s : Fin (r) → Bool // weight s = (k)}

section

private theorem weight_tail (s : Fin (d + 1) → Bool) :
    weight s = (if s 0 then 1 else 0) + weight (Fin.tail s) := by
  rw [weight, Fin.sum_univ_succ]
  rfl

private theorem weight_cons (b : Bool) (s : Fin d → Bool) :
    weight (Fin.cons b s) = (if b then 1 else 0) + weight s := by
  rw [weight_tail, Fin.cons_zero, Fin.tail_cons]

end

/-- Subsets omitting the first coordinate. -/
def omitFirst (s : I[d,n]) : I[d+1,n] :=
  ⟨Fin.cons false s.val, by simp [weight_cons, s.property]⟩

/-- Subsets containing the first coordinate. -/
def useFirst (s : I[d,n-1]) : I[d+1,n] :=
  ⟨Fin.cons true s.val, by rw [weight_cons, s.property]; simp⟩

section

private def combine (a : I[d,n] → K) (b : I[d,n-1] → K) (s : I[d+1,n]) : K :=
  if h : s.val 0 = true then b ⟨Fin.tail s.val, by
    have h' := s.property
    rw [weight_tail, h] at h'
    simp only [ite_true] at h'
    omega⟩
  else a ⟨Fin.tail s.val, by
    have h' := s.property
    simpa only [weight_tail s.val, ite_eq_right h, zero_add] using h'⟩

private theorem combine_omit (a : I[d,n] → K) (b : I[d,n-1] → K) :
    (fun s => combine a b (omitFirst s)) = a := by
  funext s
  simp [combine, omitFirst]

private theorem combine_use (a : I[d,n] → K) (b : I[d,n-1] → K) :
    (fun s => combine a b (useFirst s)) = b := by
  funext s
  simp [combine, useFirst]

private theorem indices (s : I[d+1,n]) :
    (∃ u : I[d,n], omitFirst u = s) ∨ (∃ u : I[d,n-1], useFirst u = s) := by
  have h := s.property
  rw [weight_tail] at h
  cases hs : s.val 0 with
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false, zero_add] at h
    refine Or.inl ⟨⟨Fin.tail s.val, h⟩, Subtype.ext ?_⟩
    change Fin.cons false (Fin.tail s.val) = s.val
    rw [← hs, Fin.cons_self_tail]
  | true =>
    simp only [hs, ite_true] at h
    refine Or.inr ⟨⟨Fin.tail s.val, by omega⟩, Subtype.ext ?_⟩
    change Fin.cons true (Fin.tail s.val) = s.val
    rw [← hs, Fin.cons_self_tail]

end

/-- The coefficient of the empty product in rank zero. -/
def scalarTerm (c : I[0,n] → K) : K :=
  if h : n = 0 then c ⟨fun _ => false, by simp [weight, h]⟩ else 0

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Linear combination
of the ordered cup products of distinct linear coordinates. At each step
split the coefficients according as the first coordinate occurs or not. -/
@[expose] def products : (r : ℕ) → (k : ℤ) → (I[r,k] → K) → L[r] → K
  | 0, _, c => onEmpty (scalarTerm c)
  | r + 1, k, c =>
    inflate (products r k (fun s => c (omitFirst s))) +
    cup (products r (k - 1) (fun s => c (useFirst s)))

section

private theorem diff_onEmpty (a : K) : diff (onEmpty (d := d) a) = 0 := by
  funext xs
  match xs with
  | [] => rfl
  | [x] => simp [diff, rest, merge, onEmpty]
  | x :: y :: ys =>
    have h : rest (fun zs => onEmpty a (x :: zs)) (y :: ys) = 0 := by
      have he := congrFun (diff_zero (d := d) (K := K)) (y :: ys)
      rw [diff, zero_sub, neg_eq_zero] at he
      exact he
    rw [diff, rest, h, merge, onEmpty, onEmpty, sub_zero, sub_zero]
    rfl

private theorem scalar_cycle (c : I[0,n] → K) :
    Cycle n (onEmpty (d := 0) (scalarTerm c)) := by
  refine ⟨⟨⟨?_, ?_⟩, poly_onEmpty _⟩, diff_onEmpty _⟩
  · intro xs h
    cases xs with
    | nil =>
      have hn : n ≠ 0 := Ne.symm h
      simp [onEmpty, scalarTerm, hn]
    | cons _ _ => rfl
  · intro xs h
    cases xs with
    | nil => simp at h
    | cons _ _ => rfl

end

theorem products_cycle (c : I[d,n] → K) : Cycle n (products d n c) := by
  induction d generalizing n with
  | zero => exact scalar_cycle c
  | succ d ih =>
    rw [products]
    apply Cycle.add (ih _).inflate
    simpa only [sub_add_cancel] using (ih (n := n - 1) (fun s => c (useFirst s))).cup


theorem products_sub (a b : I[d,n] → K) :
    products d n (a - b) = products d n a - products d n b := by
  induction d generalizing n with
  | zero =>
    have hs : scalarTerm (a - b) = scalarTerm a - scalarTerm b := by
      by_cases h : n = 0 <;> simp [scalarTerm, h]
    rw [products, products, products, hs]
    funext xs
    cases xs <;> simp [onEmpty]
  | succ d ih =>
    simp only [products]
    have pull {T : Type} (u : T → I[d+1,n]) :
        (fun s => (a - b) (u s)) = (fun s => a (u s)) - (fun s => b (u s)) := rfl
    rw [pull omitFirst, pull useFirst, ih (fun s => a (omitFirst s)) (fun s => b (omitFirst s)),
      ih (n := n - 1) (fun s => a (useFirst s)) (fun s => b (useFirst s)), inflate_sub, cup_sub]
    abel

theorem products_smul (c : I[d,n] → K) (t : K) :
    products d n (t • c) = t • products d n c := by
  induction d generalizing n with
  | zero =>
    have hs : scalarTerm (t • c) = t * scalarTerm c := by
      by_cases h : n = 0 <;> simp [scalarTerm, h]
    rw [products, products, hs]
    funext xs
    cases xs <;> simp [onEmpty]
  | succ d ih =>
    simp only [products]
    have pull {T : Type} (u : T → I[d+1,n]) :
        (fun s => (t • c) (u s)) = t • (fun s => c (u s)) := rfl
    rw [pull omitFirst, pull useFirst, ih (fun s => c (omitFirst s)),
      ih (n := n - 1) (fun s => c (useFirst s)), smul_add]
    have hc : ∀ p : L[d] → K, cup (t • p) = t • cup p := by
      intro p
      funext xs
      cases xs <;> simp [cup, inflate, mul_left_comm]
    rw [hc]
    rfl

theorem products_zero : products d n (0 : I[d,n] → K) = 0 := by
  simpa only [zero_smul] using products_smul (0 : I[d,n] → K) (0 : K)

/-- Read the selected coordinates in order, multiplying the first one
on the first increment, the next one on the second increment, and so on.
With no selections the empty product has value one on the empty list. -/
@[expose] def ordered : {r : ℕ} → (Fin r → Bool) → L[r] → K
  | 0, _ => onEmpty 1
  | _ + 1, s => if s 0 then cup (ordered (Fin.tail s)) else inflate (ordered (Fin.tail s))

section

private theorem omit_injective : Function.Injective (omitFirst (d := d) (n := n)) := by
  intro s t h
  apply Subtype.ext
  simpa [omitFirst] using congrArg (fun u => Fin.tail u.val) h

private theorem use_injective : Function.Injective (useFirst (d := d) (n := n)) := by
  intro s t h
  apply Subtype.ext
  simpa [useFirst] using congrArg (fun u => Fin.tail u.val) h

private theorem omit_ne_use (s : I[d,n]) (t : I[d,n-1]) : omitFirst s ≠ useFirst t := by
  intro h
  have he := congrArg (fun u => u.val 0) h
  simp [omitFirst, useFirst] at he

end

/-- An array supported with coefficient one at a single subset gives
exactly its ordered product on the polynomial cochains. -/
theorem products_single (s : I[d,n]) :
    products d n (fun t => if s = t then (1 : K) else 0) = ordered s.val := by
  induction d generalizing n with
  | zero =>
    have hn : n = 0 := by simpa [weight] using s.property.symm
    rw [products, ordered, scalarTerm, dite_eq_left hn, ite_eq_left]
    exact Subtype.ext (Subsingleton.elim _ _)
  | succ d ih =>
    rcases indices s with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [products]
      simp only [omit_injective.eq_iff, omit_ne_use, ite_false]
      rw [ih, show (fun _ : I[d,n-1] => (0 : K)) = 0 from rfl, products_zero, cup_zero, add_zero]
      simp [ordered, omitFirst]
    · rw [products]
      have h (u : I[d,n]) : useFirst s ≠ omitFirst u := (omit_ne_use u s).symm
      simp only [use_injective.eq_iff, h, ite_false]
      rw [ih, show (fun _ : I[d,n] => (0 : K)) = 0 from rfl, products_zero,
        show inflate (0 : L[d] → K) = 0 from rfl, zero_add]
      simp [ordered, useFirst]

theorem ordered_cycle (s : I[d,n]) : Cycle n (ordered (K := K) s.val) := by
  rw [← products_single]
  exact products_cycle _

section

private theorem scalar_injective {a : I[0,n] → K} (h : scalarTerm a = 0) : a = 0 := by
  funext s
  have hn : n = 0 := by simpa [weight] using s.property.symm
  rw [scalarTerm, dite_eq_left hn] at h
  convert h using 2
  exact Subtype.ext (Subsingleton.elim _ _)

private theorem rank_zero {f : L[0] → K} (hf : Cycle n f) :
    ∃ c : I[0,n] → K, f = products 0 n c := by
  refine ⟨fun _ => f [], ?_⟩
  funext xs
  cases xs with
  | nil =>
    by_cases hn : n = 0
    · simp [products, onEmpty, scalarTerm, hn]
    · rw [hf.degree _ (by simpa using Ne.symm hn)]
      simp [products, onEmpty, scalarTerm, hn]
  | cons x xs =>
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hf.normal _ (by simp [hx])]
    rfl

end

variable [Algebra ℚ K]

/-- A linear combination of ordered products can be a boundary only when
every coefficient vanishes. -/
theorem products_boundary_iff (c : I[d,n] → K) :
    Boundary n (products d n c) ↔ c = 0 := by
  refine ⟨?_, by rintro rfl; rw [products_zero]; exact boundary_zero⟩
  induction d generalizing n with
  | zero =>
    rintro ⟨q, _, he⟩
    exact scalar_injective (congrFun he.symm [])
  | succ d ih =>
    rw [products, split_boundary_iff (products_cycle _)]
    rintro ⟨h₁, h₂⟩
    have ha := ih _ h₁
    have hb := ih _ h₂
    funext s
    rcases indices s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact congrFun ha u
    · exact congrFun hb u

section

private theorem expand_cycle {f : L[d] → K} (hf : Cycle n f) :
    ∃ c : I[d,n] → K, Boundary n (f - products d n c) := by
  induction d generalizing n with
  | zero =>
    obtain ⟨c, rfl⟩ := rank_zero hf
    exact ⟨c, by rw [sub_self]; exact boundary_zero⟩
  | succ d ih =>
    obtain ⟨g, hg, he⟩ := split_cycle hf
    obtain ⟨a, ha⟩ := ih hf.restrict
    obtain ⟨b, hb⟩ := ih hg
    refine ⟨combine a b, ?_⟩
    have hc := hb.cup
    rw [sub_add_cancel, cup_sub] at hc
    have hl := ha.inflate
    rw [inflate_sub] at hl
    rw [products, combine_omit, combine_use]
    convert he.add (hl.add hc) using 1
    abel

end

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Every normalized
polynomial cocycle in rank `d` has a unique array of coefficients on the
`n`-element coordinate subsets modulo normalized polynomial boundaries. -/
theorem unique_products {f : L[d] → K} (hf : Cycle n f) :
    ∃! c : I[d,n] → K, Boundary n (f - products d n c) := by
  obtain ⟨c, hc⟩ := expand_cycle hf
  refine ⟨c, hc, fun b hb => ?_⟩
  have h := hc.sub hb
  rw [sub_sub_sub_cancel_left, ← products_sub, products_boundary_iff] at h
  exact sub_eq_zero.mp h

/-- Above the rank every normalized polynomial cocycle is exact. -/
theorem above_rank {f : L[d] → K} (hf : Cycle n f) (hd : (d : ℤ) < n) : Boundary n f := by
  obtain ⟨c, hc, _⟩ := unique_products hf
  have he : c = 0 := by
    funext s
    exfalso
    apply hd.not_ge
    rw [← s.property, weight]
    calc
      _ ≤ ∑ _i : Fin d, (1 : ℤ) := Finset.sum_le_sum fun _ _ => by split <;> simp
      _ = _ := by simp
  rwa [he, products_zero, sub_zero] at hc

end Masullo.ADII.Hab.AdditiveBar.Vector
