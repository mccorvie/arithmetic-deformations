module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Retraction
import Mathlib.Tactic.Ring

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3054–3060).
Complete, Theorem I.3.1.3.1, p. 77 (1:thm:hab-rat, lines 5744–5752).

A product of successive linear differences is alternating in cohomology.
The primitive for an adjacent transposition uses the product of the two
linear forms on a single edge. This works before any choice of frame.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open AdditiveBar

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}

local notation "H[" j "," k "]" => (cycles (j) (k) ⧸ boundaries (j) (k))

/-- Cup with a scalar function of the first edge. -/
@[expose] def prefixEdge (u : E → K) (F : E → List E → K) (b : E) : List E → K
  | [] => 0
  | x :: xs => u x * F (b + x) xs

section

private theorem prefix_cochain (hf : Cochain i n f) (u : E → K) (hz : u 0 = 0)
    (hu : ∀ {m : ℕ} (x : (Fin m → K) → E), Family x → Scalar (fun a => u (x a))) :
    Cochain i (n+1) (prefixEdge u f) where
  degree b xs h := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [prefixEdge, hf.degree _ _ (by simp only [List.length_cons] at h; omega), mul_zero]
  normal b xs h := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [prefixEdge]
      rcases List.mem_cons.mp h with h | h
      · subst x
        rw [hz, zero_mul]
      · rw [hf.normal _ _ h, mul_zero]
  invariant t b xs := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [prefixEdge, prefixEdge, add_right_comm, hf.invariant]
  poly := by
    intro m b hb l hl
    cases l with
    | nil => exact scalarConst 0
    | cons x xs =>
      obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp hl
      exact scalarMul (hu _ hx) (hf.poly _ (hb.add hx) xs hxs)

private theorem delta_prefix (u : E → K) (F : E → List E → K) (b x y : E) (ys : List E) :
    delta (prefixEdge u F) b (x :: y :: ys) =
      (u y - u (x + y) + u x) * F (b + x + y) ys - u x * delta F (b + x) (y :: ys) := by
  have e : (fun l => prefixEdge u F b (x :: l)) = fun l => u x * F (b + x) l := by
    funext l
    rw [prefixEdge]
  rw [delta, rest, e, rest_mul, merge, prefixEdge, prefixEdge, delta, add_assoc]
  ring

private theorem delta_linear (u : Module.Dual K E) (F : E → List E → K) :
    delta (prefixEdge u F) = -prefixEdge u (delta F) := by
  funext b xs
  match xs with
  | [] => simp [delta, prefixEdge]
  | [x] => simp [delta, prefixEdge, rest, merge]
  | x :: y :: ys =>
    rw [delta_prefix, map_add, Pi.neg_apply, Pi.neg_apply, prefixEdge]
    ring

private theorem prefix_closed (u : Module.Dual K E) (he : delta f = 0) :
    delta (prefixEdge u f) = 0 := by
  rw [delta_linear, he]
  funext b xs
  cases xs <;> simp [prefixEdge]

private theorem prefix_linear (hf : Cochain i n f) (u : Module.Dual K E) :
    Cochain i (n+1) (prefixEdge u f) :=
  prefix_cochain hf u (map_zero u) (fun _ hx => hx u)

private theorem prefix_boundary (hf : Boundary i n f) (u : Module.Dual K E) :
    Boundary i (n+1) (prefixEdge u f) := by
  obtain ⟨q, hq, rfl⟩ := hf
  refine ⟨0 - prefixEdge u q, cochain_zero.sub ?_, ?_⟩
  · simpa only [sub_add_cancel, add_sub_cancel_right] using prefix_linear hq u
  · rw [delta_sub, delta_zero, delta_linear, zero_sub, neg_neg]

private theorem anti (u v : Module.Dual K E) (hf : Cochain i n f) (he : delta f = 0) :
    Boundary i (n+1+1) (prefixEdge u (prefixEdge v f) + prefixEdge v (prefixEdge u f)) := by
  let q (x : E) := u x * v x
  have hq : Cochain i (n+1) (prefixEdge q f) :=
    prefix_cochain hf q (by simp [q]) (fun _ hx => scalarMul (hx u) (hx v))
  refine ⟨0 - prefixEdge q f, cochain_zero.sub (by simpa using hq), ?_⟩
  rw [delta_sub, delta_zero, zero_sub]
  funext b xs
  match xs with
  | [] => simp [delta, prefixEdge]
  | [x] => simp [delta, prefixEdge, rest, merge]
  | x :: y :: ys =>
    simp only [Pi.neg_apply, delta_prefix, he, Pi.zero_apply, Pi.add_apply, prefixEdge, q, map_add]
    ring

private theorem square [Algebra ℚ K] (u : Module.Dual K E)
    (hf : Cochain i n f) (he : delta f = 0) :
    Boundary i (n+1+1) (prefixEdge u (prefixEdge u f)) := by
  obtain ⟨q, hq, h⟩ := anti u u hf he
  refine ⟨_, hq.smul (algebraMap ℚ K (1 / 2)), ?_⟩
  have e : algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) = 1 := by
    rw [← map_add, show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num, map_one]
  rw [delta_smul, h, smul_add, ← add_smul, e, one_smul]

end

/-- Coefficient one, supported on lists of length zero. -/
@[expose] def unitTerm (_ : E) : List E → K
  | [] => 1
  | _ :: _ => 0

private theorem unit_cochain : Cochain i 0 unitTerm where
  degree _ xs h := by cases xs <;> simp_all [unitTerm]
  normal _ xs h := by cases xs <;> simp_all [unitTerm]
  invariant _ _ _ := rfl
  poly := by
    intro m b hb l hl
    cases l
    · exact scalarConst 1
    · exact scalarConst 0

private theorem unit_closed : delta (unitTerm : E → List E → K) = 0 := by
  funext b xs
  match xs with
  | [] => rfl
  | [x] => simp [delta, rest, merge, unitTerm]
  | x :: y :: ys =>
    have hz : (fun l => unitTerm b (x :: l)) = fun _ => (0 : K) := by
      funext l
      rw [unitTerm]
    rw [delta, rest, hz, rest_zero, merge, unitTerm, unitTerm, sub_zero, sub_zero]
    rfl

/-- Ordered product with one linear function per successive difference. -/
@[expose] def edges : ∀ {r : ℕ}, (Fin r → Module.Dual K E) → E → List E → K
  | 0, _ => unitTerm
  | _+1, v => prefixEdge (v 0) (edges (Fin.tail v))

variable {r : ℕ}

theorem edges_cochain (i : T →ₗ[K] E) (v : Fin r → Module.Dual K E) :
    Cochain i r (edges v) := by
  induction r with
  | zero => exact unit_cochain
  | succ r ih =>
    rw [edges, Nat.cast_succ]
    exact prefix_linear (ih _) _

theorem edges_closed (v : Fin r → Module.Dual K E) : delta (edges v) = 0 := by
  induction r with
  | zero => exact unit_closed
  | succ r ih => rw [edges]; exact prefix_closed _ (ih _)

theorem edges_ofFn (v : Fin r → Module.Dual K E) (b : E) (x : Fin r → E) :
    edges v b (List.ofFn x) = ∏ a, v a (x a) := by
  induction r generalizing b with
  | zero => simp [edges, unitTerm]
  | succ r ih =>
    rw [edges, List.ofFn_succ, prefixEdge, ih, Fin.prod_univ_succ]
    rfl


section Alternating

private theorem prefix_add (u : Module.Dual K E) (f g : E → List E → K) :
    prefixEdge u (f + g) = prefixEdge u f + prefixEdge u g := by
  funext b xs
  cases xs <;> simp [prefixEdge, mul_add]

private theorem prefix_smul (u : Module.Dual K E) (c : K) (f : E → List E → K) :
    prefixEdge u (c • f) = c • prefixEdge u f := by
  funext b xs
  cases xs <;> simp [prefixEdge, mul_left_comm]

private theorem edges_add (v : Fin r → Module.Dual K E) (a : Fin r) (u w : Module.Dual K E) :
    edges (Function.update v a (u + w)) =
      edges (Function.update v a u) + edges (Function.update v a w) := by
  induction r with
  | zero => exact Fin.elim0 a
  | succ r ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [edges, Function.update_self, Fin.tail_update_zero]
      funext b xs
      cases xs <;> simp [prefixEdge, add_mul]
    | succ a =>
      simp only [edges, Function.update_of_ne (Fin.succ_ne_zero a).symm,
        Fin.tail_update_succ, ih, prefix_add]

private theorem edges_smul (v : Fin r → Module.Dual K E) (a : Fin r) (c : K) (u : Module.Dual K E) :
    edges (Function.update v a (c • u)) = c • edges (Function.update v a u) := by
  induction r with
  | zero => exact Fin.elim0 a
  | succ r ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [edges, Function.update_self, Fin.tail_update_zero]
      funext b xs
      cases xs <;> simp [prefixEdge, mul_assoc]
    | succ a =>
      simp only [edges, Function.update_of_ne (Fin.succ_ne_zero a).symm,
        Fin.tail_update_succ, ih, prefix_smul]

variable [Algebra ℚ K]

private theorem prefix_repeat (i : T →ₗ[K] E) (v : Fin r → Module.Dual K E) (a : Fin r) :
    Boundary i (r + 1 : ℤ) (prefixEdge (v a) (edges v)) := by
  induction r with
  | zero => exact Fin.elim0 a
  | succ r ih =>
    rw [edges, Nat.cast_succ]
    cases a using Fin.cases with
    | zero => exact square _ (edges_cochain i _) (edges_closed _)
    | succ a =>
      have ht := anti (v a.succ) (v 0) (edges_cochain i (Fin.tail v)) (edges_closed _)
      have hx := prefix_boundary (ih (Fin.tail v) a) (v 0)
      have hh := ht.sub hx
      change Boundary i _ (_ + prefixEdge (v 0) (prefixEdge (v a.succ) (edges (Fin.tail v))) -
        prefixEdge (v 0) (prefixEdge (v a.succ) (edges (Fin.tail v)))) at hh
      rwa [add_sub_cancel_right] at hh

/-- A repeated linear form gives a polynomial boundary in every arity. -/
theorem edges_repeat (i : T →ₗ[K] E) (v : Fin r → Module.Dual K E) (a b : Fin r)
    (hv : v a = v b) (hne : a ≠ b) : Boundary i r (edges v) := by
  induction r with
  | zero => exact Fin.elim0 a
  | succ r ih =>
    rw [edges, Nat.cast_succ]
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hne rfl).elim
    · rw [hv]
      exact prefix_repeat i (Fin.tail v) _
    · rw [← hv]
      exact prefix_repeat i (Fin.tail v) _
    · rename_i a b
      exact prefix_boundary (ih (Fin.tail v) a b hv (fun e => hne (congrArg Fin.succ e))) _

private def edgeAlt (i : T →ₗ[K] E) (r : ℕ) :
    AlternatingMap K (Module.Dual K E) H[i,r] (Fin r) := by
  refine ⟨MultilinearMap.mk' (fun v => cls (edges_cochain i v) (edges_closed v)) ?_ ?_, ?_⟩
  · intro v a u w
    simp only [cls_mk, ← map_add]
    apply congrArg (boundaries i r).mkQ
    exact Subtype.ext (edges_add v a u w)
  · intro v a c u
    simp only [cls_mk, ← map_smul]
    apply congrArg (boundaries i r).mkQ
    exact Subtype.ext (edges_smul v a c u)
  · intro v a b hv hne
    change cls (edges_cochain i v) (edges_closed v) = 0
    rw [cls_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_boundaries.mpr (edges_repeat i v a b hv hne)

/-- The natural map defined by the ordered product of ambient linear differences. -/
def edgeMap (i : T →ₗ[K] E) (r : ℕ) : (⋀[K]^r (Module.Dual K E)) →ₗ[K] H[i,r] :=
  exteriorPower.alternatingMapLinearEquiv (edgeAlt i r)

theorem edgeMap_ι (i : T →ₗ[K] E) (v : Fin r → Module.Dual K E) :
    edgeMap i r (exteriorPower.ιMulti K r v) = cls (edges_cochain i v) (edges_closed v) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (edgeAlt i r) v

variable {S D : Type*} [AddCommGroup S] [Module K S] [AddCommGroup D] [Module K D]
variable {j : S →ₗ[K] D} {u : E →ₗ[K] D}

theorem pull_edges (u : E →ₗ[K] D) (v : Fin r → Module.Dual K D) :
    pull u (edges v) = edges (fun a => (v a).comp u) := by
  induction r with
  | zero =>
    funext b xs
    cases xs <;> rfl
  | succ r ih =>
    rw [edges, edges]
    funext b xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      have he := congrFun (congrFun (ih (Fin.tail v)) (b + x)) xs
      rw [pull, map_add] at he
      rw [pull, List.map_cons, prefixEdge, he, prefixEdge]
      rfl

/-- Naturality for arbitrary compatible maps of ambient modules. -/
theorem pullH_edgeMap (hu : Compatible i j u) (x : ⋀[K]^r (Module.Dual K D)) :
    pullH hu r (edgeMap j r x) = edgeMap i r (exteriorPower.map r u.dualMap x) := by
  suffices (pullH hu r).comp (edgeMap j r) =
      (edgeMap i r).comp (exteriorPower.map r u.dualMap) from LinearMap.congr_fun this x
  apply LinearMap.ext_on (exteriorPower.ιMulti_span K r (Module.Dual K D))
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.comp_apply, edgeMap_ι, pullH_cls, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, edgeMap_ι, cls_eq, pull_edges]
  convert boundary_zero using 1
  exact sub_self _

end Alternating

end Masullo.ADII.Hab.TangentNerve
