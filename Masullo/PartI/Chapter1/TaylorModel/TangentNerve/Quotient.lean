module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Cochains
import Mathlib.Tactic.Abel

/-!
Complete, Theorem I.1.6.3.1, pp. 44–45 (1:thm:hab-independence, lines 3130–3176).
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3033–3038).

The actual degreewise quotient by simultaneous translation and its simplicial
operators. A splitting gives one normal point at every vertex, and a tangent
increment on every edge. We check the cochain signs by omitting vertices.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open AdditiveBar

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}
variable {r s : ℕ}

/-- Simultaneous translation in a tuple of ambient vectors. -/
@[expose] def diagonal (i : T →ₗ[K] E) (r : ℕ) : Submodule K (Fin (r+1) → E) :=
  LinearMap.range (LinearMap.pi (fun _ => i))

local notation "Q[" j "," r "]" => ((Fin ((r)+1) → E) ⧸ diagonal (j) (r))

/-- All simplicial operators act by selection of vertices. -/
def select (i : T →ₗ[K] E) (a : Fin (r+1) → Fin (s+1)) : Q[i,s] →ₗ[K] Q[i,r] :=
  Submodule.mapQ _ _ (LinearMap.pi fun j => LinearMap.proj (a j)) (by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, rfl⟩)

theorem select_mk (a : Fin (r+1) → Fin (s+1)) (y : Fin (s+1) → E) :
    select i a ((diagonal i s).mkQ y) = (diagonal i r).mkQ (y ∘ a) := by rfl

theorem select_comp {m : ℕ} (a : Fin (r+1) → Fin (s+1)) (b : Fin (s+1) → Fin (m+1)) :
    (select i a).comp (select i b) = select i (b ∘ a) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal i m).mkQ_surjective z
  simp only [LinearMap.comp_apply, select_mk, Function.comp_assoc]

theorem select_id (i : T →ₗ[K] E) (r : ℕ) :
    select i (id : Fin (r+1) → Fin (r+1)) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective z
  rw [select_mk, Function.comp_id, LinearMap.id_apply]

/-- Successive differences with the later vertex first. -/
@[expose] def diff (y : Fin (r+1) → E) (a : Fin r) : E := y a.succ - y a.castSucc

/-- Reconstruct all vertices by taking partial sums of the increments. -/
def path (b : E) (x : Fin r → E) : Fin (r+1) → E :=
  Fin.induction b (fun a z => z + x a)

theorem path_zero (b : E) (x : Fin r → E) : path b x 0 = b := by rfl

theorem path_step (b : E) (x : Fin r → E) (a : Fin r) :
    path b x a.succ = path b x a.castSucc + x a := by rfl

theorem diff_path (b : E) (x : Fin r → E) : diff (path b x) = x := by
  funext a
  rw [diff, path_step, add_sub_cancel_left]

theorem path_diff (y : Fin (r+1) → E) : path (y 0) (diff y) = y := by
  funext a
  induction a using Fin.induction with
  | zero => rw [path_zero]
  | succ a ih => rw [path_step, ih, diff, add_sub_cancel]

/-- Two lifts give the same point precisely when their increments agree
and their initial vertices differ by a tangent translation. -/
theorem quotient_eq (i : T →ₗ[K] E) (y z : Fin (r+1) → E) :
    (diagonal i r).mkQ y = (diagonal i r).mkQ z ↔
      diff y = diff z ∧ ∃ t, y 0 = z 0 + i t := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · rintro ⟨t, h⟩
    have he (a) : y a = z a + i t := by
      have hh : i t = y a - z a := congrFun h a
      rw [hh, add_sub_cancel]
    refine ⟨funext fun a => ?_, t, he 0⟩
    rw [diff, he, he, add_sub_add_right_eq_sub, diff]
  · rintro ⟨hd, t, ht⟩
    refine ⟨t, funext fun a => ?_⟩
    change i t = y a - z a
    induction a using Fin.induction with
    | zero => rw [ht, add_sub_cancel_left]
    | succ a ih =>
      have hm := congrFun hd a
      rw [diff, diff] at hm
      rw [ih]
      rw [← sub_eq_zero]
      calc
        _ = (z a.succ - z a.castSucc) - (y a.succ - y a.castSucc) := by abel
        _ = 0 := sub_eq_zero.mpr hm.symm

section Split

variable (p : E →ₗ[K] T)

/-- Projection to the chosen normal summand. -/
def normalPart (h : p.comp i = LinearMap.id) : E →ₗ[K] LinearMap.ker p :=
  (LinearMap.id - i.comp p).codRestrict _ (by
    intro b
    have he : p (i (p b)) = p b := LinearMap.congr_fun h _
    exact LinearMap.mem_ker.mpr (by simp only [LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_sub, he, sub_self]))

theorem normalPart_apply (h : p.comp i = LinearMap.id) (b : E) :
    (normalPart p h b).val = b - i (p b) := by rfl

private def splitMap (h : p.comp i = LinearMap.id) (r : ℕ) :
    Q[i,r] →ₗ[K] (Fin (r+1) → LinearMap.ker p) × (Fin r → T) :=
  (diagonal i r).liftQ
    ((LinearMap.pi fun a => (normalPart p h).comp (LinearMap.proj a)).prod
      (LinearMap.pi fun a => p.comp ((LinearMap.proj a.succ : (Fin (r+1) → E) →ₗ[K] E) -
        (LinearMap.proj a.castSucc : (Fin (r+1) → E) →ₗ[K] E)))) (by
        rintro _ ⟨t, rfl⟩
        apply LinearMap.mem_ker.mpr
        apply Prod.ext
        · funext a
          apply Subtype.ext
          change (normalPart p h (i t)).val = 0
          rw [normalPart_apply, show p (i t) = t from LinearMap.congr_fun h _, sub_self]
        · funext a
          change p (i t - i t) = 0
          rw [sub_self, map_zero])

private theorem splitMap_mk (h : p.comp i = LinearMap.id) (y : Fin (r+1) → E) :
    splitMap p h r ((diagonal i r).mkQ y) = (normalPart p h ∘ y, p ∘ diff y) := by rfl

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. In a splitting
the quotient is the product of the free choices of normal vertices and the
inhomogeneous tangent nerve. -/
def splitEquiv (h : p.comp i = LinearMap.id) (r : ℕ) :
    Q[i,r] ≃ₗ[K] (Fin (r+1) → LinearMap.ker p) × (Fin r → T) :=
  LinearEquiv.ofBijective (splitMap p h r) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective z
      rw [splitMap_mk, Prod.mk_eq_zero] at hz
      have he (a) : y a = i (p (y a)) :=
        sub_eq_zero.mp (show y a - i (p (y a)) = 0 from congrArg Subtype.val (congrFun hz.1 a))
      have hp : diff (p ∘ y) = 0 := by
        funext a
        simp only [diff, Function.comp_apply, ← map_sub]
        exact congrFun hz.2 a
      have hc (a : Fin (r+1)) : p (y a) = p (y 0) := by
        induction a using Fin.induction with
        | zero => rfl
        | succ a ih => exact (sub_eq_zero.mp (congrFun hp a)).trans ih
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨p (y 0), funext fun a => by
        change i (p (y 0)) = y a
        exact ((he a).trans (congrArg i (hc a))).symm⟩
    · rintro ⟨z, x⟩
      let y := fun a => (z a).val + i (path 0 x a)
      have hp (a) : p (y a) = path 0 x a := by
        rw [show y a = _ from rfl, map_add, LinearMap.mem_ker.mp (z a).property,
          show p (i (path 0 x a)) = _ from LinearMap.congr_fun h (path 0 x a), zero_add]
        rfl
      refine ⟨(diagonal i r).mkQ y, ?_⟩
      rw [splitMap_mk, Prod.mk.injEq]
      constructor
      · funext a
        apply Subtype.ext
        rw [Function.comp_apply, normalPart_apply, hp]
        exact add_sub_cancel_right _ _
      · funext a
        rw [Function.comp_apply, diff, map_sub, hp, hp, path_step, add_sub_cancel_left])

theorem splitEquiv_mk (h : p.comp i = LinearMap.id) (y : Fin (r+1) → E) :
    splitEquiv p h r ((diagonal i r).mkQ y) = (normalPart p h ∘ y, p ∘ diff y) :=
  splitMap_mk p h y

end Split


/-- Evaluate a cochain on a tuple of vertices. -/
@[expose] def vertices (f : E → List E → K) (y : Fin (r+1) → E) : K :=
  f (y 0) (List.ofFn (diff y))

/-- Descend along the quotient by simultaneous translation. -/
def descend (_hf : Cochain i n f) (r : ℕ) (z : Q[i,r]) : K :=
  vertices f (Function.surjInv (diagonal i r).mkQ_surjective z)

theorem descend_mk (hf : Cochain i n f) (y : Fin (r+1) → E) :
    descend hf r ((diagonal i r).mkQ y) = vertices f y := by
  obtain ⟨hd, t, ht⟩ := (quotient_eq i _ y).mp
    (Function.surjInv_eq (diagonal i r).mkQ_surjective _)
  rw [descend, vertices, hd, ht, hf.invariant, vertices]

theorem descend_path (hf : Cochain i n f) (b : E) (x : Fin r → E) :
    descend hf r ((diagonal i r).mkQ (path b x)) = f b (List.ofFn x) := by
  rw [descend_mk, vertices, path_zero, diff_path]

theorem cochain_ext (hf : Cochain i r f) (hg : Cochain i r g)
    (h : ∀ y : Fin (r+1) → E, vertices f y = vertices g y) : f = g := by
  funext b xs
  by_cases hl : xs.length = r
  · subst r
    have he := h (path b xs.get)
    rwa [vertices, vertices, path_zero, diff_path, List.ofFn_get] at he
  · have ha : (xs.length : ℤ) ≠ r := by omega
    rw [hf.degree b xs ha, hg.degree b xs ha]

/-- Repetition is exactly a zero edge in the quotient model. -/
theorem vertices_repeat (hf : Cochain i n f) (y : Fin (r+1) → E)
    (a : Fin r) (h : y a.succ = y a.castSucc) : vertices f y = 0 :=
  hf.normal _ _ (List.mem_ofFn.mpr ⟨a, sub_eq_zero.mpr h⟩)

section Faces

private theorem edges_cons (y : Fin (r+2) → E) :
    List.ofFn (diff y) = (y (Fin.succ 0) - y 0) :: List.ofFn (diff (y ∘ Fin.succ)) := by
  rw [List.ofFn_succ]
  rfl

private theorem skip (y : Fin (r+3) → E) (k : Fin (r+1)) :
    List.ofFn (diff (y ∘ k.succ.succ.succAbove)) =
      (y (Fin.succ 0) - y 0) ::
        List.ofFn (diff ((y ∘ Fin.succ) ∘ k.succ.succAbove)) := by
  rw [edges_cons]
  simp only [Function.comp_def, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

private theorem merge_first (y : Fin (r+3) → E) (q : List E → K) :
    merge (y (Fin.succ 0) - y 0) q (List.ofFn (diff (y ∘ Fin.succ))) =
      q (List.ofFn (diff (y ∘ (0 : Fin (r+2)).succ.succAbove))) := by
  rw [edges_cons, merge, edges_cons]
  simp only [Function.comp_def, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Fin.zero_succAbove]
  congr 2
  abel

private theorem rest_vertices (q : List E → K) (y : Fin (r+2) → E) :
    rest q (List.ofFn (diff y)) =
      ∑ k : Fin (r+1), (-1 : K) ^ k.val * q (List.ofFn (diff (y ∘ k.succ.succAbove))) := by
  induction r generalizing q with
  | zero => simp [rest, merge]
  | succ r ih =>
    rw [Fin.sum_univ_succ, edges_cons, rest, merge_first, ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg_one,
      neg_mul, Finset.sum_neg_distrib, skip, sub_eq_add_neg]

/-- The list differential is the alternating sum of vertex omissions. -/
theorem delta_vertices (f : E → List E → K) (y : Fin (r+2) → E) :
    vertices (delta f) y =
      ∑ k : Fin (r+2), (-1 : K) ^ k.val * vertices f (y ∘ k.succAbove) := by
  rw [vertices, edges_cons, delta, add_sub_cancel]
  rw [Fin.sum_univ_succ, ← edges_cons, rest_vertices]
  simp only [vertices, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Function.comp_apply, Fin.succ_succAbove_zero, Fin.val_succ, pow_succ, mul_neg_one,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The alternating
coface differential on functions on the actual quotient. -/
theorem descend_delta (hf : Cochain i n f) (z : Q[i,r+1]) :
    descend hf.delta (r+1) z =
      ∑ k : Fin (r+2), (-1 : K) ^ k.val * descend hf r (select i k.succAbove z) := by
  obtain ⟨y, rfl⟩ := (diagonal i (r+1)).mkQ_surjective z
  simp only [select_mk, descend_mk, delta_vertices]

end Faces

end Masullo.ADII.Hab.TangentNerve
