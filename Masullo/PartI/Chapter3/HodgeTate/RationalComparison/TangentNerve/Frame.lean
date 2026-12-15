module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Products

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3040–3058).
Complete, Theorem I.3.1.3.1, p. 77 (1:thm:hab-rat, lines 5732–5750).

Identify functions on the quotient by the full diagonal in a frame with the
existing normalized additive bar cochains. Then identify the map on arbitrary
wedges by evaluating on the increasingly ordered exterior basis.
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
variable {d : ℕ}
local notation "V" => (Fin d → K)
local notation "IdV" => (LinearMap.id : V →ₗ[K] V)
local notation "B[" k "]" => (Vector.cycles K d (k) ⧸ Vector.boundaries K d (k))

section Tests
open MvPolynomial

theorem family_pi {m : ℕ} {x : (Fin m → K) → V}
    (hx : ∀ a, Scalar (fun t => x t a)) : Family x := by
  intro u
  choose p hp using hx
  let b := Pi.basisFun K (Fin d)
  refine ⟨∑ j, p j * C (u (b j)), fun t => ?_⟩
  have h := congrArg u (b.sum_repr (x t))
  simp only [map_sum, map_smul, smul_eq_mul, b, Pi.basisFun_repr] at h
  simpa only [map_sum, map_mul, hp, eval_C] using h

theorem scalar_eval {m : ℕ} {α : Type*} (x : (Fin m → K) → α → K)
    (hx : ∀ j, Scalar (fun a => x a j)) (p : MvPolynomial α K) :
    Scalar (fun a => eval (x a) p) := by
  choose q hq using hx
  refine ⟨aeval q p, fun a => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, hq, eval_X]

private theorem poly_bar {F : V → List V → K} (h : Polynomial F) :
    Vector.Poly (F 0) := by
  apply Vector.poly_iff.mpr
  intro r
  let e := Fintype.equivFin (Fin r × Fin d)
  let l := List.ofFn (fun i : Fin r => fun a : Fin _ → K => fun j : Fin d => a (e (i, j)))
  have hl : ∀ x ∈ l, Family x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact family_pi fun j => ⟨X (e (i, j)), fun _ => eval_X _⟩
  obtain ⟨p, hp⟩ := h (fun _ => 0) (fun _ => scalarConst _) _ hl
  refine ⟨rename e.symm p, fun x => ?_⟩
  rw [eval_rename, hp]
  simp [l, List.map_ofFn, Function.comp_def]

private theorem poly_const {q : List V → K} (hq : Vector.Poly q) :
    Polynomial (fun _ : V => q) := by
  intro m b hb l hl
  obtain ⟨p, hp⟩ := hq.represented l.length
  let x (a : Fin m → K) (i : Fin l.length × Fin d) := l.get i.1 a i.2
  have eq : (fun a => q (l.map (· a))) = fun a => eval (x a) p := by
    funext a
    have h := hp (fun i => l.get i a)
    rw [show List.ofFn (fun i => l.get i a) = l.map (· a) by
      simpa only [Function.comp_def, List.ofFn_get] using
        (List.map_ofFn (f := l.get) (g := fun x => x a)).symm] at h
    exact h.symm
  rw [eq]
  exact scalar_eval x (fun j => hl _ (List.get_mem l j.1) (LinearMap.proj j.2)) p

end Tests

section Comparison

variable {F : (Fin d → K) → List (Fin d → K) → K} {q : List (Fin d → K) → K}

private theorem rest_bar (p : List V → K) (xs : List V) :
    rest p xs = Vector.rest p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [rest, Vector.rest, ih]
    cases xs <;> rfl

/-- Evaluation on increments, starting at zero. -/
theorem cochain_bar (hf : Cochain IdV n F) : Vector.Cochain n (F 0) :=
  ⟨⟨hf.degree 0, hf.normal 0⟩, poly_bar hf.poly⟩

/-- Regard a bar cochain as a function independent of the initial lift. -/
theorem bar_cochain (hq : Vector.Cochain n q) : Cochain IdV n (fun _ => q) :=
  ⟨fun _ => hq.degree, fun _ => hq.normal, fun _ _ _ => rfl, poly_const hq.poly⟩

theorem delta_bar (hf : Cochain IdV n F) (b : V) :
    delta F b = Vector.diff (F 0) := by
  have h (a : V) : F a = F 0 := hf.on_image a
  funext xs
  cases xs with
  | nil => rfl
  | cons x xs => rw [delta, h (b+x), h b, rest_bar, Vector.diff]

theorem boundary_bar (hf : Cochain IdV n F) :
    Boundary IdV n F ↔ Vector.Boundary n (F 0) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p 0, cochain_bar hp, (delta_bar hp 0).symm⟩
  · rintro ⟨p, hp, he⟩
    refine ⟨_, bar_cochain hp, funext fun b => ?_⟩
    rw [delta_bar (bar_cochain hp)]
    exact he.trans (hf.on_image b).symm

private def atZero (K : Type*) [CommRing K] (d : ℕ) (n : ℤ) :
    cycles (LinearMap.id : (Fin d → K) →ₗ[K] (Fin d → K)) n →ₗ[K] Vector.cycles K d n where
  toFun F := ⟨F.val 0, (Vector.mem_cycles _).mpr (by
    obtain ⟨hf, he⟩ := mem_cycles.mp F.property
    exact ⟨cochain_bar hf, by rw [← delta_bar hf 0, he]; rfl⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def atZeroH (n : ℤ) : H[IdV,n] →ₗ[K] B[n] :=
  Submodule.mapQ _ _ (atZero K d n) (by
    intro F hF
    exact (Vector.mem_boundaries _).mpr
      ((boundary_bar (mem_cycles.mp F.property).1).mp (mem_boundaries.mp hF)))

variable (K d) in
/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The additive group
case recovers exactly the polynomial cohomology of `AdditiveBar.Vector`. -/
def barEquiv (n : ℤ) : H[IdV,n] ≃ₗ[K] B[n] :=
  LinearEquiv.ofBijective (atZeroH n) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x h
      obtain ⟨F, rfl⟩ := (boundaries IdV n).mkQ_surjective x
      change (Vector.boundaries K d n).mkQ (atZero K d n F) = 0 at h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Vector.mem_boundaries] at h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_boundaries]
      exact (boundary_bar (mem_cycles.mp F.property).1).mpr h
    · intro y
      obtain ⟨q, rfl⟩ := (Vector.boundaries K d n).mkQ_surjective y
      have hq := (Vector.mem_cycles _).mp q.property
      refine ⟨cls (bar_cochain hq.toCochain) ?_, ?_⟩
      · exact funext fun b => (delta_bar (bar_cochain hq.toCochain) b).trans hq.closed
      · rw [cls_mk]
        rfl)

theorem barEquiv_cls (hf : Cochain IdV n F) (he : delta F = 0) :
    barEquiv K d n (cls hf he) = (Vector.boundaries K d n).mkQ
      ⟨F 0, (Vector.mem_cycles _).mpr
        ⟨cochain_bar hf, by rw [← delta_bar hf 0, he]; rfl⟩⟩ := by
  rw [cls_mk]
  rfl

end Comparison


section Ordered

variable {r : ℕ}

/-- Remove an unselected leading coordinate from an increasing enumeration. -/
private theorem shift_indices (s : Fin (d+1) → Bool) (w : Fin r → Fin (d+1))
    (hw : StrictMono w) (hz : ∀ a, w a ≠ 0)
    (hs : ∀ j : Fin d, s j.succ = true ↔ ∃ a, w a = j.succ) :
    ∃ w' : Fin r → Fin d, (∀ a, w a = (w' a).succ) ∧ StrictMono w' ∧
      (∀ j, Fin.tail s j = true ↔ ∃ a, w' a = j) := by
  let w' := fun a => (w a).pred (hz a)
  have e (a : Fin r) : w a = (w' a).succ := (Fin.succ_pred _ _).symm
  refine ⟨w', e, ?_, ?_⟩
  · intro a b hab
    have h := hw hab
    rwa [e a, e b, Fin.succ_lt_succ_iff] at h
  · intro j
    change s j.succ = true ↔ _
    simp only [hs, e, Fin.succ_inj]

private theorem ordered_edges (s : Fin d → Bool) (w : Fin r → Fin d) (hw : StrictMono w)
    (hs : ∀ j, s j = true ↔ ∃ a, w a = j) (u : Fin d → Module.Dual K E)
    (b : E) (xs : List E) :
    edges (u ∘ w) b xs = Vector.ordered s (xs.map (fun x j => u j x)) := by
  induction d generalizing r b xs with
  | zero =>
    cases r with
    | zero => cases xs <;> rfl
    | succ r => exact Fin.elim0 (w 0)
  | succ d ih =>
    rw [Vector.ordered]
    split
    next h =>
      obtain ⟨a, ha⟩ := (hs 0).mp h
      cases r with
      | zero => exact Fin.elim0 a
      | succ r =>
        have h0 : w 0 = 0 := le_antisymm ((hw.monotone (Fin.zero_le a)).trans_eq ha) (Fin.zero_le _)
        have hpos (k : Fin r) : w k.succ ≠ 0 :=
          ne_of_gt (h0 ▸ hw (Fin.succ_pos k) : 0 < w k.succ)
        have htail (j : Fin d) : s j.succ = true ↔ ∃ k : Fin r, w k.succ = j.succ := by
          rw [hs]
          constructor
          · rintro ⟨k, hk⟩
            cases k using Fin.cases with
            | zero => exact ((Fin.succ_ne_zero j) (hk.symm.trans h0)).elim
            | succ k => exact ⟨k, hk⟩
          · rintro ⟨k, hk⟩
            exact ⟨_, hk⟩
        obtain ⟨w', e, hw', hs'⟩ := shift_indices s (fun k : Fin r => w k.succ)
          (fun _ _ h => hw (Fin.succ_lt_succ_iff.mpr h)) hpos htail
        cases xs with
        | nil => rfl
        | cons x xs =>
          have eq : Fin.tail (u ∘ w) = Fin.tail u ∘ w' := funext fun k => congrArg u (e k)
          rw [edges, prefixEdge, eq, ih _ _ hw' hs', List.map_cons, Vector.cup,
            Vector.inflate, List.map_map, Function.comp_apply, h0]
          rfl
    next h =>
      have hz (a : Fin r) : w a ≠ 0 := fun e => h ((hs 0).mpr ⟨_, e⟩)
      obtain ⟨w', e, hw', hs'⟩ := shift_indices s w hw hz (fun j => hs j.succ)
      have eq : u ∘ w = Fin.tail u ∘ w' := funext fun k => congrArg u (e k)
      rw [eq, ih _ _ hw' hs', Vector.inflate, List.map_map]
      rfl

/-- The selected differences occur in the order used by the exterior basis. -/
theorem edges_ordered (s : Set.powersetCard (Fin d) r) :
    edges ((Pi.basisFun K (Fin d)).dualBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s) 0 =
      Vector.ordered ((Vector.subsets d r).symm s).val := by
  let w := Set.powersetCard.ofFinEmbEquiv.symm s
  have hs (j : Fin d) : ((Vector.subsets d r).symm s).val j = true ↔ ∃ a, w a = j := by
    rw [Vector.subsets_symm_apply, decide_eq_true_eq]
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j).symm
  funext xs
  rw [ordered_edges _ w w.strictMono hs]
  simp only [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
  exact congrArg _ (List.map_id xs)

variable [Algebra ℚ K]

/-- The map defined on arbitrary wedges agrees with the computed bar
equivalence on the nose, including the order and coefficient of each product. -/
theorem barEquiv_edgeMap (x : ⋀[K]^r (Module.Dual K V)) :
    barEquiv K d r (edgeMap IdV r x) = Vector.exteriorEquiv K d r x := by
  suffices (barEquiv K d r).toLinearMap.comp (edgeMap IdV r) =
      (Vector.exteriorEquiv K d r).toLinearMap from LinearMap.congr_fun this x
  apply ((Pi.basisFun K (Fin d)).dualBasis.exteriorPower r).ext
  intro s
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    Vector.exteriorEquiv_ordered, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    edgeMap_ι, barEquiv_cls]
  apply congrArg (Vector.boundaries K d r).mkQ
  exact Subtype.ext (edges_ordered s)

end Ordered

end Masullo.ADII.Hab.TangentNerve
