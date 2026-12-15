module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Functions

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3033–3060).
Complete, Theorem I.3.1.3.1, p. 77 (1:thm:hab-rat, lines 5725–5752).

Normalized cocycles and boundaries in the symmetric algebras of the quotient duals.
We take the alternating sum of the actual cofaces. Expansion in edge coordinates
intertwines the differentials and computes the quotient of cycles by boundaries.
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
local notation "Q[" j "," r "]" => ((Fin ((r)+1) → E) ⧸ diagonal (j) (r))
local notation "O[" j "," t "]" => SymmetricAlgebra K (Module.Dual K Q[j,t])
variable {r s : ℕ}

/-- Pullback on the coordinate algebra for a selection of vertices. -/
@[expose] def reindex (i : T →ₗ[K] E) (a : Fin (r+1) → Fin (s+1)) : O[i,r] →ₐ[K] O[i,s] :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι K _).comp (select i a).dualMap)

theorem value_reindex (a : Fin (r+1) → Fin (s+1)) (z : Q[i,s]) (w : O[i,r]) :
    value z (reindex i a w) = value (select i a z) w := by
  suffices (value z).comp (reindex i a) = value (select i a z) from DFunLike.congr_fun this w
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change value z (reindex i a (SymmetricAlgebra.ι K _ l)) =
    value (select i a z) (SymmetricAlgebra.ι K _ l)
  rw [reindex, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, value_ι, value_ι]
  rfl

/-- The alternating coface differential on symmetric algebras. -/
@[expose] def coboundary (i : T →ₗ[K] E) (r : ℕ) : O[i,r] →ₗ[K] O[i,r+1] :=
  ∑ a : Fin (r+2), ((-1 : K) ^ a.val) • (reindex i a.succAbove).toLinearMap

theorem value_coboundary (w : O[i,r]) (y : Fin (r+2) → E) :
    value ((diagonal i (r+1)).mkQ y) (coboundary i r w) =
      vertices (delta (expand i r w)) y := by
  rw [delta_vertices]
  simp only [coboundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    AlgHom.toLinearMap_apply, smul_eq_mul, value_reindex, select_mk, vertices_expand]

theorem Normalized.coboundary {w : O[i,r]} (hw : Normalized i r w) :
    Normalized i (r+1) (coboundary i r w) := by
  intro y j e
  rw [value_coboundary]
  exact vertices_repeat (expand_cochain hw).delta y j e

theorem expand_coboundary {w : O[i,r]} (hw : Normalized i r w) :
    expand i (r+1) (coboundary i r w) = delta (expand i r w) := by
  apply cochain_ext (expand_cochain hw.coboundary)
    (by rw [Nat.cast_succ]; exact (expand_cochain hw).delta)
  intro y
  rw [vertices_expand, value_coboundary]

section Faithful
variable [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E] (p : E →ₗ[K] T)

theorem expand_injective (h : p.comp i = LinearMap.id) (r : ℕ) :
    Function.Injective (expand i r) := by
  let := projective_quotient p h r
  intro a b he
  apply value_ext
  intro z
  obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective z
  rw [← vertices_expand, ← vertices_expand, he]

theorem coboundary_closed (h : p.comp i = LinearMap.id) {w : O[i,r]} (hw : Normalized i r w) :
    coboundary i r w = 0 ↔ delta (expand i r w) = 0 := by
  rw [← expand_coboundary hw, ← expansion_apply]
  exact (map_eq_zero_iff _ (show Function.Injective (expansion i (r+1)) from
    expand_injective p h _)).symm

theorem coboundary_sq (h : p.comp i = LinearMap.id) {w : O[i,r]} (hw : Normalized i r w) :
    coboundary i (r+1) (coboundary i r w) = 0 := by
  rw [coboundary_closed p h hw.coboundary, expand_coboundary hw, delta_delta]

end Faithful

/-- Normalized polynomial cocycles in the symmetric algebra. -/
def functionCycles (i : T →ₗ[K] E) (r : ℕ) : Submodule K O[i,r] where
  carrier := {w | Normalized i r w ∧ coboundary i r w = 0}
  zero_mem' := ⟨fun _ _ _ => map_zero _, map_zero _⟩
  add_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    exact ⟨fun y j e => by rw [map_add, ha y j e, hb y j e, add_zero],
      by rw [map_add, ea, eb, add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha, ea⟩
    exact ⟨fun y j e => by rw [map_smul, ha y j e, smul_zero],
      by rw [map_smul, ea, smul_zero]⟩

theorem mem_functionCycles {w : O[i,r]} :
    w ∈ functionCycles i r ↔ Normalized i r w ∧ coboundary i r w = 0 := Iff.rfl

private def expandCycles (i : T →ₗ[K] E) (r : ℕ) : functionCycles i r →ₗ[K] cycles i r :=
  ((expansion i r).comp (functionCycles i r).subtype).codRestrict _ (by
    intro w
    obtain ⟨hw, he⟩ := mem_functionCycles.mp w.property
    apply mem_cycles.mpr
    rw [LinearMap.comp_apply, Submodule.subtype_apply, expansion_apply]
    refine ⟨expand_cochain hw, ?_⟩
    rw [← expand_coboundary hw, he, ← expansion_apply, map_zero])

/-- Boundaries transported by expansion. The next two theorems identify
this submodule intrinsically, including in degree zero. -/
def functionBoundaries (i : T →ₗ[K] E) (r : ℕ) : Submodule K (functionCycles i r) :=
  (boundaries i r).comap (expandCycles i r)

theorem mem_functionBoundaries {w : functionCycles i r} :
    w ∈ functionBoundaries i r ↔ Boundary i r (expand i r w.val) := by
  rw [functionBoundaries, Submodule.mem_comap, mem_boundaries]
  rfl

variable [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E] (p : E →ₗ[K] T)

theorem functionBoundaries_zero (h : p.comp i = LinearMap.id) : functionBoundaries i 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  obtain ⟨q, hq, he⟩ := mem_functionBoundaries.mp hw
  have hz : q = 0 := funext fun b => funext fun xs => hq.degree _ _ (by omega)
  rw [hz, delta_zero] at he
  change w = 0
  apply Subtype.ext
  apply expand_injective p h 0
  exact he.symm.trans (map_zero (expansion i 0)).symm

theorem functionBoundaries_succ (h : p.comp i = LinearMap.id) (w : functionCycles i (r+1)) :
    w ∈ functionBoundaries i (r+1) ↔
      ∃ a : O[i,r], Normalized i r a ∧ coboundary i r a = w.val := by
  rw [mem_functionBoundaries, Nat.cast_succ, Boundary, add_sub_cancel_right]
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨a, ⟨ha, rfl⟩, _⟩ := expand_unique p h hq
    exact ⟨a, ha, expand_injective p h _ ((expand_coboundary ha).trans he)⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨_, expand_cochain ha, by rw [← he, expand_coboundary ha]⟩

local notation "FH[" j "," t "]" => (functionCycles (j) (t) ⧸ functionBoundaries (j) (t))

/-- Expansion identifies the two cohomology quotients. -/
def expansionEquiv (h : p.comp i = LinearMap.id) (r : ℕ) : FH[i,r] ≃ₗ[K] H[i,r] :=
  LinearEquiv.ofBijective (Submodule.mapQ (functionBoundaries i r) _ (expandCycles i r) le_rfl) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨w, rfl⟩ := (functionBoundaries i r).mkQ_surjective x
      change (boundaries i r).mkQ (expandCycles i r w) = 0 at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
    · intro y
      obtain ⟨f, hf, he, rfl⟩ := cls_surj y
      obtain ⟨a, ⟨ha, rfl⟩, _⟩ := expand_unique p h hf
      refine ⟨(functionBoundaries i r).mkQ ⟨a, mem_functionCycles.mpr
        ⟨ha, (coboundary_closed p h ha).mpr he⟩⟩, ?_⟩
      rw [cls_mk]
      rfl)

variable [Module.Finite K T] [Module.Projective K T]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Cohomology of
normalized functions on the quotient nerve in every degree. -/
def functionEquiv (h : p.comp i = LinearMap.id) (r : ℕ) :
    FH[i,r] ≃ₗ[K] (⋀[K]^r (Module.Dual K T)) :=
  (expansionEquiv p h r).trans (exteriorEquiv p h r)

theorem functionEquiv_mk (h : p.comp i = LinearMap.id) (w : functionCycles i r)
    (hf : Cochain i r f) (he : delta f = 0) (hw : expand i r w.val = f) :
    functionEquiv p h r ((functionBoundaries i r).mkQ w) =
      exteriorEquiv p h r (cls hf he) := by
  subst f
  rw [cls_mk]
  rfl

end Masullo.ADII.Hab.TangentNerve
