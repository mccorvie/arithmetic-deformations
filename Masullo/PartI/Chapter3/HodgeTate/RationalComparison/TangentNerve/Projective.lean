module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Frame
public import Mathlib.RingTheory.Finiteness.Projective

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3054–3060).
Complete, Theorems I.1.6.3.1, pp. 44–45 (1:thm:hab-independence, lines 3154–3176)
and I.3.1.3.1, pp. 77–78 (1:thm:hab-rat, lines 5744–5770).

Instead of gluing frames, split the finite projective tangent module off a
finite free one. Naturality for the two splitting maps exhibits the comparison
as a retract of the comparison in that frame.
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
local notation "Id[" M "]" => (LinearMap.id : (M) →ₗ[K] (M))

variable [Algebra ℚ K] {r : ℕ}

section

private theorem frame_bijective (K : Type*) [CommRing K] [Algebra ℚ K] (d r : ℕ) :
    Function.Bijective (edgeMap (LinearMap.id : (Fin d → K) →ₗ[K] (Fin d → K)) r) := by
  constructor
  · intro x y h
    apply (Vector.exteriorEquiv K d r).injective
    rw [← barEquiv_edgeMap, ← barEquiv_edgeMap, h]
  · intro y
    refine ⟨(Vector.exteriorEquiv K d r).symm (barEquiv K d r y), ?_⟩
    apply (barEquiv K d r).injective
    rw [barEquiv_edgeMap, LinearEquiv.apply_symm_apply]

private theorem full (u : T →ₗ[K] E) : Compatible LinearMap.id LinearMap.id u :=
  fun t => ⟨u t, rfl⟩

end

variable [Module.Finite K T] [Module.Projective K T]

variable (K T) in
/-- The polynomial cohomology of a finite projective additive group is the
exterior power of its dual, with comparison given by arbitrary ordered products. -/
theorem tangent_bijective (r : ℕ) : Function.Bijective (edgeMap Id[T] r) := by
  obtain ⟨d, u, v, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective K T
  have hfree := frame_bijective K d r
  constructor
  · intro x y he
    have hi : Function.Injective (exteriorPower.map r u.dualMap) :=
      exteriorPower.map_injective v.dualMap (by
        rw [LinearMap.dualMap_comp_dualMap, h, LinearMap.dualMap_id])
    apply hi
    apply hfree.1
    rw [← pullH_edgeMap (full u), ← pullH_edgeMap (full u), he]
  · intro y
    obtain ⟨x, hx⟩ := hfree.2 (pullH (full u) r y)
    refine ⟨exteriorPower.map r v.dualMap x, ?_⟩
    rw [← pullH_edgeMap (full v), hx, pullH_retract (full v) (full u) h]

variable (K T) in
/-- The comparison in the tangent group itself, with its product formula. -/
def tangentEquiv (r : ℕ) : (⋀[K]^r (Module.Dual K T)) ≃ₗ[K] H[Id[T],r] :=
  LinearEquiv.ofBijective (edgeMap Id[T] r) (tangent_bijective K T r)

theorem tangentEquiv_apply (x : ⋀[K]^r (Module.Dual K T)) :
    tangentEquiv K T r x = edgeMap Id[T] r x := by rfl

variable (p : E →ₗ[K] T)

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Restrict to the
stabilizer at zero and read the resulting class as a tangent exterior form. -/
def exteriorEquiv (h : p.comp i = LinearMap.id) (r : ℕ) :
    H[i,r] ≃ₗ[K] (⋀[K]^r (Module.Dual K T)) :=
  (restrictEquiv p h r).trans (tangentEquiv K T r).symm

theorem exteriorEquiv_spec (h : p.comp i = LinearMap.id) (x : H[i,r]) :
    edgeMap Id[T] r (exteriorEquiv p h r x) = pullH (tangentCompatible i) r x := by
  rw [← tangentEquiv_apply, exteriorEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, restrictEquiv_apply]

/-- In particular the resulting identification is independent of the retraction. -/
theorem exteriorEquiv_independent (h : p.comp i = LinearMap.id)
    (p' : E →ₗ[K] T) (h' : p'.comp i = LinearMap.id) (r : ℕ) :
    exteriorEquiv p h r = exteriorEquiv p' h' r := by
  apply LinearEquiv.ext
  intro x
  apply (tangent_bijective K T r).1
  rw [exteriorEquiv_spec, exteriorEquiv_spec]

theorem exteriorEquiv_edgeMap (h : p.comp i = LinearMap.id) (x : ⋀[K]^r (Module.Dual K E)) :
    exteriorEquiv p h r (edgeMap i r x) = exteriorPower.map r i.dualMap x := by
  apply (tangent_bijective K T r).1
  rw [exteriorEquiv_spec, pullH_edgeMap]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The class of a product
of successive differences restricts to the wedge of the tangent linear forms. -/
theorem exteriorEquiv_edges (h : p.comp i = LinearMap.id) (v : Fin r → Module.Dual K E) :
    exteriorEquiv p h r (cls (edges_cochain i v) (edges_closed v)) =
      exteriorPower.ιMulti K r (fun a => (v a).comp i) := by
  rw [← edgeMap_ι, exteriorEquiv_edgeMap, exteriorPower.map_apply_ιMulti]
  rfl

/-- The inverse is represented by first projecting the increments to the tangent
group and then applying the linear forms in order. -/
theorem exteriorEquiv_symm_ι (h : p.comp i = LinearMap.id) (v : Fin r → Module.Dual K T) :
    (exteriorEquiv p h r).symm (exteriorPower.ιMulti K r v) =
      cls (edges_cochain i (fun a => (v a).comp p)) (edges_closed _) := by
  apply (exteriorEquiv p h r).injective
  rw [LinearEquiv.apply_symm_apply, exteriorEquiv_edges]
  simp only [LinearMap.comp_assoc, h, LinearMap.comp_id]

section Naturality

variable {S D : Type*} [AddCommGroup S] [Module K S] [AddCommGroup D] [Module K D]
variable {j : S →ₗ[K] D} {u : E →ₗ[K] D}
variable [Module.Finite K S] [Module.Projective K S]

/-- Substitution on the ambient coordinates acts by the dual of the map on
tangent vectors. The two chosen projections need not intertwine. -/
theorem exteriorEquiv_natural (h : p.comp i = LinearMap.id)
    (q : D →ₗ[K] S) (hq : q.comp j = LinearMap.id) (v : T →ₗ[K] S)
    (hu : u.comp i = j.comp v) (x : H[j,r]) :
    exteriorEquiv p h r
      (pullH (i := i) (j := j) (u := u) (fun t => ⟨v t, LinearMap.congr_fun hu t⟩) r x) =
      exteriorPower.map r v.dualMap (exteriorEquiv q hq r x) := by
  apply (tangent_bijective K T r).1
  rw [exteriorEquiv_spec, ← pullH_edgeMap (full v), exteriorEquiv_spec]
  obtain ⟨F, hf, he, rfl⟩ := cls_surj x
  erw [pullH_cls, pullH_cls, pullH_cls, pullH_cls, cls_eq]
  have eq : pull i (pull u F) = pull v (pull j F) := by
    have ef : (u ∘ i) = (j ∘ v) := funext fun t => LinearMap.congr_fun hu t
    funext b xs
    simp only [pull, List.map_map, ef, show u (i b) = j (v b) from congrFun ef b]
  rw [eq, sub_self]
  exact boundary_zero

end Naturality

end Masullo.ADII.Hab.TangentNerve
