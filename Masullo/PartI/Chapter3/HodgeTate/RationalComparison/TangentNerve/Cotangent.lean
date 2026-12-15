module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Translation
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3023–3038, 3056–3074).
Complete, Theorem I.3.1.3.1, pp. 77–78 (1:eq:tangent-quotient, lines 5719–5764).

For generators of the cotangent module the tangent map is evaluation.
A section of the linear presentation gives a retraction, and double duality
returns exterior forms on the given cotangent module.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M] {d r : ℕ}

/-- A tangent vector records its values on the specified differentials. -/
def tangent (K : Type*) [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]
    (v : Fin d → M) : Module.Dual K M →ₗ[K] (Fin d → K) :=
  LinearMap.pi (fun j => Module.Dual.eval K M (v j))

theorem tangent_apply (v : Fin d → M) (x : Module.Dual K M) (j : Fin d) :
    tangent K v x j = x (v j) := by rfl

variable [Module.Projective K M] {v : Fin d → M}

/-- The required splitting exists even when the generating family has relations. -/
theorem tangent_split (h : Submodule.span K (Set.range v) = ⊤) :
    ∃ p : (Fin d → K) →ₗ[K] Module.Dual K M, p.comp (tangent K v) = LinearMap.id := by
  let b := Pi.basisFun K (Fin d)
  let f := b.constr K v
  have hs : LinearMap.range f = ⊤ := by
    apply top_unique
    rw [← h]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => ⟨b j, b.constr_basis K v j⟩)
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hs
  refine ⟨g.dualMap.comp (b.constr K b.dualBasis), ?_⟩
  apply LinearMap.ext
  intro x
  have he : b.constr K b.dualBasis (tangent K v x) = f.dualMap x := by
    apply b.ext
    intro j
    have hex := b.sum_repr (tangent K v x)
    rw [← hex, map_sum, LinearMap.sum_apply]
    simp only [map_smul, Module.Basis.constr_basis, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.dualBasis_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    change b.repr (tangent K v x) j = x (b.constr K v (b j))
    rw [Module.Basis.constr_basis, show b.repr (tangent K v x) j = tangent K v x j from
      Pi.basisFun_repr _ _ _ _, tangent_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he, ← LinearMap.comp_apply,
    LinearMap.dualMap_comp_dualMap, hg, LinearMap.dualMap_id]

variable [Module.Finite K M]

private def forms (K : Type*) [CommRing K] (M : Type*) [AddCommGroup M] [Module K M]
    [Module.Projective K M] [Module.Finite K M] (r : ℕ) :
    (⋀[K]^r (Module.Dual K (Module.Dual K M))) ≃ₗ[K] (⋀[K]^r M) :=
  let e := Module.evalEquiv K M
  LinearEquiv.ofLinearMap (exteriorPower.map r e.symm.toLinearMap)
    (exteriorPower.map r e.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

variable [Algebra ℚ K]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The exterior power of
the cotangent module computes all normalized polynomial cohomology groups. -/
def formEquiv (h : Submodule.span K (Set.range v) = ⊤) (r : ℕ) :
    (functionCycles (tangent K v) r ⧸ functionBoundaries (tangent K v) r) ≃ₗ[K] (⋀[K]^r M) :=
  (functionEquiv (tangent_split h).choose (tangent_split h).choose_spec r).trans (forms K M r)

/-- The class of the actual coefficient times the coordinate product. -/
theorem formEquiv_symbol (h : Submodule.span K (Set.range v) = ⊤) (c : K) (j : Fin r → Fin d) :
    ∃ hc : symbol (tangent K v) c (fun a => LinearMap.proj (j a)) ∈ functionCycles (tangent K v) r,
      formEquiv h r ((functionBoundaries (tangent K v) r).mkQ ⟨_, hc⟩) =
        c • exteriorPower.ιMulti K r (v ∘ j) := by
  refine ⟨symbol_cycle _ (tangent_split h).choose_spec c _, ?_⟩
  rw [formEquiv, LinearEquiv.trans_apply, functionEquiv_symbol, map_smul]
  have he : (fun a => (LinearMap.proj (j a) : (Fin d → K) →ₗ[K] K).comp (tangent K v)) =
      (Module.evalEquiv K M) ∘ (v ∘ j) := by
    funext a
    exact LinearMap.ext fun x => tangent_apply v x (j a)
  rw [he]
  change _ • exteriorPower.map r (Module.evalEquiv K M).symm.toLinearMap _ = _
  rw [exteriorPower.map_apply_ιMulti]
  simp only [LinearEquiv.coe_toLinearMap, Function.comp_def, LinearEquiv.symm_apply_apply]

/-- Relation between an actual coordinate polynomial and its exterior form.
In particular this asserts that the polynomial is a normalized cycle. -/
@[expose] def Represents (h : Submodule.span K (Set.range v) = ⊤) (r : ℕ)
    (z : SymmetricAlgebra K (Module.Dual K
      ((Fin (r+1) → Fin d → K) ⧸ diagonal (tangent K v) r))) (w : ⋀[K]^r M) : Prop :=
  ∃ hz : z ∈ functionCycles (tangent K v) r,
    formEquiv h r ((functionBoundaries (tangent K v) r).mkQ ⟨z, hz⟩) = w

theorem represents_symbol (h : Submodule.span K (Set.range v) = ⊤) (c : K) (j : Fin r → Fin d) :
    Represents h r (symbol (tangent K v) c (fun a => LinearMap.proj (j a)))
      (c • exteriorPower.ιMulti K r (v ∘ j)) :=
  formEquiv_symbol h c j

end Masullo.ADII.Hab.TangentNerve
