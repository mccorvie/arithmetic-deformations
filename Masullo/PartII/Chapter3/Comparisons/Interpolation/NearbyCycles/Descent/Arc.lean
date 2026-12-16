module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.LocalProperties.Basic

/-! Complete II.3.8.4.1. Valuative covers for the punctured p-adic site. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u

/-- The arc cover condition at p, as in Bhatt–Mathew, The arc-topology,
Definition 6.14 with t = p. On the rank-one valuation rings in this
definition every nonzero nonunit is a pseudouniformizer. -/
@[expose] def IsArcAt (p : ℕ) {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
    (p : V) ≠ 0 → ¬ IsUnit (p : V) → ∀ φ : R →+* V,
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : Ring.KrullDimLE 1 W) (j : V →+* W) (ψ : S →+* W),
      Function.Injective j ∧ IsLocalHom j ∧ ψ.comp f = j.comp φ

namespace IsArcAt

variable {p : ℕ} {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T}

/-- The composite lift uses the extension supplied by the first cover
as a test ring for the second cover. -/
theorem comp (hf : IsArcAt p f) (hg : IsArcAt p g) : IsArcAt p (g.comp f) := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨W, _, _, _, _, j, a, hj, hjl, ha⟩ := hf V hn hu φ
  have hW : (p : W) ≠ 0 := by rw [← map_natCast j, ← map_zero j]; exact hj.ne hn
  have hU : ¬ IsUnit (p : W) := by
    rw [← map_natCast j]
    exact fun h => hu (isUnit_of_map_unit j _ h)
  obtain ⟨U, i, d, v, r, k, b, hk, hkl, hb⟩ := hg W hW hU a
  refine ⟨U, i, d, v, r, k.comp j, b, hk.comp hj, RingHom.isLocalHom_comp _ _, ?_⟩
  rw [← RingHom.comp_assoc, hb, RingHom.comp_assoc, ha, RingHom.comp_assoc]

/-- A refinement of the source cover is enough to test lifting. -/
theorem of_comp (h : IsArcAt p (g.comp f)) : IsArcAt p f := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨W, i, d, v, r, j, a, hj, hjl, ha⟩ := h V hn hu φ
  exact ⟨W, i, d, v, r, j, a.comp g, hj, hjl, by rw [RingHom.comp_assoc, ha]⟩

/-- An isomorphism supplies its own inverse lift. -/
theorem equiv (p : ℕ) (e : R ≃+* S) : IsArcAt p e.toRingHom := by
  intro V _ _ _ _ hn hu φ
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
    φ.comp e.symm.toRingHom, Function.injective_id, isLocalHom_id _, ?_⟩
  ext x
  exact congrArg φ (e.symm_apply_apply x)

/-- Isomorphism invariance in both variables. -/
theorem respectsIso (p : ℕ) : RingHom.RespectsIso (IsArcAt.{u} p) := by
  have hc : RingHom.StableUnderComposition (IsArcAt.{u} p) := by
    introv R hf hg
    exact comp hf hg
  exact hc.respectsIso (equiv p)

/-- The two maps into the extended valuation domain agree on R,
so induce a lift out of the tensor product. -/
theorem baseChange (p : ℕ) : RingHom.IsStableUnderBaseChange (IsArcAt.{u} p) := by
  refine RingHom.IsStableUnderBaseChange.mk (respectsIso p) ?_
  introv h
  intro V _ _ _ _ hn hu φ
  obtain ⟨W, i, d, v, r, j, a, hj, hjl, ha⟩ := h V hn hu (φ.comp (algebraMap R S))
  let : Algebra R W := ((j.comp φ).comp (algebraMap R S)).toAlgebra
  let left : S →ₐ[R] W := { j.comp φ with commutes' := fun _ => rfl }
  let right : T →ₐ[R] W := { a with commutes' := fun x => RingHom.congr_fun ha x }
  refine ⟨W, i, d, v, r, j, (Algebra.TensorProduct.productMap left right).toRingHom,
    hj, hjl, ?_⟩
  ext s
  simp [Algebra.TensorProduct.algebraMap_apply, left, right]

end IsArcAt
end Masullo.ADIV.Interpolation.NearbyCycles.Descent
