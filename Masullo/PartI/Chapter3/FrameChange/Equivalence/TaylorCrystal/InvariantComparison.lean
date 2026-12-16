module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Effective

/-! Complete I.3.5.6.1. Effectiveness for the Taylor module and its canonical comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {X : PDChart R p} {Y : (framed F p).FullSubcategory} (u : X ⟶ Y.obj)

/-- Effectiveness includes the specific map induced by inclusion of invariants. -/
theorem invariant_effective (M : QObj F)
    (hr : letI := u.map.toAlgebra
          ∃ ρ : Y.obj.test.B →ₗ[X.test.B] X.test.B, ρ 1 = 1)
    (hs : ScalarDescent u) (hg : Generates u) :
    Module.Finite X.test.B (invariant M u) ∧ Module.Projective X.test.B (invariant M u) ∧
      IsIso (comparison M u) := by
  obtain ⟨hf, hp, hi⟩ := fixed_effective u (system p M) hr hs hg
  refine ⟨hf, hp, ?_⟩
  let N := (extendScalars Y.obj.lift).obj M.M
  let e := (extendRestrictScalarsAdj u.map).homEquiv (ModuleCat.of X.test.B (invariant M u)) N
  let j := ModuleCat.ofHom (X := ↥(invariant M u)) (Y := (restrictScalars u.map).obj N)
    (invariant M u).subtype
  have he : comparison M u = e.symm j := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => comparison_gen M u z)
  rw [he]
  exact hi

end Masullo.ADII.Scholze.TaylorCrystal
