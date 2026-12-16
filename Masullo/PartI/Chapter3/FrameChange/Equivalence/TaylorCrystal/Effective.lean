module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Stable
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DualFrame

/-! Complete I.3.5.6.1. Descent for any cartesian system on framed tests. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest

/-- Categorical form of descent for submodules with dual generators. -/
theorem restrict_descent {A B : Type} [CommRing A] [CommRing B] (r : A →+* B)
    (N : ModuleCat.{0} B) [Module.Finite B N] [Module.Projective B N]
    (X : Submodule A ((restrictScalars r).obj N))
    (Y : Submodule A ((restrictScalars r).obj (ModuleCat.of B (Module.Dual B N))))
    (hr : letI := r.toAlgebra
          ∃ ρ : B →ₗ[A] A, ρ 1 = 1)
    (hx : Submodule.span B (show Set N from X.carrier) = ⊤)
    (hy : Submodule.span B (show Set (Module.Dual B N) from Y.carrier) = ⊤)
    (h : ∀ x ∈ X, ∀ y ∈ Y, (show Module.Dual B N from y) x ∈ Set.range r) :
    Module.Finite A X ∧ Module.Projective A X ∧
      IsIso (((extendRestrictScalarsAdj r).homEquiv (ModuleCat.of A X) N).symm
        (ModuleCat.ofHom (X := ↥X) (Y := (restrictScalars r).obj N) X.subtype)) := by
  let := r.toAlgebra
  let : Module A N := Module.compHom N r
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨ρ,hρ⟩ := hr
  have ht := dual_frame_descent (N := N) (A := A) (B := B) ρ hρ
  obtain ⟨hf,hp,hbc⟩ := ht X Y hx hy h
  exact ⟨hf,hp,(baseChange_iff r (M := ModuleCat.of A X) (N := N)
    (ModuleCat.ofHom (X := ↥X) (Y := (restrictScalars r).obj N) X.subtype)).mp hbc⟩

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {X : PDChart R p} {Y : (framed F p).FullSubcategory} (u : X ⟶ Y.obj)

/-- Invariant vectors generate over the cover for all cartesian systems. -/
@[expose] def Generates : Prop :=
  ∀ S : System F p, Submodule.span Y.obj.test.B (S.stable u) = ⊤

/-- Equalizers for scalars on the same class of tests used for modules. -/
@[expose] def ScalarDescent : Prop :=
  ∀ b : Y.obj.test.B, (∀ ⦃T : (framed F p).FullSubcategory⦄ (f g : Y ⟶ T),
    u ≫ f.hom = u ≫ g.hom → f.hom.map b = g.hom.map b) → ∃! a, u.map a = b

theorem fixed_effective (S : System F p)
    (hr : letI := u.map.toAlgebra
          ∃ ρ : Y.obj.test.B →ₗ[X.test.B] X.test.B, ρ 1 = 1)
    (hs : ScalarDescent u) (hg : Generates u) :
    Module.Finite X.test.B (S.fixed u) ∧ Module.Projective X.test.B (S.fixed u) ∧
      IsIso (((extendRestrictScalarsAdj u.map).homEquiv (ModuleCat.of X.test.B (S.fixed u))
        (S.obj Y)).symm (ModuleCat.ofHom (X := ↥(S.fixed u)) (Y := (restrictScalars u.map).obj (S.obj Y)) (S.fixed u).subtype)) := by
  have := S.finite Y
  have := S.projective Y
  apply restrict_descent u.map (S.obj Y) (S.fixed u) (S.dual.fixed u) hr (hg S) (hg S.dual)
  intro x hx y hy
  exact (hs _ (fun _ f g h => S.invariant_pairing u hx hy f g h)).exists

end Masullo.ADII.Scholze.TaylorCrystal
