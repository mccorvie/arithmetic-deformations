module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.EtaleForms
import Mathlib.Algebra.Category.Grp.Basic

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Étale base change for the terms
of the relative de Rham diagram. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory AlgebraicGeometry Masullo.ADII.Descent KaehlerDifferential
open scoped TensorProduct

variable {R : Type} [CommRing R] {A B : (smoothAlgebras R).FullSubcategory}
    (g : A ⟶ B) (n : ℕ)
local notation "Forms" E:arg q:arg => (⋀[E]^(q) (Ω[E⁄R]))

/-- The pullback in the relative de Rham diagram, with the underlying
exterior powers explicit so that both scalar actions are available. -/
@[expose] def relativePullback : Forms A.obj n →ₗ[R] Forms B.obj n :=
  ((relDeRhamMap g).f n).hom

private theorem pullback_eq
    (hg : relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) :
    letI : Algebra A.obj B.obj := g.hom.hom.toRingHom.toAlgebra
    letI : IsScalarTower R A.obj B.obj :=
      IsScalarTower.of_algebraMap_eq (fun r => (g.hom.hom.commutes r).symm)
    relativePullback g n = (mapExteriorPower R A.obj B.obj n).restrictScalars R := by
  let : Algebra A.obj B.obj := g.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R A.obj B.obj :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.hom.hom.commutes r).symm)
  rw [relativePullback, hg]
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := R)
    (D R A.obj) (span_range_derivation R A.obj) n) ?_
  rintro _ ⟨b, rfl⟩
  refine ((exists_relDeRhamMap g).exists.choose_spec n (b 0) (fun i => b i.succ)).trans ?_
  change _ = mapExteriorPower R A.obj B.obj n
    (b 0 • exteriorPower.ιMulti A.obj n (fun i => D R A.obj (b i.succ)))
  rw [map_smul, mapExteriorPower_ιMulti, ← IsScalarTower.algebraMap_smul B.obj (b 0)]
  simp only [map_D]
  rfl

/-- Relative pullback is semilinear over the map of chart rings. -/
theorem relativePullback_smul
    (hg : relDeRhamMap g = (exists_relDeRhamMap g).exists.choose)
    (a : A.obj) (ω : Forms A.obj n) :
    relativePullback g n (a • ω) = g.hom.hom a • relativePullback g n ω := by
  let : Algebra A.obj B.obj := g.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R A.obj B.obj :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.hom.hom.commutes r).symm)
  rw [pullback_eq g n hg, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    map_smul, ← IsScalarTower.algebraMap_smul B.obj a]
  rfl

private theorem forms_baseChange (he : g.hom.hom.toRingHom.Etale) :
    letI : Algebra A.obj B.obj := g.hom.hom.toRingHom.toAlgebra
    letI : IsScalarTower R A.obj B.obj :=
      IsScalarTower.of_algebraMap_eq (fun r => (g.hom.hom.commutes r).symm)
    IsBaseChange B.obj (mapExteriorPower R A.obj B.obj n) := by
  let : Algebra A.obj B.obj := g.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R A.obj B.obj :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.hom.hom.commutes r).symm)
  have := he.toAlgebra
  exact DeRhamBaseChange.isBaseChange_exteriorPower (isBaseChange_of_formallyEtale R A.obj B.obj)
    _ (mapExteriorPower_ιMulti R A.obj B.obj n)

/-- The relative forms on an étale algebra are obtained by tensoring
the forms on the source. This identifies the pullback in `relDeRham`. -/
theorem relativeForms_iso (he : g.hom.hom.toRingHom.Etale)
    (hg : relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) :
    letI : Algebra A.obj B.obj := g.hom.hom.toRingHom.toAlgebra
    ∃ e : AddCommGrpCat.of (B.obj ⊗[A.obj] Forms A.obj n) ≅ AddCommGrpCat.of (Forms B.obj n),
      ∀ (b : B.obj) (ω : Forms A.obj n),
        e.hom (b ⊗ₜ[A.obj] ω) = b • relativePullback g n ω := by
  let : Algebra A.obj B.obj := g.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R A.obj B.obj :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.hom.hom.commutes r).symm)
  have h := forms_baseChange g n he
  let e : AddCommGrpCat.of (B.obj ⊗[A.obj] Forms A.obj n) ≅ AddCommGrpCat.of (Forms B.obj n) :=
    AddEquiv.toAddCommGrpIso h.equiv.toAddEquiv
  refine ⟨e, fun b ω => ?_⟩
  change h.equiv (b ⊗ₜ[A.obj] ω) = _
  refine (h.equiv_tmul b ω).trans ?_
  exact congrArg (b • ·) (LinearMap.congr_fun (pullback_eq g n hg) ω).symm

end Masullo.ADII.Scholze.Projectivity
