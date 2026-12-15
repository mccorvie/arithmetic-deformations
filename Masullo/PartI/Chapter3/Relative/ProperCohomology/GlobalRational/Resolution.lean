module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Etale
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Integral comparison of a presheaf on
affine étale charts with a complex of injective étale sheaves. Complete,
Theorem I.3.5.5.1, p. 107 (affine étale hyperdescent). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat

variable {X : Scheme.{0}} {B R : Type} [CommRing B] [CommRing R]

section Evaluate

variable (J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ)

/-- Evaluation of an integral resolution at the identity étale chart,
extended by zero to negative degrees. -/
@[expose] def atIdentity : DerivedCategory (ModuleCat.{0} B) :=
  let i := op (Scheme.Etale.mk (𝟙 X))
  let Γ := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙ (evaluation _ _).obj i
  Q.obj (((Γ.mapHomologicalComplex upN).obj J).extend extN)

/-- Evaluating over the top open gives the same derived object as evaluating
at the identity. This comparison includes the change of complex shape. -/
def identityIso :
    Q.obj (((openEtale X).op ⋙ sections (J.extend extN)).obj (op ⊤)) ≅ atIdentity J :=
  Q.mapIso ((sections (J.extend extN)).mapIso (topOpenIso X).symm.op ≪≫
    (mapHomologicalComplexExtendIso (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙
      (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 X)))) J extN).symm)

private def evaluationIso :
    sections (J.extend extN) ≅
      (((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B)).mapHomologicalComplex upN).obj J).asFunctor ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} B) :=
  NatIso.ofComponents (fun i => (mapHomologicalComplexExtendIso
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙ (evaluation _ _).obj i) J extN).symm)
    (fun g => mapHomologicalComplexExtendIso_inv_naturality_functor _ J
      (Functor.whiskerLeft (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B)) ((evaluation _ _).map g)) extN)

end Evaluate

section Charts

variable (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ)

/-- The affine descent input: a quasi-isomorphism of presheaf complexes
on affine étale charts, before any rational base change. -/
@[expose] def AffineComparison : Prop :=
  ∃ u : relChartComplex f G ⟶ ((relRestrictCharts X B).mapHomologicalComplex upN).obj J,
    QuasiIso u

private theorem quasi_comp {K L M N : CochainComplex (ModuleCat.{0} B) ℤ}
    {a : K ⟶ L} (ha : QuasiIso a) (e : L ≅ M) (d : M ≅ N) :
    QuasiIso (a ≫ e.hom ≫ d.hom) := by infer_instance

/-- Pass from the affine étale comparison to the diagram of all affine
opens, keeping its naturality for restrictions. -/
theorem compare_affineOpens (h : AffineComparison f G J) :
    ∃ u : (affineCharts X).op ⋙ relChartRings f ⋙ G ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} B) ⟶
      affineInclusion X ⋙ (openEtale X).op ⋙ sections (J.extend extN),
      ∀ i, QuasiIso (u.app i) := by
  obtain ⟨u, hu⟩ := h
  let e := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} B)
  let a := Functor.whiskerRight (complexOfFunctorsToFunctorToComplex.map u) e
  let b := Functor.isoWhiskerLeft (Scheme.AffineEtale.Spec X).op (evaluationIso J).symm
  let c := Functor.isoWhiskerRight (affineOpenIso X) (sections (J.extend extN))
  have ha (i : X.AffineEtaleᵒᵖ) : QuasiIso (a.app i) :=
    (quasiIso_extendMap_iff _ extN).mpr ((quasiIso_iff_evaluation u).mp hu i)
  let d := Functor.whiskerLeft (affineCharts X).op a
  let k := Functor.isoWhiskerLeft (affineCharts X).op b
  refine ⟨d ≫ k.hom ≫ c.hom, fun i => ?_⟩
  have : QuasiIso (d.app i) := ha _
  exact quasi_comp this (k.app i) (c.app i)

/-- The precise resolution and operation used in the definition of
`relEtaleSections` in `Sec9e2`. -/
@[expose] def resolutionSections : DerivedCategory (ModuleCat.{0} B) :=
  atIdentity (exists_relResolution f G).choose

end Charts
end Masullo.ADII.Scholze.Projectivity.GlobalRational
