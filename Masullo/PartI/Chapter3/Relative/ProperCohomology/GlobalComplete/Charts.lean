module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.MV
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartTests
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartInjective
import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestComparison
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. Comparison of relative chart
sections with sections of the chosen small étale injective resolution.
The absolute smoothness of the scheme is used only to access the affine
hypercover tests of §7.3. The algebra structure on every chart is over R. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Descent EtaleNerve
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "upN" => ComplexShape.up ℕ

section Adjunction

private theorem iso_of_universal {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) {P : C} {M : D}
    (u : P ⟶ G.obj M) (hu : ∀ N, Function.Bijective (fun f : M ⟶ N => u ≫ G.map f)) :
    IsIso ((a.homEquiv P M).symm u) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  have h := (a.homEquiv P N).symm.bijective.comp (hu N)
  simpa only [Function.comp_def, a.homEquiv_naturality_right_symm] using h

private theorem compare_basis {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] [G.Full] [G.Faithful]
    (a : F ⊣ G) (e : D ≌ E) [e.functor.Additive] [e.inverse.Additive]
    {P : CochainComplex C ℕ} {M I : CochainComplex E ℕ}
    (u : P ⟶ (G.mapHomologicalComplex upN).obj ((e.inverse.mapHomologicalComplex upN).obj M))
    (hu : ∀ N, Function.Bijective (fun f : M ⟶ N =>
      u ≫ (G.mapHomologicalComplex upN).map ((e.inverse.mapHomologicalComplex upN).map f)))
    (j : M ⟶ I) (hj : QuasiIso j) :
    ∃ f : P ⟶ (G.mapHomologicalComplex upN).obj ((e.inverse.mapHomologicalComplex upN).obj I),
      QuasiIso ((F.mapHomologicalComplex upN).map f) := by
  let b := a.mapHomologicalComplexAdjunction upN
  let c := e.toAdjunction.mapHomologicalComplexAdjunction upN
  let v := ((b.comp c).homEquiv P M).symm u
  have : IsIso v := iso_of_universal (b.comp c) u hu
  have hv : QuasiIso (v ≫ j) := (quasiIso_iff_comp_left v j).mpr hj
  let w := c.homEquiv _ _ (v ≫ j)
  have hw : QuasiIso w := by
    dsimp only [w]
    rw [c.homEquiv_unit, quasiIso_iff_comp_left]
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _ e.inverse
  refine ⟨b.homEquiv _ _ w, ?_⟩
  rw [← (b.homEquiv _ _).symm_apply_apply w, b.homEquiv_counit, quasiIso_iff_comp_right] at hw
  exact hw

private theorem additive_equiv {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (e : C ≌ D) : e.functor.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.functor
  exact Functor.additive_of_preservesBinaryBiproducts _

end Adjunction

variable {R B : Type} [CommRing R] [CommRing B] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)

local notation "ModB" => (ModuleCat B : Type 1)
local notation "Qn" => ComplexShape.embeddingUpNat.extendFunctor ModB ⋙ DerivedCategory.Q
local notation "I₀" => Exists.choose (exists_relResolution f G)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Assume the defining equation for
`relEtaleComplex` from §9.3. A comparison on the affine étale basis with the
chosen resolution is then a quasi-isomorphism after sheafification. -/
theorem exists_relChartComparison
    (hK : relEtaleComplex f G = (exists_relEtaleComplex f G).choose) :
    ∃ u : relChartComplex f G ⟶ ((relRestrictCharts X B).mapHomologicalComplex upN).obj I₀,
      QuasiIso (((presheafToSheaf (Scheme.AffineEtale.topology X) ModB).mapHomologicalComplex
        upN).map u) := by
  have hk := (exists_relEtaleComplex f G).choose_spec
  rw [← hK] at hk
  obtain ⟨u, hu⟩ := hk
  obtain ⟨j, hj, _⟩ := (exists_relResolution f G).choose_spec
  let e := Scheme.AffineEtale.sheafEquiv X ModB
  have : e.functor.Additive := additive_equiv e
  have : e.inverse.Additive := additive_equiv e.symm
  exact compare_basis (sheafificationAdjunction (Scheme.AffineEtale.topology X) ModB)
    e u hu j hj

/-- Paper: Complete Theorem I.3.5.5.1, p. 107, invoking Theorem 7.3.1. Descent on affine
étale hypercovers makes the comparison with the resolution an objectwise
quasi-isomorphism, before passing to derived global sections. -/
theorem relChartComparison_quasiIso (hX : smoothSchemes X)
    (hK : relEtaleComplex f G = (exists_relEtaleComplex f G).choose)
    (hd : ∀ (U : X.AffineEtale) (V : AffineHypercover (Scheme.Spec.obj U.left)),
      (chartTest (Y := ⟨X, hX⟩) U V).Satisfies (relChartComplex f G)) :
    ∃ u : relChartComplex f G ⟶ ((relRestrictCharts X B).mapHomologicalComplex upN).obj I₀,
      QuasiIso u := by
  obtain ⟨u, hu⟩ := exists_relChartComparison f G hK
  obtain ⟨_, _, hi⟩ := (exists_relResolution f G).choose_spec
  refine ⟨u, quasiIso_of_common_tests (Scheme.AffineEtale.topology X) u hu ?_⟩
  intro U S hS
  obtain ⟨V, hv⟩ := exists_chartTest_refines (Y := ⟨X, hX⟩) U S hS
  exact ⟨_, hv, hd U V, chartTest_satisfies_injective (Y := ⟨X, hX⟩) U V I₀ hi⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Each affine open is represented by the
spectrum of its coordinate ring in the same small étale site. -/
theorem complete_relResolution_of_chartIso [QuasiCompact f] [IsSeparated f] (J : Ideal B)
    (hc : ∀ E, IsDerivedComplete J ((Qn).obj (G.obj E)))
    (ha : ∀ U : X.AffineEtale, IsOpenImmersion U.hom →
      Nonempty ((Qn).obj (G.obj ((relChartRings f).obj (op U))) ≅
        sectionsAt I₀ ((Scheme.AffineEtale.Spec X).obj U))) :
    IsDerivedComplete J (sectionsAt I₀ (MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance)) := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from f]
    infer_instance
  obtain ⟨_, _, hi⟩ := (exists_relResolution f G).choose_spec
  apply complete_sections_of_affine J I₀ hi
  intro U hU
  have : IsAffine U.toScheme := hU
  let e := U.toScheme.isoSpec.symm
  let A := Scheme.AffineEtale.mk (e.hom ≫ U.ι)
  obtain ⟨i⟩ := ha A (inferInstanceAs (IsOpenImmersion (e.hom ≫ U.ι)))
  let j : (Scheme.AffineEtale.Spec X).obj A ≅ (opensToEtale X).obj U :=
    MorphismProperty.Over.isoMk e rfl
  exact complete_sections_iso J I₀ j (DerivedCompleteRecurrence.isDerivedComplete_of_iso i (hc _))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Completeness of the chosen
resolution evaluated at the terminal étale object follows from affine
completeness and the affine hypercover tests. -/
theorem complete_relResolution_of_tests [QuasiCompact f] [IsSeparated f] (J : Ideal B)
    (hX : smoothSchemes X)
    (hK : relEtaleComplex f G = (exists_relEtaleComplex f G).choose)
    (hc : ∀ E, IsDerivedComplete J ((Qn).obj (G.obj E)))
    (hd : ∀ (U : X.AffineEtale) (V : AffineHypercover (Scheme.Spec.obj U.left)),
      (chartTest (Y := ⟨X, hX⟩) U V).Satisfies (relChartComplex f G)) :
    IsDerivedComplete J (sectionsAt I₀ (MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance)) := by
  obtain ⟨u, hu⟩ := relChartComparison_quasiIso f G hX hK hd
  apply complete_relResolution_of_chartIso f G J hc
  intro U _
  let a := ((evaluation _ ModB).obj (op U)).mapHomologicalComplex upN
  have h : QuasiIso (a.map u) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ ((evaluation _ ModB).obj (op U))
  have : IsIso ((Qn).map (a.map u)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr h)
  let e := asIso ((Qn).map (a.map u))
  exact ⟨e⟩

end Masullo.ADII.Scholze.Projectivity
