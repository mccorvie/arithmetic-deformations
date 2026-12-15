module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedGenerators
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedEvaluation
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. The chart totals and the affine descent step. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u


attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
namespace ChartDiagram
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}


local notation "Orders" => SimplexCategory × (ℕ+ × ℕ+)ᵒᵈ

/-- Total over the simplex and both precision indices, as a complex
of diagrams on the category of smooth tests with generators. -/
@[expose] public def totals (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (_I : InjectiveResolution O), CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ := by
  let := T.category
  let := charts g
  intro z O I
  let U := sheafToPresheaf T.topology (ModuleCat.{u} A) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (whole T)
  let := fibreLimit_zero (C := SmoothChart g) (D := Orders) (A := A)
  exact ((fibreLimit (SmoothChart g) Orders A).mapHomologicalComplex _).obj
    ((U.mapHomologicalComplex _).obj I.cocomplex)

/-- For the given resolution these totals are termwise injective. -/
public theorem totals_terms (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) (n : ℕ), Injective ((totals T I).X n) := by
  let := T.category
  let := charts g
  intro z O I n
  obtain ⟨J, hJ⟩ := whole_resolution T I
  have h := totals_injective J n
  rw [hJ] at h
  exact h

/-- The value at each chart computes the derived limit of the finite
coefficients there, using an injective resolution on the order category. -/
public theorem totals_value (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) (x : SmoothChart g),
    let U := sheafToPresheaf T.topology (ModuleCat.{u} A) ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (whole T)
    ∃ J : InjectiveResolution ((Functor.curry.obj (U.obj O)).obj x),
      (totals T I).asFunctor.obj x = (lim.mapHomologicalComplex _).obj J.cocomplex := by
  let := T.category
  let := charts g
  intro z O I x U
  obtain ⟨J, hJ⟩ := whole_resolution T I
  obtain ⟨K, h⟩ := totals_at_chart J x
  rw [hJ] at h
  exact ⟨K, h⟩

/-- Derived completeness on each chart separately. -/
public theorem totals_complete (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) (x : SmoothChart g),
    IsDerivedComplete G.I (DerivedCategory.Q.obj
      (((totals T I).asFunctor.obj x).extend ComplexShape.embeddingUpNat)) := by
  let := T.category
  let := charts g
  intro z O I x
  exact smooth_subdiagram_complete T I (CategoryTheory.Prod.sectR x Orders ⋙ whole T)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Over an affine base, it suffices to check
generator invariance on the individual reduced chart totals. -/
public theorem affine_reduced [Smooth g] [IsAffine Y] (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    letI := small_charts T
    letI : EssentiallySmall.{u} (openCharts g).FullSubcategory :=
      essentiallySmall_of_fully_faithful (openCharts g).ι
    letI : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    letI : HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    (∀ {X Y : SmoothChart g} (a : X ⟶ Y), IsIso (SmoothChart.Arrow.map a) →
      IsIso (F.map ((totals T I).asFunctor.map a))) →
    QuasiIso (pre (openCharts g).ι (totals T I)) := by
  let := T.category
  let := charts g
  intro z O I
  let := small_charts T
  let : EssentiallySmall.{u} (openCharts g).FullSubcategory :=
    essentiallySmall_of_fully_faithful (openCharts g).ι
  let : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let : HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  intro F h
  have : Smooth (𝟙 Y ≫ g) := by rw [Category.id_comp]; infer_instance
  obtain ⟨C, hC⟩ := diagonalChart_exists (f := 𝟙 Y ≫ g) N ⊤ (isAffineOpen_top Y)
  let P : SmoothChart g := ⟨Y, 𝟙 Y, inferInstance, C, hC⟩
  have : IsIso P.point := inferInstanceAs (IsIso (𝟙 Y))
  apply affine_restriction P _ (totals_terms T I)
  intro X Y a ha
  exact quasiIso_of_reduction N _ (totals_complete T I X) (totals_complete T I Y) (h a ha)

end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
