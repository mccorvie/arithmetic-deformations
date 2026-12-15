module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedAffine
import Masullo.PartII.Chapter3.Relative.DirectImage.Small
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. Comparison for the original cones and maps. -/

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

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For the given limiting cones, invertibility
after reduction is equivalent to that of restriction on the diagram of
chart totals. For an affine base it follows from generator invariance
on the individual reduced totals. -/
public theorem restriction_on_totals [Smooth g] (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful]
      [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O)
      (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
      (_hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
      (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom),
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
    letI := small_charts T
    letI : EssentiallySmall.{u} (openCharts g).FullSubcategory :=
      essentiallySmall_of_fully_faithful (openCharts g).ι
    letI : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    letI : HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    let S := IsIso (F.map (restrictionLimit H I K η hd))
    (S ↔ IsIso (F.map (pre (openCharts g).ι (totals T I)))) ∧
    (IsAffine Y →
      (∀ {X Y : SmoothChart g} (a : X ⟶ Y), IsIso (SmoothChart.Arrow.map a) →
        IsIso (F.map ((totals T I).asFunctor.map a))) → S) := by
  let := T.category
  let := charts g
  intro H hf hi z O I K η hη hd him
  let := small_charts T
  let : EssentiallySmall.{u} (openCharts g).FullSubcategory :=
    essentiallySmall_of_fully_faithful (openCharts g).ι
  let : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let : HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  intro F S
  let U := sheafToPresheaf T.topology (ModuleCat.{u} A) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (whole T)
  have hwhole := whole_iff T H I K η hη hd him
  have htot := totals_iff T ((U.mapHomologicalComplex _).obj I.cocomplex)
  have he : S ↔ IsIso (F.map (pre (openCharts g).ι (totals T I))) :=
    hwhole.trans htot
  refine ⟨he, ?_⟩
  · intro hY h
    apply he.mpr
    let a := pre (openCharts g).ι (totals T I)
    have : QuasiIso a := affine_reduced T I h
    have : QuasiIso (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff a ComplexShape.embeddingUpNat).mpr inferInstance
    exact (derivedReduction G).map_isIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat))

end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
