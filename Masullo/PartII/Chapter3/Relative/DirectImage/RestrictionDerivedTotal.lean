module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedWhole
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedCoefficients
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFubini
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. The restriction of the diagram of chart totals. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u


attribute [local instance] HasDerivedCategory.standard
namespace ChartDiagram
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}


local notation "Orders" => SimplexCategory × (ℕ+ × ℕ+)ᵒᵈ

/-- The index category without the simplex and precisions is essentially small. -/
public theorem small_charts (T : SmoothSite g N) :
    letI := charts g
    EssentiallySmall.{u} (SmoothChart g) := by
  let := charts g
  have := small_indices T
  let F := CategoryTheory.Prod.fst (SmoothChart g) Orders
  have : F.EssSurj := ⟨fun x => ⟨(x, SimplexCategory.mk 0, 1, 1), ⟨Iso.refl _⟩⟩⟩
  exact (essentiallySmall_iff _).mpr ⟨small_of_surjective F.mapSkeleton_surjective, inferInstance⟩

/-- Charts with open-immersion structure map, before introducing the simplex. -/
@[expose] public def openCharts (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    letI := charts g
    ObjectProperty (SmoothChart g) := by
  let := charts g
  exact fun s => IsOpenImmersion s.point

private theorem small_open_product (T : SmoothSite g N) :
    letI := charts g
    EssentiallySmall.{u} ((openCharts g).FullSubcategory × Orders) := by
  let := charts g
  have := small_indices T
  let F := (openCharts g).ι.prod (𝟭 Orders)
  have : F.Full := by
    constructor
    intro X Y f
    exact ⟨(⟨f.1⟩, f.2), rfl⟩
  have : F.Faithful := by
    constructor
    intro X Y f h he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext (ObjectProperty.hom_ext _ h₁) h₂
  exact essentiallySmall_of_fully_faithful F

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Compute the simplex and precision limits
on each smooth affine test first. Restriction on the original product
diagram becomes restriction of the resulting diagram of totals. -/
public theorem totals_iff (T : SmoothSite g N) :
    letI := charts g
    letI := small_indices T
    letI := small_charts T
    letI : EssentiallySmall.{u} (immersions g).FullSubcategory :=
      essentiallySmall_of_fully_faithful (immersions g).ι
    letI : EssentiallySmall.{u} (openCharts g).FullSubcategory :=
      essentiallySmall_of_fully_faithful (openCharts g).ι
    letI : HasLimitsOfShape (SmoothChart g × Orders) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    letI : HasLimitsOfShape (immersions g).FullSubcategory (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    letI : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    letI : HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    letI := fibreLimit_zero (C := SmoothChart g) (D := Orders) (A := A)
    ∀ (I : CochainComplex (SmoothChart g × Orders ⥤ ModuleCat.{u} A) ℕ),
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    let U := fibreLimit (SmoothChart g) Orders A
    IsIso (F.map (pre (immersions g).ι I)) ↔
      IsIso (F.map (pre (openCharts g).ι ((U.mapHomologicalComplex _).obj I))) := by
  let := charts g
  let := small_indices T
  let := small_charts T
  let : EssentiallySmall.{u} (immersions g).FullSubcategory :=
    essentiallySmall_of_fully_faithful (immersions g).ι
  let : EssentiallySmall.{u} (openCharts g).FullSubcategory :=
    essentiallySmall_of_fully_faithful (openCharts g).ι
  let : HasLimitsOfShape (SmoothChart g × Orders) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let : HasLimitsOfShape (immersions g).FullSubcategory (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let : HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have := small_open_product T
  have : HasLimitsOfShape ((openCharts g).FullSubcategory × Orders) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  intro I F U
  have : HasLimitsOfShape (ObjectProperty.FullSubcategory
      (fun x : SmoothChart g × Orders => openCharts g x.1)) (ModuleCat.{u} A) :=
    inferInstanceAs (HasLimitsOfShape (immersions g).FullSubcategory (ModuleCat.{u} A))
  exact fibreLimit_iff (openCharts g) I F

end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
