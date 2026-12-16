module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ProjectionLimit
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartSimplex
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartReplacement
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! The simplex computation of chart sections is natural on resolutions over one base. -/
public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard openLimits
universe u
variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]

local notation "p₁" => CategoryTheory.Prod.fst C SimplexCategory
local notation "N" => ComplexShape.up ℕ
local notation "Z" => ComplexShape.up ℤ
local notation "π" => Functor.ran p₁ (H := ModuleCat R)
local notation "A" => Functor.mapHomologicalComplex π N
local notation "E₀" => ComplexShape.embeddingUpNat
local notation "limC" => Functor.mapHomologicalComplex lim Z
variable {D E : C × SimplexCategory ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (K : InjectiveResolution E)
local notation:max "L" I:arg => largeDiagram (Functor.obj A (InjectiveResolution.cocomplex I))

theorem projectionUnit_isIso : IsIso (chartUnit (L J)) := by
  let H := ModuleCat.uliftFunctor.{u+1,u} R
  let V := (Functor.whiskeringRight C _ _).obj H
  have : V.PreservesInjectiveObjects := CoefficientReduction.whisker_injectives H
  let P := (p₁).ran (H := ModuleCat.{u} R)
  have : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((p₁).ranAdjunction (ModuleCat.{u} R))
  apply chartUnit_isIso
  intro n
  have : Injective (P.obj (J.cochainComplex.X n)) := P.injective_obj _
  have hi : Injective ((((A).obj J.cocomplex).extend E₀).X n) := Injective.of_iso
    ((HomologicalComplex.eval _ _ n).mapIso
      (mapHomologicalComplexExtendIso P J.cocomplex E₀).symm) this
  exact V.injective_obj ((((A).obj J.cocomplex).extend E₀).X n)

/-- Product sections equal sections of the derived projection, with the
universe enlargement on the source side of the comparison. -/
@[expose] def projectionIso :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.obj
        (Q.obj ((limC).obj J.cochainComplex)) ≅ chartLimit (L J) :=
  (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso (projectionLimit J.cocomplex) ≪≫
    @asIso _ _ _ _ (chartUnit (L J)) (projectionUnit_isIso J)

/-- The derived projection comparison intertwines any resolution maps. -/
theorem projectionIso_natural {f : D ⟶ E} (x : InjectiveResolution.Hom J K f) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map
        (Q.map ((limC).map x.hom')) ≫ (projectionIso K).hom =
      (projectionIso J).hom ≫ chartLimitMap (largeMap ((A).map x.hom)) := by
  let H := ModuleCat.uliftFunctor.{u+1,u} R
  have h := H.mapDerivedCategoryFactors.hom.naturality ((limC).map x.hom')
  have k := congrArg Q.map (projectionLimit_natural J.cocomplex x.hom)
  rw [Functor.map_comp, Functor.map_comp] at k
  have t := chartUnit_natural (largeMap ((A).map x.hom))
  change H.mapDerivedCategory.map _ ≫ H.mapDerivedCategoryFactors.hom.app _ ≫
      Q.map (projectionLimit K.cocomplex).hom ≫ chartUnit (L K) =
    (H.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (projectionLimit J.cocomplex).hom ≫
      chartUnit (L J)) ≫ _
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (Q.map _), k,
    Category.assoc, t]
  simp only [Category.assoc]
  rfl

/-- Sections of product diagrams computed by taking the alternating
coface complexes first. -/
@[expose] def productChartIso :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.obj
        (Q.obj ((limC).obj J.cochainComplex)) ≅ chartLimit (largeDiagram (simplexComplex.obj D)) :=
  projectionIso J ≪≫ chartSimplexIso J

/-- Naturality of the two computations of sections of a product diagram. -/
theorem productChartIso_natural {f : D ⟶ E} (x : InjectiveResolution.Hom J K f) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map
        (Q.map ((limC).map x.hom')) ≫ (productChartIso K).hom =
      (productChartIso J).hom ≫ chartLimitMap (largeMap (simplexComplex.map f)) := by
  rw [productChartIso, productChartIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    projectionIso_natural J K x, Category.assoc, chartSimplexIso_natural J K x, Category.assoc]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
