module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LargeValue
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartScalars
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Restriction of scalars on the alternating cochains of a product diagram. -/
public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard openLimits
universe u
variable {C : Type u} [SmallCategory C] {R S D : Type u}
  [CommRing R] [CommRing S] [CommRing D] (m : D →+* R) (q : R →+* S)
local notation:max "rs" f:arg => ModuleCat.restrictScalars f
local notation:max "res" f:arg => Functor.mapDerivedCategory (rs f)
local notation:max "W" f:arg => Functor.obj (Functor.whiskeringRight C _ _) (rs f)
local notation:max "wc" f:arg => Functor.mapCochainComplexPlus (W f)
local notation:max "L" I:arg => largeDiagram (Functor.obj simplexComplex I)
local notation "E" => ComplexShape.embeddingUpNat
variable (X : C × SimplexCategory ⥤ ModuleCat.{u} R)
    (Y : C × SimplexCategory ⥤ ModuleCat.{u} S)

/-- Raising the module universe and taking simplex cochains commute
with restricting scalars. -/
@[expose] def simplexBaseMap : L (X ⋙ rs m) ⟶ (wc m).obj (L X) :=
  largeStep m (simplexStep m (𝟙 _))

theorem simplexBaseMap_isIso : IsIso (simplexBaseMap m X).hom := by
  let H := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} D)
  let g := simplexStep m (𝟙 (X ⋙ rs m))
  have : IsIso g := by
    unfold g simplexStep
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso (W m)).app
      (Functor.curry.obj X).flip).isIso_inv
  have : IsIso (extendMap g E) := ((E).extendFunctor _).map_isIso g
  exact inferInstanceAs (IsIso ((H.mapHomologicalComplex _).map
    (extendMap g E ≫ (mapHomologicalComplexExtendIso (W m) (simplexComplex.obj X) E).hom)))

/-- The change of ring on the coface diagrams and their derived limits. -/
@[expose] def simplexChartBaseIso :
    chartLimit (L (X ⋙ rs m)) ≅ (res m).obj (chartLimit (L X)) :=
  have := simplexBaseMap_isIso m X
  have := chartLimitMap_isIso (simplexBaseMap m X) inferInstance
  asIso (chartLimitMap (simplexBaseMap m X)) ≪≫ chartLimitScalars m (L X)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
