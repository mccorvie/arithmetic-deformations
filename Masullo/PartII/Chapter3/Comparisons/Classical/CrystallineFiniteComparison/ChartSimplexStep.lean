module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartSimplexBase
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartComposition
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Changing two coefficient rings on the alternating cochains of a product diagram. -/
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

private theorem composeLarge
    {K L₁ : CochainComplex (C ⥤ ModuleCat.{u} D) ℕ}
    {M : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ}
    {N : CochainComplex (C ⥤ ModuleCat.{u} S) ℕ}
    (i : K ⟶ L₁) (a : K ⟶ ((W m).mapHomologicalComplex _).obj M)
    (b : M ⟶ ((W q).mapHomologicalComplex _).obj N)
    (c : L₁ ⟶ ((W (q.comp m)).mapHomologicalComplex _).obj N)
    (h : ∀ (d : ℕ) (j : C) (x : (K.X d).obj j),
      (c.f d).app j ((i.f d).app j x) = (b.f d).app j ((a.f d).app j x)) :
    largeMap i ≫ largeStep (q.comp m) c = largeStep m a ≫ (wc m).map (largeStep q b) := by
  apply largeValue_ext
  intro d j x
  let g := fun y => ((largeStep (q.comp m) c).hom.f (d : ℤ)).app j y
  let k := fun y => ((largeStep q b).hom.f (d : ℤ)).app j y
  exact ((congrArg g (largeMap_value i d j x)).trans
    (largeStep_value (q.comp m) c d j ((i.f d).app j x))).trans
      ((congrArg (largeValue N d j) (h d j x)).trans
        ((congrArg k (largeStep_value m a d j x)).trans
          (largeStep_value q b d j ((a.f d).app j x))).symm)

variable (f : X ⟶ Y ⋙ ModuleCat.restrictScalars q)
local notation "u" => largeStep q (simplexStep q f)
local notation "v" => largeMap (CategoryTheory.Functor.map simplexComplex (Functor.whiskerRight f (rs m)))

/-- The two ways of mapping a cochain to the underlying diagram
over the common base agree on each simplex. -/
theorem simplexBaseMap_square :
    v ≫ simplexBaseMap (q.comp m) Y =
      simplexBaseMap m X ≫ (wc m).map u := by
  exact composeLarge m q _ (simplexStep m (𝟙 _)) (simplexStep q f)
    (simplexStep (q.comp m) (𝟙 _)) (fun _ _ _ => rfl)

/-- The transition of the derived chart limits can be taken over
the common base before applying cochains. -/
theorem simplexChartBaseIso_step :
    (simplexChartBaseIso m X).hom ≫ chartOverBase m q (chartLimitStep q u) =
      chartLimitMap v ≫ (simplexChartBaseIso (q.comp m) Y).hom := by
  have h := chartLimitStep_comp m q (simplexBaseMap m X) u
    (v ≫ simplexBaseMap (q.comp m) Y) (simplexBaseMap_square m q X Y f)
  unfold chartLimitStep at h
  erw [chartLimitMap_comp v (simplexBaseMap (q.comp m) Y), Category.assoc (chartLimitMap v)] at h
  exact h

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
