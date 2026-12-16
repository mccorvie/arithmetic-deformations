module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseStep
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ProjectionIso
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartSimplexStep
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! Computing semilinear sections of a product diagram using simplex cochains. -/
public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard openLimits
universe u

private theorem assembleSquare {C D : Type*} [Category* C] [Category* D] (U : C ⥤ D)
    {X Y X' Y' : C} {A B V W E F : D}
    (i : X ≅ X') (j : Y ≅ Y') (k : U.obj X' ≅ A) (l : U.obj Y' ≅ B)
    (p : U.obj X ≅ V) (q : U.obj Y ≅ W) (s : V ≅ E) (t : W ≅ F)
    {x : X ⟶ Y} {y : X' ⟶ Y'} {z : V ⟶ W} {w : E ⟶ F}
    (h : i.hom ≫ y = x ≫ j.hom) (r : U.map x ≫ q.hom = p.hom ≫ z)
    (e : s.hom ≫ w = z ≫ t.hom) :
    (k.inv ≫ U.map y ≫ l.hom) ≫ (l.symm ≪≫ U.mapIso j.symm ≪≫ q ≪≫ t).hom =
      (k.symm ≪≫ U.mapIso i.symm ≪≫ p ≪≫ s).hom ≫ w := by
  have h' : y ≫ j.inv = i.inv ≫ x := by
    rw [← cancel_epi i.hom, ← Category.assoc, h, Category.assoc, j.hom_inv_id,
      Category.comp_id, i.hom_inv_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc (U.map y), ← Functor.map_comp, h', Functor.map_comp,
    Category.assoc, ← Category.assoc (U.map x), r, Category.assoc, e]

variable {C : Type u} [SmallCategory C] {R S D : Type u}
  [CommRing R] [CommRing S] [CommRing D] (m : D →+* R) (q : R →+* S)
local notation:max "rs" f:arg => ModuleCat.restrictScalars f
local notation:max "res" f:arg => Functor.mapDerivedCategory (rs f)
local notation:max "L" I:arg => largeDiagram (Functor.obj simplexComplex I)
local notation:max "U" A:arg => Functor.mapDerivedCategory (ModuleCat.uliftFunctor A)
local notation "limC" => Functor.mapHomologicalComplex lim (ComplexShape.up ℤ)
local notation:max "Z" I:arg => Functor.obj Q (Functor.obj limC (InjectiveResolution.cochainComplex I))
variable {X : C × SimplexCategory ⥤ ModuleCat.{u} R}
    {Y : C × SimplexCategory ⥤ ModuleCat.{u} S}
    (I : InjectiveResolution (X ⋙ ModuleCat.restrictScalars m))
    (J : InjectiveResolution (Y ⋙ ModuleCat.restrictScalars (q.comp m)))
    (K : InjectiveResolution X) (H : InjectiveResolution Y)

/-- The simplex comparison after restriction to a common base. -/
@[expose] def productBaseIso :
    (res m).obj ((ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.obj (Z K)) ≅
      (res m).obj (chartLimit (L X)) :=
  (liftRestrictIso m).symm.app _ ≪≫
    (U D).mapIso (sectionBaseIso m I K).symm ≪≫
      productChartIso I ≪≫ simplexChartBaseIso m X

/-- Over the common base, the quotient step on the resolved product
diagram is precisely the step on the simplex cochains. -/
theorem productBaseIso_step (f : X ⟶ Y ⋙ ModuleCat.restrictScalars q) :
    ((liftRestrictIso m).inv.app (Z K) ≫
        (ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory.map
          (restrictStep m q (sectionMap q f K H)) ≫
        (liftRestrictIso (q.comp m)).hom.app (Z H)) ≫ (productBaseIso (q.comp m) J H).hom =
      (productBaseIso m I K).hom ≫ chartOverBase m q
        (chartLimitStep q (largeStep q (simplexStep q f))) := by
  let g := Functor.whiskerRight f (rs m)
  let x : InjectiveResolution.Hom I J g :=
    ⟨InjectiveResolution.desc g J I, congr($(InjectiveResolution.desc_commutes g J I).f 0)⟩
  exact assembleSquare (ModuleCat.uliftFunctor.{u+1,u} D).mapDerivedCategory
    (sectionBaseIso m I K) (sectionBaseIso (q.comp m) J H)
    ((liftRestrictIso m).app (Z K)) ((liftRestrictIso (q.comp m)).app (Z H))
    (productChartIso I) (productChartIso J) (simplexChartBaseIso m X)
    (simplexChartBaseIso (q.comp m) Y) (sectionBase_step m q f I J K H x)
    (productChartIso_natural I J x) (simplexChartBaseIso_step m q X Y f)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
