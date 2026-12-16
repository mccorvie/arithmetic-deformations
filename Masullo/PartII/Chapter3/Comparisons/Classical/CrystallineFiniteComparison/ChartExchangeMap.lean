module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartExchange

/-! A criterion for naturality of chart descent checked on single objects. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation:max "mh" X:arg => Functor.mapHomotopyCategoryPlus X
local notation:max "un" X:arg => Functor.rightDerivedFunctorPlusUnith X
local notation:max "rf" X:arg => Functor.rightDerivedFunctorPlus X
local notation:max "tm" x:arg => Functor.mapHomotopyCategoryPlusNatTrans x

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ E) (V : C ⥤ D) (L : D ⥤ E) [F.Additive] [V.Additive] [L.Additive]
  (t : F ⟶ V ⋙ L)

open Linear.Transition
local notation:max "df" X:arg => Functor.mapDerivedCategoryPlus X
local notation:max "fac" X:arg => Functor.mapDerivedCategoryPlusFactorsh X
local notation:max "ti" x:arg => Functor.mapHomotopyCategoryPlusNatIso x

variable {C' D' E' : Type*} [Category* C'] [Category* D'] [Category* E']
  [Abelian C'] [Abelian D'] [Abelian E'] [EnoughInjectives C'] [EnoughInjectives D']
  [EnoughInjectives E]
  (F' : C' ⥤ E') (V' : C' ⥤ D') (L' : D' ⥤ E')
  [F'.Additive] [V'.Additive] [L'.Additive]
  (t' : F' ⟶ V' ⋙ L')
  (U : C ⥤ C') (W : D ⥤ D') (M : E ⥤ E')
  [U.Additive] [W.Additive] [M.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  [PreservesFiniteLimits M] [PreservesFiniteColimits M]

variable (a : U ⋙ F' ≅ F ⋙ M) (b : W ⋙ L' ≅ L ⋙ M) (d : V ⋙ W ⟶ U ⋙ V')

/-- Evaluation of the change in the two routes of chart restriction. -/
@[expose] def chartExchangeMap : mh V ⋙ mh W ⟶ mh U ⋙ mh V' :=
  (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (V ⋙ W))).hom ≫
    tm d ≫ (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ V'))).inv

/-- Compatibility of the actions on ordinary sections suffices for naturality on cohomology. -/
theorem chartExchange_square
    (h : ∀ X, M.map (t.app X) ≫ b.inv.app (V.obj X) ≫ L'.map (d.app X) =
      a.inv.app X ≫ t'.app (U.obj X))
    (X : HomotopyCategory.Plus C) :
    (mh M).map ((tm t).app X) ≫ (ti b).inv.app ((mh V).obj X) ≫
        (mh L').map ((chartExchangeMap V V' U W d).app X) =
      (ti a).inv.app X ≫ (tm t').app ((mh U).obj X) := by
  erw [chartExchangeMap, NatTrans.comp_app, NatTrans.comp_app,
    (rfl : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (V ⋙ W))).hom.app X = 𝟙 _),
    (rfl : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ V'))).inv.app X = 𝟙 _),
    Category.comp_id, Category.id_comp]
  apply (HomotopyCategory.Plus.ι E').map_injective
  let Z := X.obj.as
  let p := (M.mapHomologicalComplex (.up ℤ)).map
    ((NatTrans.mapHomologicalComplex t (.up ℤ)).app Z)
  let q := (NatTrans.mapHomologicalComplex b.inv (.up ℤ)).app
    ((V.mapHomologicalComplex (.up ℤ)).obj Z)
  let r := (L'.mapHomologicalComplex (.up ℤ)).map
    ((NatTrans.mapHomologicalComplex d (.up ℤ)).app Z)
  let s := (NatTrans.mapHomologicalComplex a.inv (.up ℤ)).app Z
  let f := (NatTrans.mapHomologicalComplex t' (.up ℤ)).app
    ((U.mapHomologicalComplex (.up ℤ)).obj Z)
  have he : p ≫ q ≫ r = s ≫ f := HomologicalComplex.hom_ext _ _ (fun n => h (Z.X n))
  let Q₀ := HomotopyCategory.quotient E' (.up ℤ)
  have e := congrArg Q₀.map he
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at e
  exact e

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
