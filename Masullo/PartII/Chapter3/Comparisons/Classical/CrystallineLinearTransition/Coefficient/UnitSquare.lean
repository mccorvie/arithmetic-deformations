module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Units

/-! Compatibility of the two localizations with change of scalars on families. -/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition.Coefficient

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E]

local notation:max "on" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "mh" F:arg => Functor.mapHomotopyCategoryPlus F
local notation:max "un" F:arg => Functor.rightDerivedFunctorPlusUnith F
local notation:max "rf" F:arg => Functor.rightDerivedFunctorPlus F
local notation:max "df" F:arg => Functor.mapDerivedCategoryPlus F
local notation:max "fac" F:arg => Functor.mapDerivedCategoryPlusFactorsh F
local notation:max "cf" F:arg => Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus F
local notation:max "loc" L:arg => Iso.app (quotientCompQhIso _) L
local notation:max "q" X:arg => Functor.obj (HomotopyCategory.Plus.quotient _) X

/-- Passing the unit square from the bounded-below localization to the
unbounded one used for the Milnor tower. -/
theorem unit_square (C : A ⥤ B) [C.Additive] [PreservesFiniteLimits C] [PreservesFiniteColimits C]
    (X : CochainComplex.Plus B) (Y : CochainComplex.Plus A)
    (m : X.obj ⟶ (on C).obj Y.obj)
    {X' : HomotopyCategory.Plus B} {Y' : HomotopyCategory.Plus A}
    (a : q X ⟶ X') (b : q Y ⟶ Y')
    {Z : DerivedCategory.Plus B} {W : DerivedCategory.Plus A}
    (u : Plus.Qh.obj X' ⟶ Z) (v : Plus.Qh.obj Y' ⟶ W)
    (i : Z ⟶ (df C).obj W)
    (h : Plus.Qh.map a ≫ u ≫ i =
      Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk X.property
        (C.mapCochainComplexPlus.obj Y).property m) ≫
        Plus.Qh.map ((mh C).map b) ≫ (fac C).inv.app Y' ≫ (df C).map v) :
    ((loc X.obj).inv ≫ Plus.ι.map (Plus.Qh.map a ≫ u)) ≫ Plus.ι.map i =
      Q.map m ≫ C.mapDerivedCategoryFactors.inv.app Y.obj ≫
        C.mapDerivedCategory.map ((loc Y.obj).inv ≫ Plus.ι.map (Plus.Qh.map b ≫ v)) := by
  have hn := (fac C).inv.naturality b
  dsimp only [Functor.comp_map] at hn
  have hm := (quotientCompQhIso B).inv.naturality m
  dsimp only [Functor.comp_map] at hm
  erw [Category.assoc, ← Functor.map_comp, Category.assoc, h,
    ← Category.assoc (Plus.Qh.map ((mh C).map b)), hn, Category.assoc,
    ← Functor.map_comp (df C), Functor.map_comp Plus.ι, ← Category.assoc, ← hm,
    Category.assoc, Functor.map_comp Plus.ι, ← Category.assoc ((loc _).inv), factors C Y,
    Category.assoc, Functor.map_comp C.mapDerivedCategory]
  rw [Functor.map_comp Plus.ι, Functor.map_comp C.mapDerivedCategory,
    Functor.map_comp C.mapDerivedCategory]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition.Coefficient
