module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Derived
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
Transport of a bounded-below comparison through restriction of scalars.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat

section Transport

variable {R D : Type u} [CommRing R] [CommRing D] (r : R →+* D)
local notation "W" => Functor.mapDerivedCategory (ab R)

/-- The scalar restriction comparison, natural in the input complex. -/
def forgetScalars :
    (ModuleCat.restrictScalars r).mapDerivedCategory ⋙ W ≅ (ab D).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars r) (ab R)

/-- A comparison square in bounded-below derived categories passes to the
unbounded categories and through the restriction of scalars. -/
theorem transport {X Y : Plus (ModuleCat.{u+1} D)} {U V : Plus AddCommGrpCat.{u+1}}
    (f : X ⟶ Y) (g : U ⟶ V)
    (i : (ab D).mapDerivedCategoryPlus.obj X ≅ U)
    (j : (ab D).mapDerivedCategoryPlus.obj Y ≅ V)
    (h : (ab D).mapDerivedCategoryPlus.map f ≫ j.hom = i.hom ≫ g) :
    (W).map ((ModuleCat.restrictScalars r).mapDerivedCategory.map (Plus.ι.map f)) ≫
        (forgetScalars r).hom.app (Plus.ι.obj Y) ≫ Plus.ι.map j.hom =
      ((forgetScalars r).hom.app (Plus.ι.obj X) ≫ Plus.ι.map i.hom) ≫
        Plus.ι.map g := by
  have hn := (forgetScalars r).hom.naturality (Plus.ι.map f)
  dsimp only [Functor.comp_map] at hn
  have hh := congrArg Plus.ι.map h
  rw [Functor.map_comp, Functor.map_comp] at hh
  erw [← Category.assoc, hn, Category.assoc, Category.assoc, hh]
  rfl

end Transport

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
