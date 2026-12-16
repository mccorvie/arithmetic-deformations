module

import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Units
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Source
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived

/-!
Computation of the finite-level source comparison on the restriction of the
injective resolution chosen on the full crystalline site.
-/
public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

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
attribute [local instance high] composeModules sheafifyModules enoughModules

private theorem move_resolution {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (U : A ⥤ B) (V W : B ⥤ C) (e : V ≅ W) {X Y Z : A} {D : B} {E : C}
    (f : E ⟶ V.obj D) (g : D ⟶ U.obj X) (h : D ⟶ U.obj Z) (i : X ⟶ Y) (j : Y ⟶ Z)
    (hh : g ≫ U.map (i ≫ j) = h) :
    (f ≫ V.map g) ≫ e.hom.app (U.obj X) ≫ W.map (U.map i) ≫ W.map (U.map j) =
      f ≫ V.map h ≫ e.hom.app (U.obj Z) := by
  rw [Category.assoc, ← W.map_comp, ← U.map_comp, ← e.hom.naturality,
    ← Category.assoc (V.map _), ← V.map_comp, hh]

section

variable (S : GlobalCrystallineSituation.{u})
  (E : SheafOfModules.{u} (structureSheaf S))
  (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (ModuleSheaf S) 0).obj
    ((moduleULift S).obj E)))

local notation "M" => Functor.obj (moduleULift S) E
local notation "U" => baseModuleGlobalSections S
local notation "F" => crystallineΓ S
local notation "K" => (ObjectProperty.FullSubcategory.mk I.cocomplex I.boundedBelow :
  CochainComplex.Plus (ModuleSheaf S))
local notation:max "q" X:arg => Functor.obj (HomotopyCategory.Plus.quotient _) X
local notation "L" => Functor.obj (Functor.mapCochainComplexPlus (coefficients S)) K

/-- The explicit comparison, starting at the localization of the complex of
compatible families. -/
def familiesUnit :
    DerivedCategory.Q.obj (((U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cocomplex) ⟶
      Plus.ι.obj ((F).rightDerivedFunctorPlus.obj (Plus.Qh.obj (q L))) :=
  ((U).mapHomologicalComplexQhIso I.boundedBelow).inv ≫
    Plus.ι.map (Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso
      (coefficientSectionsIso S)).hom.app (q K)) ≫ (F).rightDerivedFunctorPlusUnith.app (q L))

/-- Comparison of sections on each term of a resolution. -/
@[expose] def sectionsChain :
    (U).mapCochainComplexPlus.obj K ⟶ (F).mapCochainComplexPlus.obj L :=
  ObjectProperty.homMk (((coefficientSectionsIso S).hom.mapHomologicalComplex _).app I.cocomplex)

/-- The explicit unit uses the ordinary localization of the sections
of the resolution, followed by the termwise comparison. -/
theorem familiesUnit_localization :
    familiesUnit S E I = ((quotientCompQhIso _).app
      (((U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cocomplex)).inv ≫
        Plus.ι.map (Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map
          (sectionsChain S E I)) ≫ (F).rightDerivedFunctorPlusUnith.app (q L)) := by
  have h := Iso.ext (Coefficient.localization U K)
  erw [familiesUnit, h]
  rfl

/-- Evaluation of the localized comparison in the unbounded derived category. -/
theorem familiesUnit_eq :
    ((U).rightDerivedFunctorPlusInjectiveResolutionIso M I).inv ≫
      Plus.ι.map ((sourceIso S E).hom ≫ (F).rightDerivedFunctorPlus.map
        (singleResolved S E I).hom) = familiesUnit S E I := by
  rw [Functor.rightDerivedFunctorPlusInjectiveResolutionIso_inv,
    Functor.mapHomologicalComplexDerivedUnit, familiesUnit, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, sourceIso_resolution]

end

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance familiesUnitPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))) (n : ℕ)

local notation "T" => finiteSite p γ g n
local notation "O" => SheafOfModules.unit (structureSheaf T)
local notation "J" => restrictedResolution p γ g n
local notation "q" => Ideal.Quotient.mk (P ^ (n+1))
local notation "a" => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P ^ (n+1)))))
local notation "b" => finiteScalars p γ g n
local notation "U" => baseModuleGlobalSections T
local notation "V" => Functor.mapDerivedCategory (ModuleCat.restrictScalars b)
local notation "W" => Functor.mapDerivedCategory (ModuleCat.restrictScalars a) ⋙
  Functor.mapDerivedCategory (ModuleCat.restrictScalars q)
local notation "e" => scalarRestrictionIso q a b (finiteScalars_eq p γ g n)
local notation "i" => sourceIso T O
local notation "j" => CategoryTheory.Functor.map (Functor.rightDerivedFunctorPlus (crystallineΓ T))
  (Iso.hom (singleResolved T O J))

/-- Paper: Complete II.3.8.2.1, p. 208. Compute the finite source map after
evaluation on the restricted injective resolution. The outer comparison
is the natural identification of the two scalar restrictions. -/
theorem resolvedSource :
    (finiteIso p γ g n).inv ≫ (levelIso p γ g n).hom ≫
      (W).map (Plus.ι.map (i).hom) ≫ (W).map (Plus.ι.map j) =
    (ModuleCat.restrictScalars b).mapDerivedCategoryFactors.inv.app
        (((U).mapHomologicalComplex (ComplexShape.up ℤ)).obj (J).cocomplex) ≫
      (V).map (familiesUnit T O J) ≫ (e).hom.app _ := by
  rw [finiteIso_inv, levelIso_eq]
  exact move_resolution Plus.ι V W e _ _ _ (i).hom j (familiesUnit_eq T O J)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
