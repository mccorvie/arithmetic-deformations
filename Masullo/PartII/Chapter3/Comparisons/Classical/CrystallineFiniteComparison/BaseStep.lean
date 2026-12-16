module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseResolution
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! Naturality over a common base of the section maps over quotient rings. -/
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits DerivedCategory CoefficientReduction
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {C : Type u} [SmallCategory C] (q : R →+* S) (s : S →+* T)

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "Uc" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)
local notation:max "Ud" r:arg => Functor.obj (Functor.whiskeringRight C _ _) (U r)
local notation:max "V" r:arg => Functor.mapHomologicalComplex (Ud r) (ComplexShape.up ℤ)
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "fac" r:arg => Functor.mapDerivedCategoryFactors (U r)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation "limC" => lim.mapHomologicalComplex (ComplexShape.up ℤ)

variable {M : C ⥤ ModuleCat.{u} S} {N : C ⥤ ModuleCat.{u} T}
    (f : M ⟶ N ⋙ ModuleCat.restrictScalars s)
    (I : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q))
    (J : InjectiveResolution (N ⋙ ModuleCat.restrictScalars (s.comp q)))
    (K : InjectiveResolution M) (H : InjectiveResolution N)

/-- The semilinear section map over a common base can be computed by
any ordinary comparison of resolutions of the restricted diagrams. -/
public theorem sectionBase_step
    (x : InjectiveResolution.Hom I J (Functor.whiskerRight f (U q))) :
    (sectionBaseIso q I K).hom ≫ restrictStep q s (sectionMap s f K H) =
      Q.map ((limC).map x.hom') ≫ (sectionBaseIso (s.comp q) J H).hom := by
  change sectionMap q (𝟙 _) I K ≫ _ = _
  erw [sectionMap_comp, Category.id_comp]
  exact (sectionBase_natural (s.comp q) J H _ I x.hom' x.ι'_comp_hom').symm

end Masullo.ADIV.PrimeComparison.CrystallineTower
