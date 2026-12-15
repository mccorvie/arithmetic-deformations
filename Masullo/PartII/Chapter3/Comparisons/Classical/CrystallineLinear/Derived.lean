module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Acyclic
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.RingTheory.Dualizing.DerivedHomBaseChange.Conservative

/-!
Forgetting coefficients and taking sections on bounded below complexes.
The unit formula is needed for compatibility with restriction to an ambient
scheme. It characterizes the comparison independently of 07MW.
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

section

universe v t

variable {C : Type t} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Type u) [CommRing R]
  [HasSheafify J (ModuleCat.{u+1} R)] [HasSheafify J AddCommGrpCat.{u+1}]
  [J.HasSheafCompose (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat.{u+1})]
  [EnoughInjectives (Sheaf J (ModuleCat.{u+1} R))]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u+1})]

/-- Forget the base module structure, at the fixed module universe of 07MW. -/
@[expose] def underlying (J : GrothendieckTopology C)
    [J.HasSheafCompose (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat.{u+1})] :
    Sheaf J (ModuleCat.{u+1} R) ⥤ Sheaf J AddCommGrpCat.{u+1} :=
  forgetAction J R

/-- Forget a module structure on sections. -/
@[expose] def ab : ModuleCat.{u+1} R ⥤ AddCommGrpCat.{u+1} :=
  forget₂ (ModuleCat.{u+1} R) AddCommGrpCat

local notation "V" => underlying R J

instance additiveUnderlying : (V).Additive := inferInstanceAs (forgetAction.{u+1} J R).Additive
instance additiveAb : (ab R).Additive :=
  inferInstanceAs (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat).Additive
instance faithfulAb : (ab R).Faithful :=
  inferInstanceAs (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat).Faithful
instance limitsAb : PreservesFiniteLimits (ab R) :=
  inferInstanceAs (PreservesFiniteLimits (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat))
instance colimitsAb : PreservesFiniteColimits (ab R) :=
  inferInstanceAs (PreservesFiniteColimits (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat))

variable (G : Sheaf J AddCommGrpCat.{u+1} ⥤ AddCommGrpCat.{u+1}) [G.Additive]
local notation "F" => sectionsOver R G
local notation "W" => Functor.mapDerivedCategoryPlus (ab R)

variable [PreservesFiniteLimits (underlying R J)] [PreservesFiniteColimits (underlying R J)]

private def identify :
    (F).mapHomotopyCategoryPlus ⋙ (ab R).mapHomotopyCategoryPlus ≅
      (V).mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    obtain ⟨X, rfl⟩ := X.quotient_obj_surjective
    obtain ⟨Y, rfl⟩ := Y.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (HomotopyCategory.Plus.quotient _).map_surjective f
    rfl)

private def unitForget :
    ((F).mapHomotopyCategoryPlus ⋙ Plus.Qh) ⋙ W ⟶
      Plus.Qh ⋙ (V).mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerLeft (F).mapHomotopyCategoryPlus (ab R).mapDerivedCategoryPlusFactorsh.hom ≫
    Functor.whiskerRight (identify R G).hom Plus.Qh ≫
    Functor.whiskerLeft (V).mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
    Functor.whiskerRight (V).mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlus

private theorem unitForget_app (K : HomotopyCategory.Plus (Sheaf J (ModuleCat.{u+1} R))) :
    (unitForget R G).app K =
      (ab R).mapDerivedCategoryPlusFactorsh.hom.app ((F).mapHomotopyCategoryPlus.obj K) ≫
      G.rightDerivedFunctorPlusUnith.app ((V).mapHomotopyCategoryPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map ((V).mapDerivedCategoryPlusFactorsh.inv.app K) := by
  change (ab R).mapDerivedCategoryPlusFactorsh.hom.app ((F).mapHomotopyCategoryPlus.obj K) ≫
    Plus.Qh.map (𝟙 (G.mapHomotopyCategoryPlus.obj
      ((V).mapHomotopyCategoryPlus.obj K))) ≫ G.rightDerivedFunctorPlusUnith.app
      ((V).mapHomotopyCategoryPlus.obj K) ≫ G.rightDerivedFunctorPlus.map
        ((V).mapDerivedCategoryPlusFactorsh.inv.app K) = _
  erw [Plus.Qh.map_id, Category.id_comp]
  rfl

private def compare :
    (F).rightDerivedFunctorPlus ⋙ W ⟶ (V).mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  ((F).rightDerivedFunctorPlus ⋙ W).rightDerivedDesc
    (Functor.whiskerRight (F).rightDerivedFunctorPlusUnith W)
    (HomotopyCategory.Plus.quasiIso _) _ (unitForget R G)

private theorem compare_iso
    (h : ∀ I, Injective I → G.rightAcyclic ((V).obj I)) : IsIso (compare R G) := by
  unfold compare
  rw [← Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc]
  apply (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso
  intro K
  rw [unitForget_app]
  have hunit := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G
    ((V).mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.localizerMorphism _).functor.obj K))
    (fun n => h _ (by
      obtain ⟨K, hK⟩ := K
      obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
      exact (L.X n).property))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hunit (Functor.map_isIso _ _))

/-- The comparison on complexes, computed using injectives on the module side. -/
def forgetIso (h : ∀ I, Injective I → G.rightAcyclic ((V).obj I)) :
    (Plus.Qh ⋙ (F).rightDerivedFunctorPlus) ⋙ W ≅
      (V).mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ G.rightDerivedFunctorPlus :=
  have := compare_iso R G h
  Functor.isoWhiskerLeft Plus.Qh (asIso (compare R G)) ≪≫
    Functor.isoWhiskerRight (V).mapDerivedCategoryPlusFactorsh G.rightDerivedFunctorPlus

/-- On composing with the unit this is restriction of the abelian derived unit. -/
theorem forgetIso_unit (h : ∀ I, Injective I → G.rightAcyclic ((V).obj I))
    (K : HomotopyCategory.Plus (Sheaf J (ModuleCat.{u+1} R))) :
    (W).map ((F).rightDerivedFunctorPlusUnith.app K) ≫ (forgetIso R G h).hom.app K =
      (ab R).mapDerivedCategoryPlusFactorsh.hom.app ((F).mapHomotopyCategoryPlus.obj K) ≫
        G.rightDerivedFunctorPlusUnith.app ((V).mapHomotopyCategoryPlus.obj K) := by
  have hu : (W).map ((F).rightDerivedFunctorPlusUnith.app K) ≫
      (compare R G).app (Plus.Qh.obj K) = (unitForget R G).app K :=
    Functor.rightDerived_fac_app ((F).rightDerivedFunctorPlus ⋙ W)
      (Functor.whiskerRight (F).rightDerivedFunctorPlusUnith W)
      (HomotopyCategory.Plus.quasiIso _) _ (unitForget R G) K
  change _ ≫ (compare R G).app (Plus.Qh.obj K) ≫
    G.rightDerivedFunctorPlus.map ((V).mapDerivedCategoryPlusFactorsh.hom.app K) = _
  erw [← Category.assoc, hu, unitForget_app, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, G.rightDerivedFunctorPlus.map_id, Category.comp_id]

end

/-- Conservativity here is applied only to morphisms already defined over the base. -/
theorem reflectIso {R : Type u} [CommRing R] {X Y : Plus (ModuleCat.{u+1} R)} (f : X ⟶ Y)
    (h : IsIso ((ab R).mapDerivedCategoryPlus.map f)) : IsIso f := by
  have h' : IsIso ((forget₂ (ModuleCat.{u+1} R) AddCommGrpCat).mapDerivedCategory.map
      (Plus.ι.map f)) := Plus.ι.map_isIso ((ab R).mapDerivedCategoryPlus.map f)
  have := isIso_of_reflects_iso (Plus.ι.map f)
    (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat).mapDerivedCategory
  exact isIso_of_reflects_iso f Plus.ι

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
