module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Derived

/-!
Derive a transformation of sections along exact restriction. The formula
uses the same factorization as SmallSite.AmbientRestrictionDerived so that
it specializes to the given abelian map.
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

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  {F : C ⥤ E} [F.Additive] {G : D ⥤ E} [G.Additive]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (t : F ⟶ P ⋙ G)

private def beforeLocalization :
    F.mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶
      Plus.Qh ⋙ P.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryPlusNatTrans t) Plus.Qh ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).inv Plus.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft P.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight P.mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

/-- Derive the transformation, then evaluate on bounded below complexes. -/
def push :
    Plus.Qh ⋙ F.rightDerivedFunctorPlus ⟶
      P.mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerLeft Plus.Qh (F.rightDerivedFunctorPlus.rightDerivedDesc
    F.rightDerivedFunctorPlusUnith (HomotopyCategory.Plus.quasiIso _) _
    (beforeLocalization P t)) ≫
      Functor.whiskerRight P.mapDerivedCategoryPlusFactorsh.hom G.rightDerivedFunctorPlus

/-- The derived restriction on a complex, preceded by the unit, is the
degreewise map followed by the unit on the target. -/
theorem push_unit (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnith.app K ≫ (push P t).app K =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans t).app K) ≫
        G.rightDerivedFunctorPlusUnith.app (P.mapHomotopyCategoryPlus.obj K) := by
  have h : Plus.Qh.map
      ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ G))).inv.app K) = 𝟙 _ :=
    (congrArg Plus.Qh.map (rfl : (Functor.mapHomotopyCategoryPlusCompIso
      (Iso.refl (P ⋙ G))).inv.app K = 𝟙 _)).trans (Plus.Qh.map_id _)
  rw [push, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    ← Category.assoc, Functor.rightDerived_fac_app]
  simp only [beforeLocalization, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp, h, Functor.comp_obj, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, G.rightDerivedFunctorPlus.map_id]

end

section

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [EnoughInjectives C]

/-- Test two maps on complexes of injectives. Only the target has to invert
quasi-isomorphisms. -/
theorem compareOnInjectives {F G : HomotopyCategory.Plus C ⥤ E} (f g : F ⟶ G)
    (hg : ∀ {K L} (i : K ⟶ L), IsIso (Plus.Qh.map i) → IsIso (G.map i))
    (h : ∀ K : HomotopyCategory.Plus C, (∀ n, Injective (K.obj.as.X n)) →
      f.app K = g.app K) : f = g := by
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, i, hi, hinj, hl⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K.obj n
  let Y : CochainComplex.Plus C := ⟨L, ⟨n, hl⟩⟩
  let j := (HomotopyCategory.Plus.quotient C).map (ObjectProperty.homMk i : K ⟶ Y)
  have hj : HomotopyCategory.Plus.quasiIso C j := by
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom,
      HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact hi
  have : IsIso (Plus.Qh.map j) :=
    Localization.inverts Plus.Qh (HomotopyCategory.Plus.quasiIso C) j hj
  have := hg j this
  rw [← cancel_mono (G.map j), ← f.naturality, ← g.naturality, h _ hinj]

end

/-- With abelian coefficients this is the pre-existing restriction of global
cohomology classes, transported along the localization isomorphism. -/
theorem push_abelian {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
    (K : HomotopyCategory.Plus (Sheaf (smallTopology S) AddCommGrpCat.{u+1})) :
    (push (CrystallineThickening.abelianAmbientRestriction B)
        (CrystallineThickening.globalSectionsToAmbient B)).app K =
      (CrystallineThickening.derivedGlobalSectionsToAmbient B).app (Plus.Qh.obj K) ≫
        (CrystallineThickening.derivedAmbientGlobalSectionsFunctor B).map
          ((CrystallineThickening.derivedAmbientRestrictionFactorsh B).hom.app K) := by
  rw [push, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
