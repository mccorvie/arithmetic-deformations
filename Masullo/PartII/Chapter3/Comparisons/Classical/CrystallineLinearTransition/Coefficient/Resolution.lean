module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Units

/-!
Computation of the source isomorphism after localization at the actual resolution.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition.Coefficient

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CochainComplex.InjectiveResolution

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E] [EnoughInjectives A] [EnoughInjectives B]
  (C : A ⥤ B) [C.Additive] [PreservesFiniteLimits C] [PreservesFiniteColimits C]
  (F : A ⥤ E) [F.Additive] (G : B ⥤ E) [G.Additive]
  (e : F ≅ C ⋙ G) (ha : ∀ I : A, Injective I → G.rightAcyclic (C.obj I))

local notation:max "on" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "mh" F:arg => Functor.mapHomotopyCategoryPlus F
local notation:max "un" F:arg => Functor.rightDerivedFunctorPlusUnith F
local notation:max "rf" F:arg => Functor.rightDerivedFunctorPlus F
local notation:max "df" F:arg => Functor.mapDerivedCategoryPlus F
local notation:max "fac" F:arg => Functor.mapDerivedCategoryPlusFactorsh F
local notation:max "cf" F:arg => Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus F
local notation:max "q" X:arg => Functor.obj (HomotopyCategory.Plus.quotient _) X
local notation "a" => Functor.rightDerivedFunctorPlusNatIso e
local notation "b" => Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic C G ha

/-- First compare the two units on a complex, before inverting the resolution map. -/
theorem compare_unit (K : HomotopyCategory.Plus A) :
    (un F).app K ≫ (a).hom.app (Plus.Qh.obj K) ≫ (b).hom.app (Plus.Qh.obj K) ≫
        (rf G).map ((cf C).hom.app (Plus.Qh.obj K) ≫ (fac C).hom.app K) =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso e).hom.app K) ≫
        (un G).app ((mh C).obj K) := by
  erw [← Category.assoc, Functor.rightDerivedFunctorPlusNatIso_hom_fac_app, Category.assoc,
    ← Category.assoc ((un (C ⋙ G)).app K), Functor.unit_comp_rightDerivedFunctorPlusComp_app,
    Category.assoc, ← Functor.map_comp, ← Category.assoc ((un C).app K), unit_exact,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

variable (X : A) (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor A 0).obj X))
local notation "K" => (ObjectProperty.FullSubcategory.mk I.cocomplex I.boundedBelow :
  CochainComplex.Plus A)
/-- The exact functor sends the resolution map to an isomorphism. -/
theorem resolved_isIso : IsIso (Plus.qhHomMk (C.obj X) (C.mapCochainComplexPlus.obj K).property
      ((C.mapCochainComplexSingleFunctor 0).inv.app X ≫ (on C).map I.ι)) := by
  have h := exact_single C X K I.ι
  erw [← qhHom_eq_qhHomMk X I] at h
  have hcomp : IsIso ((df C).map (qhHom X I) ≫ (fac C).hom.app (q K)) := by infer_instance
  rw [← h] at hcomp
  exact IsIso.of_isIso_comp_left ((singleChange C).hom.app X) _

local notation "z" => Functor.obj (Plus.singleFunctor A 0) X

/-- The source identification at a single object commutes with localization of
its resolution, followed by the unit for the functor of sections. -/
theorem compare_resolution :
    (un F).app (q K) ≫ (rf F).map (qhIso X I).inv ≫ (a).hom.app z ≫
      (b).hom.app z ≫ (rf G).map ((cf C).hom.app z ≫ (singleChange C).hom.app X) ≫
        (rf G).map (Plus.qhHomMk (C.obj X) (C.mapCochainComplexPlus.obj K).property
      ((C.mapCochainComplexSingleFunctor 0).inv.app X ≫ (on C).map I.ι)) =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso e).hom.app (q K)) ≫
        (un G).app ((mh C).obj (q K)) := by
  have h := exact_single C X K I.ι
  erw [← qhHom_eq_qhHomMk X I] at h
  erw [← Functor.map_comp, Category.assoc ((cf C).hom.app z), h,
    ← Category.assoc ((cf C).hom.app z), ← (cf C).hom.naturality,
    ← Category.assoc ((rf F).map _), (a).hom.naturality,
    Category.assoc ((a).hom.app _), ← Category.assoc ((rf (C ⋙ G)).map _),
    (b).hom.naturality]
  dsimp only [Functor.comp_map]
  erw [Category.assoc ((b).hom.app _), ← Functor.map_comp, ← Category.assoc ((rf C).map _),
    ← Category.assoc ((rf C).map _), ← Functor.map_comp, (qhIso X I).inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact compare_unit C F G e ha (q K)


local notation "L" => Functor.obj (Functor.mapCochainComplexPlus C) K

/-- Localization of the coefficientwise image of an injective resolution. -/
@[expose] def localizedResolution :
    (Plus.singleFunctor B 0).obj (C.obj X) ≅ Plus.Qh.obj (q L) :=
  have := resolved_isIso C X I
  asIso (Plus.qhHomMk (C.obj X) (L).property
    ((C.mapCochainComplexSingleFunctor 0).inv.app X ≫ (on C).map I.ι))

/-- The formula also applies when the single complex is presented using
extension by zero along the embedding of the nonnegative integers. -/
theorem compare_presentation {Y : DerivedCategory.Plus B}
    (s : (Plus.singleFunctor B 0).obj (C.obj X) ≅ Y) :
    (un F).app (q K) ≫ (rf F).map (qhIso X I).inv ≫
      ((a).app z ≪≫ (b).app z ≪≫ (rf G).mapIso
        (((cf C).app z ≪≫ (singleChange C).app X) ≪≫ s)).hom ≫
      (rf G).map (s.symm ≪≫ localizedResolution C X I).hom =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso e).hom.app (q K)) ≫
        (un G).app (q L) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  erw [← (rf G).map_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (((cf C).app z).hom), (rf G).map_comp]
  exact compare_resolution C F G e ha X I

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition.Coefficient
