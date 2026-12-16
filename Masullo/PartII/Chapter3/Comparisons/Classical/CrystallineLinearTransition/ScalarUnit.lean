module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Ambient
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusNatIsoGlue

/-!
The formula on the derived unit for base change with an exact
coefficient functor. This is the unit computation in the proof of
StacksFrontier's derivedBaseChangePlus_comp_derivedBaseChangePlusIso_hom,
applied directly to the forward isomorphism.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
open CategoryTheory CategoryTheory.Limits DerivedCategory
open Stacks.Cohomology.BoundedBelowComplexes

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Unit computation of DerivedSquareTransComposition, specialized to exact functors.
open CategoryTheory.Functor in
private theorem unit_exact {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnith.app K ≫
        (rightDerivedFunctorPlusIsoMapDerivedCategoryPlus F).hom.app
          (DerivedCategory.Plus.Qh.obj K) =
      F.mapDerivedCategoryPlusFactorsh.inv.app K := by
  have : IsIso F.rightDerivedFunctorPlusUnith :=
    isIso_rightDerivedFunctorPlusUnit_of_preservesHomology F
  have : Localization.Lifting (DerivedCategory.Plus.Qh (C := A))
      (HomotopyCategory.Plus.quasiIso A)
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) F.rightDerivedFunctorPlus :=
    ⟨(asIso F.rightDerivedFunctorPlusUnith).symm⟩
  have : IsIso (F.rightDerivedFunctorPlusUnith.app K) :=
    NatIso.isIso_app_of_isIso F.rightDerivedFunctorPlusUnith K
  have h : (rightDerivedFunctorPlusIsoMapDerivedCategoryPlus F).hom.app
      (DerivedCategory.Plus.Qh.obj K) =
        CategoryTheory.inv (F.rightDerivedFunctorPlusUnith.app K) ≫
          F.mapDerivedCategoryPlusFactorsh.inv.app K := by
    simp only [rightDerivedFunctorPlusIsoMapDerivedCategoryPlus, Localization.liftNatIso_hom,
      Localization.liftNatTrans_app]
    rw [Iso.symm_hom, asIso_inv, NatIso.isIso_inv_app, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp]
    rfl
  rw [h, IsIso.hom_inv_id_assoc]

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

local notation:max "mh" P:arg => Functor.mapHomotopyCategoryPlus P
local notation:max "un" P:arg => Functor.rightDerivedFunctorPlusUnith P
local notation:max "rf" P:arg => Functor.rightDerivedFunctorPlus P
local notation:max "df" P:arg => Functor.mapDerivedCategoryPlus P
local notation:max "fac" P:arg => Functor.mapDerivedCategoryPlusFactorsh P
local notation:max "cf" P:arg => Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus P

private theorem first (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I))
    (K : HomotopyCategory.Plus A) :
    (un G).app ((mh α).obj K) ≫ (rf G).map ((fac α).inv.app K) ≫
        (rf G).map ((cf α).inv.app (Plus.Qh.obj K)) ≫
          (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic α G ha).inv.app
            (Plus.Qh.obj K) =
      (un (α ⋙ G)).app K := by
  erw [← Category.assoc ((rf G).map _), ← Functor.map_comp,
    ← unit_exact α K,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id, ← Category.assoc,
    ← Functor.unit_comp_rightDerivedFunctorPlusComp_app α G K]
  erw [Category.assoc, Iso.hom_inv_id_app
    (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic α G ha), Category.comp_id]

private theorem last (K : HomotopyCategory.Plus A) :
    (un (F ⋙ β)).app K ≫
      (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic F β
        (fun I _ => Functor.rightAcyclic_of_exact β (F.obj I))).hom.app (Plus.Qh.obj K) ≫
      (cf β).hom.app ((rf F).obj (Plus.Qh.obj K)) =
    (fac β).inv.app ((mh F).obj K) ≫ (df β).map ((un F).app K) := by
  erw [← Category.assoc, Functor.unit_comp_rightDerivedFunctorPlusComp_app F β K,
    Category.assoc, (cf β).hom.naturality, ← Category.assoc,
    unit_exact β]

/-- The scalar comparison on an underived family followed by the unit
agrees with its derived comparison after the unit. -/
theorem scalar_unit (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I : A, Injective I → G.rightAcyclic (α.obj I)) (K : HomotopyCategory.Plus A) :
    (un G).app ((mh α).obj K) ≫ (rf G).map ((fac α).inv.app K) ≫
        (derivedBaseChangePlusIso α β F G e ha).hom.app (Plus.Qh.obj K) =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso e).hom.app K) ≫
        (fac β).inv.app ((mh F).obj K) ≫ (df β).map ((un F).app K) := by
  simp only [derivedBaseChangePlusIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  erw [← Category.assoc ((rf G).map ((cf α).inv.app _)),
    ← Category.assoc ((rf G).map ((fac α).inv.app _)), ← Category.assoc, first α G ha,
    ← Category.assoc, Functor.rightDerivedFunctorPlusNatIso_hom_fac_app, Category.assoc,
    last β F]

end
end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
