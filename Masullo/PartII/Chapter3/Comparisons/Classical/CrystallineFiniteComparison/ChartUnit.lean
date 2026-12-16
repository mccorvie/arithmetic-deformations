module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartScalars
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Exchange
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! The comparison from ordinary limits of chart complexes to their derived limits. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory Linear.Transition
attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
local notation "Q₀" => HomotopyCategory.Plus.quotient _
local notation:max "mh" X:arg => Functor.mapHomotopyCategoryPlus X
local notation:max "mc" X:arg => Functor.mapHomologicalComplex X (ComplexShape.up ℤ)
local notation:max "un" X:arg => Functor.rightDerivedFunctorPlusUnith X
local notation:max "rf" X:arg => Functor.rightDerivedFunctorPlus X
local notation:max "df" X:arg => Functor.mapDerivedCategory X
local notation:max "fac" X:arg => Functor.mapDerivedCategoryFactors X
local notation:max "pfc" X:arg => Functor.mapDerivedCategoryPlusFactorsh X

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

private theorem exact_quotient [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : CochainComplex.Plus A) :
    (quotientCompQhIso B).inv.app ((mc F).obj X.obj) ≫
        Plus.ι.map ((pfc F).inv.app ((Q₀).obj X)) =
      (fac F).inv.app X.obj ≫ (df F).map ((quotientCompQhIso A).inv.app X.obj) := by
  let K := (HomotopyCategory.quotient _ (.up ℤ)).obj X.obj
  change _ ≫ F.mapDerivedCategoryFactorsh.inv.app K = _
  apply (cancel_mono (F.mapDerivedCategoryFactorsh.hom.app K)).mp
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have e := F.mapDerivedCategoryFactorsh_hom_app X.obj
  have h : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app X.obj = 𝟙 _ := rfl
  erw [h, Qh.map_id, Category.comp_id] at e
  erw [e, Category.assoc, ← Category.assoc ((df F).map _), ← Functor.map_comp,
    Iso.inv_hom_id_app, (df F).map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]

variable [EnoughInjectives A]

/-- The right derived unit on complexes, starting from ordinary localization. -/
@[expose] def rawUnit (X : CochainComplex.Plus A) :
    Q.obj ((mc F).obj X.obj) ⟶ Plus.ι.obj ((rf F).obj (Plus.Qh.obj ((Q₀).obj X))) :=
  (quotientCompQhIso B).inv.app ((mc F).obj X.obj) ≫ Plus.ι.map ((un F).app ((Q₀).obj X))

theorem rawUnit_natural {X Y : CochainComplex.Plus A} (a : X ⟶ Y) :
    Q.map ((mc F).map a.hom) ≫ rawUnit F Y =
      rawUnit F X ≫ Plus.ι.map ((rf F).map (Plus.Qh.map ((Q₀).map a))) := by
  have h := congrArg Plus.ι.map ((un F).naturality ((Q₀).map a))
  rw [Functor.map_comp, Functor.map_comp] at h
  erw [rawUnit, rawUnit, ← Category.assoc,
    (quotientCompQhIso B).inv.naturality ((mc F).map a.hom), Category.assoc, h, Category.assoc]
  rfl

end

section
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B]
  (α : A ⥤ A') [α.Additive] [PreservesFiniteLimits α] [PreservesFiniteColimits α]
  (β : B ⥤ B') [β.Additive] [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  (F : A ⥤ B) [F.Additive] (G : A' ⥤ B') [G.Additive]

/-- Formula for the scalar comparison applied to a compatible family,
in the unbounded derived category. -/
theorem rawUnit_exchange (e : α ⋙ G ≅ F ⋙ β)
    (ha : ∀ I, Injective I → G.rightAcyclic (α.obj I)) (X : CochainComplex.Plus A) :
    rawUnit G (α.mapCochainComplexPlus.obj X) ≫
        Plus.ι.map ((exchange e ha).hom.app ((Q₀).obj X)) =
      Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app X.obj) ≫
        (fac β).inv.app ((mc F).obj X.obj) ≫ (df β).map (rawUnit F X) := by
  let f := (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app X.obj
  let Y := F.mapCochainComplexPlus.obj X
  have h : (un G).app ((mh α).obj ((Q₀).obj X)) ≫ (exchange e ha).hom.app ((Q₀).obj X) =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso e).hom.app ((Q₀).obj X)) ≫
      (pfc β).inv.app ((Q₀).obj Y) ≫
      β.mapDerivedCategoryPlus.map ((un F).app ((Q₀).obj X)) :=
    scalar_unit α β F G e ha ((Q₀).obj X)
  have he := congrArg Plus.ι.map h
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at he
  have hi := (quotientCompQhIso B').inv.naturality f
  dsimp only [Functor.comp_map] at hi
  erw [rawUnit, Category.assoc, he, ← Category.assoc, ← hi, Category.assoc,
    ← Category.assoc ((quotientCompQhIso B').inv.app _), exact_quotient β Y,
    rawUnit, (df β).map_comp, Category.assoc]
  rfl

end
universe u
variable {C : Type u} [SmallCategory C] {R S : Type u} [CommRing R] [CommRing S]
attribute [local instance] chartEnough chartConst chartAdd

/-- The map from ordinary sections on charts to derived sections of the diagram. -/
@[expose] def chartUnit (X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)) :
    Q.obj ((mc lim).obj X.obj) ⟶ chartLimit X :=
  rawUnit lim X

theorem chartUnit_natural {X Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)} (a : X ⟶ Y) :
    Q.map ((mc lim).map a.hom) ≫ chartUnit Y = chartUnit X ≫ chartLimitMap a :=
  rawUnit_natural lim a

variable (q : R →+* S)
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)
local notation "H" => ModuleCat.restrictScalars q
local notation "T" => lim (J := C)
local instance unitCoeffRight : (ModuleCat.restrictScalars.{u+1} q).IsRightAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).isRightAdjoint

/-- The comparison between sections with restricted coefficients and
restriction of the coefficient action after sections. -/
@[expose] def chartLimitRestriction (Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)) :
    (mc lim).obj ((W).mapCochainComplexPlus.obj Y).obj ⟶ (mc H).obj ((mc lim).obj Y.obj) :=
  (NatTrans.mapHomologicalComplex (preservesLimitNatIso (J := C) H).inv (.up ℤ)).app Y.obj

theorem chartUnit_scalars (Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)) :
    chartUnit ((W).mapCochainComplexPlus.obj Y) ≫ (chartLimitScalars q Y).hom =
      Q.map (chartLimitRestriction q Y) ≫ (fac H).inv.app ((mc lim).obj Y.obj) ≫
        (df H).map (chartUnit Y) := by
  let G := ModuleCat.restrictScalars.{u+1} q
  let V := (Functor.whiskeringRight C _ _).obj G
  have : G.IsLeftAdjoint := (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} q).isLeftAdjoint
  have : PreservesFiniteLimits V := (chartWhiskerFinite C G).1
  have : PreservesFiniteColimits V := (chartWhiskerFinite C G).2
  exact rawUnit_exchange V G lim lim (preservesLimitNatIso G).symm
    (fun I _ => chartRestriction_acyclic q I) Y

theorem chartUnit_step {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)}
    {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)} (a : X ⟶ (W).mapCochainComplexPlus.obj Y) :
    chartUnit X ≫ chartLimitStep q a =
      Q.map ((mc lim).map a.hom ≫ chartLimitRestriction q Y) ≫
        (fac H).inv.app ((mc lim).obj Y.obj) ≫ (df H).map (chartUnit Y) := by
  rw [chartLimitStep, ← Category.assoc, ← chartUnit_natural, Category.assoc,
    chartUnit_scalars, Q.map_comp, Category.assoc]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
