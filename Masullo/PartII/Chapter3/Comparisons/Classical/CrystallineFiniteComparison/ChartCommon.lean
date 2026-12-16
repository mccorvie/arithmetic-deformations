module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartUnit
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartTower
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Transport

/-! Two successive scalar restrictions on linear chart sections. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory Linear.Transition
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard openLimits
universe u
variable {D R S : Type u} [CommRing D] [CommRing R] [CommRing S] (m : D →+* R) (q : R →+* S)
local notation:max "rs" f:arg => ModuleCat.restrictScalars f
local notation:max "res" f:arg => Functor.mapDerivedCategory (rs f)
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "rc" f:arg => mc (rs f)
local notation:max "fac" f:arg => Functor.mapDerivedCategoryFactors (rs f)

private theorem compose_restriction (Y : CochainComplex (ModuleCat.{u+1} S) ℤ) :
    (derivedRestrictScalarsCompIso.{u,u+1} m q).hom.app (Q.obj Y) =
      (res m).map ((fac q).hom.app Y) ≫ (fac m).hom.app ((rc q).obj Y) ≫
        (fac (q.comp m)).inv.app Y := by
  have h : (Functor.mapHomologicalComplexCompIso
      (ModuleCat.restrictScalarsComp m q).symm (ComplexShape.up ℤ)).hom.app Y =
      𝟙 ((rc m).obj ((rc q).obj Y)) := by
    ext n : 1
    rfl
  simp [derivedRestrictScalarsCompIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  erw [h, Q.map_id, Category.id_comp]

/-- The scalar identifications used for the two independently constructed towers coincide. -/
theorem chartOverBase_identification (Y : DerivedCategory (ModuleCat.{u+1} S)) :
    (derivedRestrictScalarsCompIso.{u,u+1} m q).hom.app Y =
      (scalarRestrictionIso m q (q.comp m) rfl).inv.app Y := by
  let a := (derivedRestrictScalarsCompIso.{u,u+1} m q).hom
  let b := (scalarRestrictionIso m q (q.comp m) rfl).inv
  let e := Q.objObjPreimageIso Y
  have hb : a.app (Q.obj (Q.objPreimage Y)) = b.app (Q.obj (Q.objPreimage Y)) := by
    have h : (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' m q (q.comp m) rfl)
      (ComplexShape.up ℤ)).inv.app (Q.objPreimage Y) = 𝟙 _ := by
      ext n : 1
      rfl
    erw [compose_restriction, scalarRestrictionIso_inv_Q, h, Q.map_id, Category.id_comp]
  exact (cancel_epi ((res q ⋙ res m).map e.hom)).mp
    ((a.naturality e.hom).trans ((congrArg (· ≫ _) hb).trans (b.naturality e.hom).symm))

variable {C : Type u} [SmallCategory C]
local notation:max "W" f:arg => Functor.obj (Functor.whiskeringRight C _ _) (rs f)
local notation:max "wc" f:arg => Functor.mapCochainComplexPlus (W f)
variable {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)}
    {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)}

/-- Ordinary limits of the diagram complexes with their semilinear map. -/
@[expose] def familyStep (a : X ⟶ (wc q).obj Y) :
    (mc lim).obj X.obj ⟶ (rc q).obj ((mc lim).obj Y.obj) :=
  (mc lim).map a.hom ≫ chartLimitRestriction q Y

/-- Compute the transition over the common base on the unit of the derived limit. -/
theorem chartUnit_overBase (a : X ⟶ (wc q).obj Y) :
    (fac m).inv.app ((mc lim).obj X.obj) ≫ (res m).map (chartUnit X) ≫
        chartOverBase m q (chartLimitStep q a) =
      Q.map ((rc m).map (familyStep q a)) ≫ (fac (q.comp m)).inv.app ((mc lim).obj Y.obj) ≫
        (res (q.comp m)).map (chartUnit Y) := by
  have h := restrict_semilinear m (q.comp m) q rfl (familyStep q a) (chartUnit Y)
  have e : (rc m).map (familyStep q a) ≫ (NatIso.mapHomologicalComplex
      (ModuleCat.restrictScalarsComp' m q (q.comp m) rfl) (.up ℤ)).inv.app
        ((mc lim).obj Y.obj) = (rc m).map (familyStep q a) := by
    ext n : 1
    rfl
  erw [e, ← chartUnit_step q a] at h
  erw [chartOverBase, chartOverBase_identification, h, (res m).map_comp (chartUnit X) (chartLimitStep q a), Category.assoc]


/-- Precomposing the canonical scalar comparison with the unit. -/
theorem chartUnit_split (Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S)) :
    (fac m).inv.app ((mc lim).obj ((wc q).obj Y).obj) ≫ (res m).map (chartUnit ((wc q).obj Y)) ≫
        (res m).map (chartLimitScalars q Y).hom =
      Q.map ((rc m).map (chartLimitRestriction q Y)) ≫
        (fac (q.comp m)).inv.app ((mc lim).obj Y.obj) ≫
          (res (q.comp m)).map (chartUnit Y) ≫
            (scalarRestrictionIso m q (q.comp m) rfl).hom.app (chartLimit Y) := by
  have h := restrict_semilinear m (q.comp m) q rfl (chartLimitRestriction q Y) (chartUnit Y)
  have e : (rc m).map (chartLimitRestriction q Y) ≫ (NatIso.mapHomologicalComplex
      (ModuleCat.restrictScalarsComp' m q (q.comp m) rfl) (.up ℤ)).inv.app
        ((mc lim).obj Y.obj) = (rc m).map (chartLimitRestriction q Y) := by
    ext n : 1
    rfl
  erw [e, ← chartUnit_scalars q Y] at h
  erw [← (res m).map_comp, reassoc_of% h, Iso.inv_hom_id_app, Category.comp_id]
end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
