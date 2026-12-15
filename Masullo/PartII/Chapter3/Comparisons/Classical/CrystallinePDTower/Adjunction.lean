module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels.Transitions
import StacksFrontier.Homology.KFlat.Resolution

/-!
# The adjunction square for the direct levels

ADIV v1, Theorem 5.3.1, pp. 30–31. Complete II.3.8.2.1, p. 208.
To check a square for the transition on direct extensions, take its
adjoint along the higher precision. The two successive units then
combine to the unit for the lower precision.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory DerivedCategory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
universe u

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  (q : A →+* R) (s : R →+* S)

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "fac" r:arg => Functor.mapDerivedCategoryFactors (U r)
local notation:max "Uc" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)
local notation:max "Ec" r:arg => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars r) (ComplexShape.up ℤ)
local notation:max "adj" r:arg => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj r) (ComplexShape.up ℤ)

private def extAdj : scalarExtension q ⊣ (res q) :=
  (totalDerivedExtensionScalars.{u,u,0} q).adjunction

private def delta (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    (scalarExtension q).obj (Q.obj P) ⟶ Q.obj ((Ec q).obj P) :=
  (totalDerivedExtensionScalars.{u,u,0} q).comparison.app P

section Units

private theorem unit_delta (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    (extAdj q).unit.app (Q.obj P) ≫ (res q).map (delta q P) =
      Q.map ((adj q).unit.app P) ≫ (fac q).inv.app _ :=
  let D := totalDerivedExtensionScalars.{u,u,0} q
  @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ q _ _
    D.functor D.comparison D.isLeftDerived P

private theorem merge_unit (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    (extAdj q).unit.app (Q.obj P) ≫ (res q).map (delta q P) ≫
        restrictStep q s ((extAdj s).unit.app (Q.obj ((Ec q).obj P)) ≫
          (res s).map (delta s ((Ec q).obj P))) =
      (extAdj (s.comp q)).unit.app (Q.obj P) ≫ (res (s.comp q)).map (delta (s.comp q) P) ≫
        (res (s.comp q)).map (Q.map ((NatIso.mapHomologicalComplex
          (ModuleCat.extendScalarsComp q s) (.up ℤ)).hom.app P)) := by
  let Y := (Ec s).obj ((Ec q).obj P)
  let α := (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp q s) (.up ℤ)).hom.app P
  have h : (adj (s.comp q)).unit.app P ≫ (Uc (s.comp q)).map α =
      (adj q).unit.app P ≫ (Uc q).map ((adj s).unit.app ((Ec q).obj P)) := by
    ext i : 1
    exact ModuleCat.homEquiv_extendScalarsComp q s (P.X i)
  have e : (derivedRestrictScalarsCompIso.{u,0} q s).hom.app (Q.obj Y) =
      (res q).map ((fac s).hom.app Y) ≫ (fac q).hom.app ((Uc s).obj Y) ≫
        (fac (s.comp q)).inv.app Y := by
    have he : (Functor.mapHomologicalComplexCompIso (ModuleCat.restrictScalarsComp.{u} q s).symm
        (ComplexShape.up ℤ)).hom.app Y = 𝟙 ((Uc q).obj ((Uc s).obj Y)) := by
      ext n : 1
      rfl
    simp [derivedRestrictScalarsCompIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    erw [he, Q.map_id, Category.id_comp]
  erw [← Category.assoc, unit_delta, unit_delta s, ← Category.assoc _ _ ((res (s.comp q)).map _),
    unit_delta, restrictStep, e, (res q).map_comp, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc (res q) ((fac s).inv.app Y), Iso.inv_hom_id_app, (res q).map_id,
    Category.id_comp, (fac q).hom.naturality_assoc, Iso.inv_hom_id_app_assoc, Category.assoc,
    ← (fac (s.comp q)).inv.naturality α]
  dsimp only [Functor.comp_map]
  erw [← Q.map_comp_assoc, ← Q.map_comp_assoc, h]
  rfl

private theorem delta_step (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    extensionStep q s (Q.obj P) ≫ (res s).map (delta (s.comp q) P ≫
      Q.map ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp q s) (.up ℤ)).hom.app P)) =
    delta q P ≫ (extAdj s).unit.app (Q.obj ((Ec q).obj P)) ≫
      (res s).map (delta s ((Ec q).obj P)) := by
  let e := (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp q s) (.up ℤ)).app P
  have h : (scalarExtension s).map (delta q P) ≫ delta s ((Ec q).obj P) ≫ Q.map e.inv =
      (totalDerivedExtensionScalarsComp.{u,0} q s).hom.app (Q.obj P) ≫ delta (s.comp q) P :=
    totalDerivedExtensionScalarsComp_comparison.{u,0} q s P
  have hc : (totalDerivedExtensionScalarsComp.{u,0} q s).hom.app (Q.obj P) ≫
      delta (s.comp q) P ≫ Q.map e.hom =
      (scalarExtension s).map (delta q P) ≫ delta s ((Ec q).obj P) := by
    erw [← Category.assoc, ← h, Category.assoc, Category.assoc, ← Q.map_comp, Iso.inv_hom_id,
      Q.map_id, Category.comp_id]
    rfl
  erw [extensionStep, Category.assoc, ← Functor.map_comp, hc, (res s).map_comp,
    (extAdj s).unit_naturality_assoc]

private theorem unit_flat (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (hp : CochainComplex.KFlat.{u,u} P) :
    (extAdj q).unit.app (Q.obj P) ≫ restrictStep q s (extensionStep q s (Q.obj P)) =
      (extAdj (s.comp q)).unit.app (Q.obj P) := by
  let e := (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp q s) (.up ℤ)).app P
  let d := delta (s.comp q) P ≫ Q.map e.hom
  have : IsIso (delta (s.comp q) P) :=
    (totalDerivedExtensionScalars.{u,u,0} (s.comp q)).comparison_isIso_of_kFlat P hp
  have h := restrictStep_comm q s _ _ _ d (delta_step q s P)
  apply (cancel_mono ((res (s.comp q)).map d)).mp
  rw [Category.assoc, h, show d = _ from rfl, (res (s.comp q)).map_comp]
  exact merge_unit q s P

private theorem unit_step (X : DerivedCategory (ModuleCat.{u} A)) :
    (extAdj q).unit.app X ≫ restrictStep q s (extensionStep q s X) =
      (extAdj (s.comp q)).unit.app X := by
  obtain ⟨P, t, hp, _, ht, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u,u} (Q.objPreimage X)
  let i := asIso (Q.map t) ≪≫ Q.objObjPreimageIso X
  have h := restrictStep_comm q s _ _ _ _ (extensionStep_comm q q s (Q.obj P) X
    ((scalarExtension q).map i.hom) ((scalarExtension (s.comp q)).map i.hom)
    ((totalDerivedExtensionScalarsComp.{u,0} q s).hom.naturality i.hom))
  apply (cancel_epi i.hom).mp
  erw [← (extAdj q).unit_naturality_assoc, ← h, ← Category.assoc, unit_flat q s P hp,
    (extAdj (s.comp q)).unit_naturality]

end Units

/-- An equality of semilinear maps out of the original complex gives a
square for the canonical direct transition after taking adjoints. -/
public theorem extensionStep_of_adjoints
    {X : DerivedCategory (ModuleCat.{u} A)} {Y : DerivedCategory (ModuleCat.{u} R)}
    {Z : DerivedCategory (ModuleCat.{u} S)}
    (a : X ⟶ (res q).obj Y) (b : X ⟶ (res (s.comp q)).obj Z) (g : Y ⟶ (res s).obj Z)
    (h : a ≫ restrictStep q s g = b) :
    extensionStep q s X ≫ (res s).map
        (((totalDerivedExtensionScalars.{u,u,0} (s.comp q)).adjunction.homEquiv _ _).symm b) =
      ((totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _).symm a ≫ g := by
  let j := ((extAdj (s.comp q)).homEquiv _ _).symm b
  let i := ((extAdj q).homEquiv _ _).symm a
  have hj : (extAdj (s.comp q)).unit.app X ≫ (res (s.comp q)).map j = b :=
    ((extAdj (s.comp q)).homEquiv _ _).apply_symm_apply b
  have hi : (extAdj q).unit.app X ≫ (res q).map i = a :=
    ((extAdj q).homEquiv _ _).apply_symm_apply a
  change _ ≫ (res s).map j = i ≫ g
  apply ((extAdj q).homEquiv _ _).injective
  apply (cancel_mono ((derivedRestrictScalarsCompIso.{u,0} q s).hom.app Z)).mp
  let c := (derivedRestrictScalarsCompIso.{u,0} q s).hom
  erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    (res q).map_comp (extensionStep q s X), (res q).map_comp i g,
    Category.assoc, Category.assoc, c.naturality j,
    Category.assoc _ _ (c.app Z), Category.assoc ((res q).map i),
    ← Category.assoc _ ((res q).map i), hi]
  have h' := congrArg (· ≫ (res (s.comp q)).map j) (unit_step q s X)
  rw [Category.assoc, restrictStep, Category.assoc] at h'
  exact h'.trans (hj.trans h.symm)

end Masullo.ADIV.PrimeComparison.CrystallineTower
