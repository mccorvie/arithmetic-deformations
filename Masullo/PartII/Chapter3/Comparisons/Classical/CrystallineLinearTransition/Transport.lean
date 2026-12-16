module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons

/-!
Change of ring in the finite comparison. We keep both successive
restrictions, first along Γ of Spec and then along the quotient.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section

variable {D Q Q' R R' : Type u} [CommRing D] [CommRing Q] [CommRing Q']
  [CommRing R] [CommRing R']
local notation:max "res" f:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars f)

private def restrictionIso (f : D →+* Q) (a : Q →+* R) (b : D →+* R) (h : b = a.comp f) :
    (ModuleCat.restrictScalars.{u+1} b).mapDerivedCategory ≅ res a ⋙ res f :=
  Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    (ModuleCat.restrictScalarsComp' f a b h) ≪≫
      (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars a)
        (ModuleCat.restrictScalars f)).symm

/-- Regard a linear derived object on a finite base as an object over D. -/
@[expose] def overBase (q : D →+* Q) (a : Q →+* R) :
    Plus (ModuleCat.{u+1} R) ⥤ DerivedCategory (ModuleCat.{u+1} D) :=
  Plus.ι ⋙ res a ⋙ res q

variable (q : D →+* Q) (a : Q →+* R) (q' : D →+* Q') (a' : Q' →+* R') (r : R →+* R')

/-- Natural identification of the two scalar restrictions at adjacent levels. -/
def overBaseIso (hr : a'.comp q' = r.comp (a.comp q)) :
    (ModuleCat.restrictScalars r).mapDerivedCategoryPlus ⋙ overBase q a ≅ overBase q' a' :=
  Functor.isoWhiskerLeft Plus.ι
    (Functor.isoWhiskerLeft (res r) (restrictionIso q a _ rfl).symm ≪≫
      (restrictionIso (a.comp q) r _ hr).symm ≪≫ restrictionIso q' a' _ rfl)

/-- Transport a semilinear transition on derived sections back to the base. -/
@[expose] def overBaseMap (hr : a'.comp q' = r.comp (a.comp q)) {X : Plus (ModuleCat.{u+1} R)} {Y : Plus (ModuleCat.{u+1} R')}
    (f : X ⟶ (ModuleCat.restrictScalars r).mapDerivedCategoryPlus.obj Y) :
    (overBase q a).obj X ⟶ (overBase q' a').obj Y :=
  (overBase q a).map f ≫ (overBaseIso q a q' a' r hr).hom.app Y

/-- Composition with a map at the lower level, keeping all module structures. -/
theorem overBaseMap_comp (hr : a'.comp q' = r.comp (a.comp q)) {X : Plus (ModuleCat.{u+1} R)} {Y Z : Plus (ModuleCat.{u+1} R')}
    (f : X ⟶ (ModuleCat.restrictScalars r).mapDerivedCategoryPlus.obj Y) (g : Y ⟶ Z) :
    overBaseMap q a q' a' r hr (f ≫ (ModuleCat.restrictScalars r).mapDerivedCategoryPlus.map g) =
      overBaseMap q a q' a' r hr f ≫ (overBase q' a').map g := by
  rw [overBaseMap, overBaseMap, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((overBaseIso q a q' a' r hr).hom.naturality g)

/-- The natural comparison intertwines the transition between two quotient
levels with the direct restriction-of-scalars transition. -/
theorem overBaseIso_factors (b : D →+* R) (b' : D →+* R')
    (h : b = a.comp q) (h' : b' = a'.comp q') (he : b' = r.comp b)
    (hr : a'.comp q' = r.comp (a.comp q)) (X : Plus (ModuleCat.{u+1} R')) :
    (scalarRestrictionIso q a b h).hom.app ((res r).obj (Plus.ι.obj X)) ≫
        (overBaseIso q a q' a' r hr).hom.app X =
      (scalarRestrictionIso b r b' he).inv.app (Plus.ι.obj X) ≫
        (scalarRestrictionIso q' a' b' h').hom.app (Plus.ι.obj X) := by
  subst b b'
  change (restrictionIso q a _ rfl).hom.app _ ≫
    (restrictionIso q a _ rfl).inv.app _ ≫ _ ≫ _ = _
  rw [Iso.hom_inv_id_app_assoc]
  rfl

end

section

open Stacks.DerivedCategoryComparisons
variable {D R S : Type u} [CommRing D] [CommRing R] [CommRing S]
  (a : D →+* R) (b : D →+* S) (r : R →+* S) (h : b = r.comp a)
local notation:max "rs" c:arg => ModuleCat.restrictScalars c
local notation:max "on" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)
local notation:max "df" c:arg => Functor.mapDerivedCategory (rs c)
local notation:max "fac" c:arg => Functor.mapDerivedCategoryFactors (rs c)

/-- Restriction of scalars at a localized complex agrees with composition
on the terms of that complex. -/
theorem scalarRestrictionIso_inv_Q (Y : CochainComplex (ModuleCat.{u+1} S) ℤ) :
    (scalarRestrictionIso a r b h).inv.app (DerivedCategory.Q.obj Y) =
      (df a).map ((fac r).hom.app Y) ≫
        (fac a).hom.app ((on (rs r)).obj Y) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' a r b h)
            (ComplexShape.up ℤ)).inv.app Y) ≫ (fac b).inv.app Y := by
  simp only [scalarRestrictionIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, mapDerivedCategoryIsoOfNatIso_inv_app_Q,
    mapHomologicalComplexCompIso_refl_hom_app,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [DerivedCategory.Q.map_id, Category.id_comp]

local notation "c" => scalarRestrictionIso a r b h
local notation "Q" => DerivedCategory.Q

/-- A higher-linear chain map followed by a comparison on the lower level
can be restricted to the original base either before or after localization. -/
theorem restrict_semilinear
    {X : CochainComplex (ModuleCat.{u+1} R) ℤ} {Y : CochainComplex (ModuleCat.{u+1} S) ℤ}
    (m : X ⟶ (on (rs r)).obj Y) {Z : DerivedCategory (ModuleCat.{u+1} S)}
    (g : (Q).obj Y ⟶ Z) :
    (Q).map ((on (rs a)).map m ≫
        (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' a r b h)
          (ComplexShape.up ℤ)).inv.app Y) ≫ (fac b).inv.app Y ≫ (df b).map g =
      (fac a).inv.app X ≫
        (df a).map ((Q).map m ≫ (fac r).inv.app Y ≫ (df r).map g) ≫
          (c).inv.app Z := by
  have hg := (c).inv.naturality g
  have hm := (fac a).inv.naturality m
  dsimp only [Functor.comp_map] at hg hm
  erw [(Q).map_comp, (df a).map_comp, (df a).map_comp, Category.assoc, Category.assoc,
    Category.assoc, hg, scalarRestrictionIso_inv_Q]
  simp only [Category.assoc]
  erw [← Category.assoc ((df a).map ((fac r).inv.app _)), ← (df a).map_comp,
    Iso.inv_hom_id_app, (df a).map_id, Category.id_comp,
    ← Category.assoc ((fac a).inv.app _), ← hm, Category.assoc, Iso.inv_hom_id_app_assoc]

end

section

variable {D Q Q' R S : Type u} [CommRing D] [CommRing Q] [CommRing Q']
  [CommRing R] [CommRing S] (q : D →+* Q) (a : Q →+* R) (q' : D →+* Q') (a' : Q' →+* S)
  (r : R →+* S) (b : D →+* R) (b' : D →+* S)
local notation:max "rs" c:arg => ModuleCat.restrictScalars c
local notation:max "on" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)
local notation:max "df" c:arg => Functor.mapDerivedCategory (rs c)
local notation:max "fac" c:arg => Functor.mapDerivedCategoryFactors (rs c)
local notation "L" => DerivedCategory.Q

/-- Transport a linear equality between localized sections to the two
successive scalar restrictions used for the quotient tower. -/
theorem overBase_resolution (h : b = a.comp q) (h' : b' = a'.comp q') (he : b' = r.comp b)
    (hr : a'.comp q' = r.comp (a.comp q))
    {X : CochainComplex (ModuleCat.{u+1} R) ℤ} {Y : CochainComplex (ModuleCat.{u+1} S) ℤ}
    {A : Plus (ModuleCat.{u+1} R)} {B : Plus (ModuleCat.{u+1} S)}
    (m : X ⟶ (on (rs r)).obj Y) (f : (L).obj X ⟶ Plus.ι.obj A)
    (g : (L).obj Y ⟶ Plus.ι.obj B) (i : A ⟶ (rs r).mapDerivedCategoryPlus.obj B)
    (eq : f ≫ Plus.ι.map i = (L).map m ≫ (fac r).inv.app Y ≫ (df r).map g) :
    (L).map ((on (rs b)).map m ≫
        (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' b r b' he)
          (ComplexShape.up ℤ)).inv.app Y) ≫ (fac b').inv.app Y ≫ (df b').map g ≫
            (scalarRestrictionIso q' a' b' h').hom.app (Plus.ι.obj B) =
      ((fac b).inv.app X ≫ (df b).map f ≫ (scalarRestrictionIso q a b h).hom.app (Plus.ι.obj A)) ≫
        overBaseMap q a q' a' r hr i := by
  have e := (scalarRestrictionIso q a b h).hom.naturality (Plus.ι.map i)
  have t := restrict_semilinear b b' r he m g
  erw [← eq, (df b).map_comp] at t
  have u := congrArg (· ≫ (scalarRestrictionIso q' a' b' h').hom.app (Plus.ι.obj B)) t
  simp only [Category.assoc] at u
  erw [u, overBaseMap, Category.assoc ((fac b).inv.app X), Category.assoc ((df b).map f)]
  erw [← Category.assoc ((scalarRestrictionIso q a b h).hom.app _), ← e,
    Category.assoc ((df b).map (Plus.ι.map i)), overBaseIso_factors q a q' a' r b b' h h' he hr B]
  rfl

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
