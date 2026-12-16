module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Derived

/-!
Refine linearity on complexes along a surjective scalar map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

section
variable {D R S : Type u} [CommRing D] [CommRing R] [CommRing S]
  (a : D →+* R) (b : D →+* S) (r : R →+* S)

local notation:max "res" c:arg => ModuleCat.restrictScalars c
local notation:max "on" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)

private def refineHom (ha : Function.Surjective a) (hb : b = r.comp a)
    {X : ModuleCat.{u+1} R} {Y : ModuleCat.{u+1} S}
    (m : (res a).obj X ⟶ (res b).obj Y) : X ⟶ (res r).obj Y :=
  ModuleCat.homMk ((ab D).map m) fun t => by
    obtain ⟨d, rfl⟩ := ha t
    subst b
    exact AddCommGrpCat.ext fun x => (m.hom.map_smul d x).symm

/-- Lift a map of complexes through a surjective change of scalars. -/
def refineComplex (ha : Function.Surjective a) (hb : b = r.comp a)
    {X : CochainComplex (ModuleCat.{u+1} R) ℤ} {Y : CochainComplex (ModuleCat.{u+1} S) ℤ}
    (m : (on (res a)).obj X ⟶ (on (res b)).obj Y) : X ⟶ (on (res r)).obj Y where
  f i := refineHom a b r ha hb (m.f i)
  comm' i k _ := (ab R).map_injective ((ab D).congr_map (m.comm i k))

/-- The coefficient-composition identification on the lower complex. -/
def collapse (hb : b = r.comp a) (Y : CochainComplex (ModuleCat.{u+1} S) ℤ) :
    (on (res a)).obj ((on (res r)).obj Y) ≅ (on (res b)).obj Y :=
  (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' a r b hb) (.up ℤ)).symm.app Y

/-- Restricting the lift recovers the given linear map on the nose. -/
theorem refineComplex_comp (ha : Function.Surjective a) (hb : b = r.comp a)
    {X : CochainComplex (ModuleCat.{u+1} R) ℤ} {Y : CochainComplex (ModuleCat.{u+1} S) ℤ}
    (m : (on (res a)).obj X ⟶ (on (res b)).obj Y) :
    (on (res a)).map (refineComplex a b r ha hb m) ≫ (collapse a b r hb Y).hom = m := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable {C : Type*} [Category* C] [Preadditive C]
  (G : C ⥤ ModuleCat.{u+1} R) (J : C ⥤ ModuleCat.{u+1} S)
  [G.Additive] [J.Additive] (K : CochainComplex C ℤ)

/-- Raise the scalar ring on sections of a complex. -/
def raiseSections (ha : Function.Surjective a) (hb : b = r.comp a)
    (m : (on (G ⋙ res a)).obj K ⟶ (on (J ⋙ res b)).obj K) :
    (on G).obj K ⟶ (on (res r)).obj ((on J).obj K) :=
  refineComplex a b r ha hb (X := (on G).obj K) (Y := (on J).obj K) m

/-- Return to the original scalar ring on both sides. -/
def lowerSections (hb : b = r.comp a)
    (m : (on G).obj K ⟶ (on (res r)).obj ((on J).obj K)) :
    (on (G ⋙ res a)).obj K ⟶ (on (J ⋙ res b)).obj K :=
  (on (res a)).map m ≫ (collapse a b r hb ((on J).obj K)).hom

/-- The chain map is unchanged by the two operations. -/
theorem lower_raise (ha : Function.Surjective a) (hb : b = r.comp a)
    (m : (on (G ⋙ res a)).obj K ⟶ (on (J ⋙ res b)).obj K) :
    lowerSections a b r G J K hb (raiseSections a b r G J K ha hb m) = m :=
  refineComplex_comp a b r ha hb (X := (on G).obj K) (Y := (on J).obj K) m

/-- The lift agrees with the given map on individual sections. -/
theorem raiseSections_apply (ha : Function.Surjective a) (hb : b = r.comp a)
    (m : (on (G ⋙ res a)).obj K ⟶ (on (J ⋙ res b)).obj K) (q : ℤ)
    (x : G.obj (K.X q)) :
    ((raiseSections a b r G J K ha hb m).f q).hom x = (m.f q).hom x := by rfl

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
