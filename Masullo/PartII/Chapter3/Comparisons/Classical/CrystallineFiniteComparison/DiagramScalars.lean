module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LargeSquare

/-! Restriction of scalars for a semilinear map of diagram complexes. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory HomologicalComplex
universe u
variable {C : Type u} [SmallCategory C]
    {R T D P : Type u} [CommRing R] [CommRing T] [CommRing D] [CommRing P]
    (q : R →+* T) (a : R →+* D) (b : T →+* P) (r : D →+* P)
local notation:max "W" f:arg => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars f)
local notation:max "mc" f:arg => Functor.mapCochainComplexPlus (W f)

/-- The common ring homomorphism identifies the two restrictions
of a diagram along a commutative square of base rings. -/
@[expose] def diagramScalarsIso (h : b.comp q = r.comp a)
    (Y : C ⥤ ModuleCat.{u+1} P) :
    (W a).obj ((W r).obj Y) ≅ (W q).obj ((W b).obj Y) :=
  Functor.isoWhiskerLeft Y ((ModuleCat.restrictScalarsComp' a r _ h).symm ≪≫
    ModuleCat.restrictScalarsComp' q b _ rfl)

variable {X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} D)}
    {Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} P)}

/-- Transport a semilinear diagram map along a commutative square of base rings. -/
@[expose] def diagramScalarsMap (h : b.comp q = r.comp a)
    (f : X ⟶ (mc r).obj Y) :
    (mc a).obj X ⟶ (mc q).obj ((mc b).obj Y) :=
  ObjectProperty.homMk
    { f i := (W a).map (f.hom.f i) ≫ (diagramScalarsIso q a b r h (Y.obj.X i)).hom
      comm' := by
        intro i j _
        refine NatTrans.ext (funext fun c => ?_)
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.hom.comm i j) c) x }

/-- Transport only changes the scalar structures, leaving the map on
underlying sections unchanged. -/
theorem diagramScalarsMap_apply (h : b.comp q = r.comp a)
    (f : X ⟶ (mc r).obj Y) (d : ℤ) (c : C) (x : (X.obj.X d).obj c) :
    (((diagramScalarsMap q a b r h f).hom.f d).app c) x = ((f.hom.f d).app c) x := by rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
