module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BasePrecision
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Semilinear maps of large diagrams in integer degrees. -/
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory HomologicalComplex
universe u
variable {C : Type u} [SmallCategory C] {R T : Type u} [CommRing R] [CommRing T]
    (q : R →+* T) {K : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ}
    {L : CochainComplex (C ⥤ ModuleCat.{u} T) ℕ}
local notation:max "W" F:arg => Functor.obj (Functor.whiskeringRight C _ _) F
local notation "E" => ComplexShape.embeddingUpNat
local notation "D" => ModuleCat.restrictScalars q
local notation:max "U" P:arg => ModuleCat.uliftFunctor P

/-- A semilinear comparison of cochain diagrams acts on the extensions
by zero in the larger module universe. -/
@[expose] public def largeStep
    (φ : K ⟶ ((W D).mapHomologicalComplex _).obj L) :
    largeDiagram K ⟶ (W D).mapCochainComplexPlus.obj (largeDiagram L) :=
  let M := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
  ObjectProperty.homMk ((M.mapHomologicalComplex _).map
    (extendMap φ E ≫ (mapHomologicalComplexExtendIso (W D) L E).hom))

/-- The degree formula before the change of module universe. -/
private theorem largeStep_nat (φ : K ⟶ ((W D).mapHomologicalComplex _).obj L) (d : ℕ) :
    (extendMap φ E ≫ (mapHomologicalComplexExtendIso (W D) L E).hom).f (d : ℤ) =
      (K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).hom ≫ φ.f d ≫
        (W D).map (L.extendXIso E (i := d) (i' := (d : ℤ)) rfl).inv :=
  extendMap_mapHomologicalComplexExtendIso_f (W D) L φ E (i := d) (i' := (d : ℤ)) rfl

/-- Formula for the semilinear morphism on the large diagram at a chart. -/
public theorem largeStep_app (φ : K ⟶ ((W D).mapHomologicalComplex _).obj L)
    (d : ℕ) (c : C) :
    ((largeStep q φ).hom.f (d : ℤ)).app c =
      (ModuleCat.uliftFunctor.{u+1,u} R).map
        (((K.extendXIso E (i := d) (i' := (d : ℤ)) rfl).hom).app c ≫
          (φ.f d).app c ≫ (D).map (((L.extendXIso E (i := d) (i' := (d : ℤ)) rfl).inv).app c)) :=
  congrArg (ModuleCat.uliftFunctor.{u+1,u} R).map (NatTrans.congr_app (largeStep_nat q φ d) c)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
