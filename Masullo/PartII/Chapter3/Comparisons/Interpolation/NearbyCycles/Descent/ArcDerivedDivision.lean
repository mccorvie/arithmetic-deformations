module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHomologyDivision
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRegular

/-! Complete II.3.8.4.1. Division on H⁰ for the derived arc comparison. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits HomologicalComplex Opposite

private theorem evaluate {A : Type*} [Category* A] [Abelian A]
    (E : A ⥤ AddCommGrpCat.{u}) [E.Additive] [E.PreservesHomology]
    {X Y : ShortComplex A} (f : X ⟶ Y) {m : ℕ}
    (h : ReflectsDivision m (E.map (ShortComplex.homologyMap f))) :
    ReflectsDivision m (ShortComplex.homologyMap (E.mapShortComplex.map f)) :=
  change_model (X.mapHomologyIso E) (ShortComplex.mapHomologyIso_hom_naturality f E) h

variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- If an integral H⁰ class becomes divisible after recovery, it was
divisible already at the original affine. -/
public theorem reflects (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (m : ℕ)
    (R : CommRingCat.{u}) :
    ReflectsDivision m (homologyMap ((ArcResolution.recovery t).app R) 0) := by
  let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj (op (op R))
  let f := (shortComplexFunctor _ _ 0).map (ArcResolution.unit t)
  exact evaluate E f (on_presheaves t ht m R)

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation "N" => ComplexShape.embeddingUpNat
local notation "H" => DerivedCategory.homologyFunctor AddCommGrpCat 0

/-- The same assertion in the model used by the coefficient triangle. -/
public theorem derived (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (m : ℕ)
    (R : CommRingCat.{u}) :
    ReflectsDivision m ((H).map (Q.map (extendMap ((ArcResolution.recovery t).app R) N))) := by
  let f := (ArcResolution.recovery t).app R
  have h : ReflectsDivision m (homologyMap (extendMap f N) 0) := by
    let e := ((Generic.cochains p).obj R).extendHomologyIso N (ComplexShape.embeddingUpNat_f 0)
    exact change_model e (extendHomologyIso_hom_naturality f N (ComplexShape.embeddingUpNat_f 0))
      (reflects t ht m R)
  exact change_model ((homologyFunctorFactors _ 0).app _)
    ((homologyFunctorFactors _ 0).hom.naturality (extendMap f N)) h


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
