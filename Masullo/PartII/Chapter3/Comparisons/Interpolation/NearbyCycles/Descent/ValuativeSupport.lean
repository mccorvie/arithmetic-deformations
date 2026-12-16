module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeBase
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportEtale
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRestriction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativePairCochains

/-! Complete II.3.8.4.1. Torsion étale cochains with support viewed over
an arbitrary base ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSupport
universe u

open CategoryTheory Limits HomologicalComplex ValuativeBase ValuativeUnder ValuativeDetection
variable {B : CommRingCat.{u}} (S : Submonoid B) (m : ℕ)

/-- Étale cochains on affines under the chosen ring. -/
@[expose] public def cochains (B : CommRingCat.{u}) (m : ℕ) :
    Under B ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  Under.forget B ⋙ ArcSupport.etale m

/-- Restriction to the localization. -/
@[expose] public def restriction : cochains B m ⟶ loc S ⋙ cochains B m :=
  Functor.whiskerRight (toLoc S) (cochains B m)

/-- The exact kernel in this resolution computes the fibre of restriction. -/
@[expose] public def supported : Under B ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  kernel (restriction S m)

open AlgebraicGeometry Opposite Generic TorsionTotal
private theorem affine_epi {R T : CommRingCat.{u}} (a : R ⟶ T) [Epi a] :
    Epi ((ArcSupport.etale m).map a) := by
  have hi : Mono (Scheme.Spec.map a.op) := by infer_instance
  apply HomologicalComplex.epi_of_epi_f
  intro n
  let e := eval AddCommGrpCat.{u+1} (.up ℕ) n
  have he : ArcSupport.etale.{u} m ⋙ e =
      opOp _ ⋙ Scheme.Spec.op ⋙ (integers.cocomplex.X n).obj ⋙ torsion m _ := by
    unfold e
    rw [← Big.evaluate_eval]
    rfl
  change Epi ((ArcSupport.etale m ⋙ e).map a)
  rw [he]
  exact ArcRestriction.epi.{_,_,u+1} Scheme.etaleTopology m (integers.cocomplex.X n)
    (Scheme.Spec.map a.op)

/-- The restriction map is surjective in every degree, on every algebra. -/
public theorem epi : Epi (restriction S m) := by
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro R
  have := loc_epi S R
  exact affine_epi m ((toLoc S).app R).right

/-- Cohomology with support inherits v-descent from the uncompleted cochains. -/
public theorem descent (h : DescentAll (ArcSupport.etale.{u} m)) :
    VDescent (supported S m) := by
  have h₁ : VDescent (cochains B m) := ValuativeUnder.forget B h
  have h₂ := ValuativeUnder.base (loc S) (toLoc S) (loc_pushout S) h₁
  have := epi S m
  intro R T a ha
  exact ArcTotalExact.descends_kernel (restriction S m) (Arrow.mk a) (h₁ R T a ha) (h₂ R T a ha)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSupport
