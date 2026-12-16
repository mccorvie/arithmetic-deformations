module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericFunctor
public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Sections

/-! Complete II.3.8.4.1. A simultaneous integral cochain model
of the generic étale complexes, before passing to the derived category. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
open AlgebraicGeometry CategoryTheory Opposite PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard Big.enough
universe u

/-- Resolve the integral coefficients once on the big étale site. -/
public def integers :
    InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod 0)))) :=
  InjectiveResolution.of _

variable (p : ℕ)

/-- Big-site integral cochains, in nonnegative degrees. -/
@[expose] public def cochains :
    CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  Big.punctured p ⋙ opOp _ ⋙ Scheme.Spec.op ⋙ Big.evaluate integers.cocomplex

/-- Extend by zero in negative degrees before derived reduction. -/
@[expose] public def complex :
    CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℤ :=
  cochains p ⋙ ComplexShape.embeddingUpNat.extendFunctor _

/-- On each affine this computes the exact integral input to the comparison. -/
public def integralIso (R : CommRingCat.{u}) :
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    DerivedCategory.Q.obj ((complex p).obj R) ≅
      integralSections (Spec (CommRingCat.of (Localization.Away (p : W)))) := by
  intro W
  change DerivedCategory.Q.obj (((Big.evaluate integers.cocomplex).obj
    (op (Spec ((Big.punctured p).obj R)))).extend ComplexShape.embeddingUpNat) ≅ _
  rw [Big.punctured_obj]
  exact Big.evaluatedValueIso 0 _ integers

/-- The same integral functor computes finite coefficients by derived reduction. -/
@[expose] public def finiteIso (m : ℕ) [NeZero m] (R : CommRingCat.{u}) :
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    (PrimeComparison.FiniteFixed.derivedReduction m).obj
        (DerivedCategory.Q.obj ((complex p).obj R)) ≅
      value (Spec (CommRingCat.of (Localization.Away (p : W)))) m :=
  (PrimeComparison.FiniteFixed.derivedReduction m).mapIso (integralIso p R) ≪≫
    integralReductionIso _ m

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
