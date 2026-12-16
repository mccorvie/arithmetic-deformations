module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSheaf
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRestriction

/-! Complete II.3.8.4.1. Degree zero of the generic complex on the
perfected Čech terms, functorially over the whole indexing category. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti CategoryTheory Coherent Reflection AlgebraicGeometry AlgebraicTopology PrimeComparison
universe u

local notation "H₀" => HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) 0

/-- Zeroth cohomology for the prescribed big-site model with any
constant additive coefficients and any one injective resolution. -/
public def zero (L : Type (u+1)) [AddCommGroup L]
    (I : InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of L))) :
    (opOp CommRingCat.{u} ⋙ Scheme.Spec.op ⋙ Big.evaluate I.cocomplex ⋙ H₀) ≅ functions L :=
  Functor.isoWhiskerLeft (opOp CommRingCat.{u} ⋙ Scheme.Spec.op)
    ((Big.valueZeroIso I).symm ≪≫ Big.constantIso L)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- This is an isomorphism of diagrams, including all refinements, from
zeroth cohomology on the completed generic fibres to constants on the tilt. -/
public def tiltedZero (he : H = Ideal.span {e}) (L : Type (u+1)) [CommRing L]
    (I : InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of L))) :
    (untilt p R ⋙ opOp _ ⋙ Scheme.Spec.op ⋙ Big.evaluate I.cocomplex ⋙ H₀) ≅
      tilt p R e ⋙ functions L :=
  Functor.isoWhiskerLeft (untilt p R) (zero L I) ≪≫ (onTests he L).symm

/-- Apply the calculation to the exact integral input used by Generic.edge. -/
public def integralZero (he : H = Ideal.span {e}) :
    (Generic.onTests p R ⋙ H₀) ≅ tilt p R e ⋙ functions (ULift.{u+1} (ZMod 0)) :=
  tiltedZero he _ Generic.integers

/-- Derived sections of the tilted constant presheaf compute the alternating
cochains on degree zero of the generic Čech terms. This is the row of
cohomology groups, without a degeneration assertion for the total complex. -/
public def sectionRow (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    sections he D (tilt p R e ⋙ functions (ULift.{u+1} (ZMod 0))) ≅
      (alternatingCofaceMapComplex _).obj (Generic.diagram he D ⋙ H₀) :=
  calculate he D _ ≪≫ (alternatingCofaceMapComplex _).mapIso
    (Functor.isoWhiskerLeft (Generic.terms he D) (integralZero he).symm)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
