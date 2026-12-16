module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointSheaf
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointRestriction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointResult

/-! Complete II.3.8.4.1. Arc sheaves see the ordinary Čech conerve
on the perfected cover and the perfected residue diagram identically. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open CategoryTheory TauCeti PrimeComparison
universe u v w

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}

/-- The affine map defining the ordinary conerve is a single cover. -/
public theorem cover_arc (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    IsArcAt p.val (cover he D).hom.hom :=
  marking_arc P he D hp _

/-- The comparison in every degree is bijective on all cell points. -/
public theorem compare_cells (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (a : SimplexCategory) : CellEquivalence p.val ((compare he D).app a) := by
  intro A _ _
  exact bijective_of_vertices he D a fun ρ ↦ (nerve P he D hp ρ a).2

/-- The cosimplicial map out of the ordinary conerve induces an
isomorphism after applying any sheaf for the single-cover topology. -/
public theorem compare_iso (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {E : Type v} [Category.{w} E] (F : Sheaf (topology.{u} p.val) E) :
    IsIso (Functor.whiskerRight (compare he D) (opOp _ ⋙ F.obj)) := by
  have h (a : SimplexCategory) :
      IsIso ((Functor.whiskerRight (compare he D) (opOp _ ⋙ F.obj)).app a) :=
    (compare_cells P he D hp a).iso F
  exact NatIso.isIso_of_isIso_app _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
