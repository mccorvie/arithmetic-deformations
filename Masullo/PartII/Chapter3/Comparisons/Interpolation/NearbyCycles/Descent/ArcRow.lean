module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCochains

/-! Complete II.3.8.4.1. Čech descent for an injective arc
sheaf on the perfected residue diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

open PrimeComparison Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
  [HasSheafify (topology.{u} p.val) AddCommGrpCat.{u+1}]

/-- Injective coefficients give an exact augmented cochain complex on
the perfected residue terms. The map in degree zero is the actual
restriction of this sheaf along the degree-zero marking. -/
public theorem row (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (J : Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) [Injective J]
    (f : (CochainComplex.single₀ _).obj (J.obj.obj (op (op (CommRingCat.of R)))) ⟶
      (alternatingCofaceMapComplex _).obj (rings he D ⋙ opOp _ ⋙ J.obj))
    (hf : f.f 0 = J.obj.map ((marks he D).app ⦋0⦌).op.op) : QuasiIso f := by
  let c := cover he D
  let u := Functor.whiskerRight (compare he D) (opOp _ ⋙ J.obj)
  have hu : IsIso u := compare_iso P he D hp J
  apply cochains J (sheafNerve p.val c) (exact_cover P he D hp) (origin J c)
    (sectionsIso J c ≪≫ asIso u) f
  change f.f 0 = (origin J c).hom ≫ _ ≫ (sectionsIso J c).hom.app ⦋0⦌ ≫ u.app ⦋0⦌
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((sectionsIso J c).hom.app ⦋0⦌),
    restrict, hf]
  change _ = J.obj.map _ ≫ J.obj.map ((compare he D).app ⦋0⦌).op.op
  refine (congrArg (fun g ↦ J.obj.map g.op.op) (compare_head he D ⦋0⦌).symm).trans ?_
  exact J.obj.map_comp (c.augmentedCechConerve.hom.app ⦋0⦌).op.op
    ((compare he D).app ⦋0⦌).op.op

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
