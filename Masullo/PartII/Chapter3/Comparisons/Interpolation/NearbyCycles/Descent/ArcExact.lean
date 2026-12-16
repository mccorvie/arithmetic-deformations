module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcEvaluation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcProducts
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcQuasiIso

/-! Complete II.3.8.4.1. The ordinary Čech complex of free
abelian sheaves for the perfected cover resolves the affine. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

open PrimeComparison

/-- Apply sheafification to the free abelian presheaves, degree by degree. -/
@[expose] public def sheafNerve (q : ℕ) [HasSheafify (topology.{u} q) AddCommGrpCat.{u+1}]
    (f : Arrow CommRingCat.{u}) :
    SimplicialObject.Augmented (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    (presheafToSheaf (topology q) AddCommGrpCat.{u+1})).obj (free f)

/-- Exactness of the sheaf complex for a map admitting lifts on all
products of cells. -/
public theorem cech (q : ℕ) [Fact q.Prime]
    [HasSheafify (topology.{u} q) AddCommGrpCat.{u+1}]
    (f : Arrow CommRingCat.{u})
    (h : ∀ (ι : Type u) (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsCell q (A i)],
      Nonempty (Lifts f (CommRingCat.of (∀ i, A i)))) :
    QuasiIso (AlternatingFaceMapComplex.ε.app (sheafNerve q f)) := by
  apply (map_iff (presheafToSheaf (topology q) AddCommGrpCat.{u+1}) (free f)).mp
  apply quasiIso_of_products
  intro ι A _ _
  exact evaluated f (h ι A).some

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}

/-- The augmentation to the free abelian sheaf represented by the original
affine is a quasi-isomorphism for the perfected cover. -/
public theorem exact_cover (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    [HasSheafify (topology.{u} p.val) AddCommGrpCat.{u+1}] :
    QuasiIso (AlternatingFaceMapComplex.ε.app (sheafNerve p.val (Points.cover he D))) :=
  cech _ _ (lifting P he D hp)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
