module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointCover
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointNerve

/-! Complete II.3.8.4.1. The perfected residue chart is an arc cover
at p and has the Čech property on integral perfectoid points. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}

/-- On integral perfectoid points the simplicial diagram of residues
is exactly the nerve of its degree-zero term, with nonempty fibres. -/
public theorem nerve (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {A : Type u} [CommRing A] [Perfectoid.IsIntegralPerfectoid p.val A]
    [Fact (¬ IsUnit (p.val : A))] (ρ : R →+* A) (a : SimplexCategory) :
    Nonempty (Fibre ρ ((terms he D).obj a)) ∧ Function.Bijective (toVertices he D ρ a) := by
  obtain ⟨Y, w, h⟩ := exists_realization P hp ρ
  exact ⟨h.nonempty he D hp a, h.bijective he D hp a⟩

/-- Every perfected chart term covers the original affine in the
arc topology at p. This includes empty generic fibres. -/
public theorem marking_arc (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (a : SimplexCategory) :
    IsArcAt p.val ((perfectMarking p R).app ((terms he D).obj a)).hom := by
  apply arc_of_cells
  intro A _ _ ρ
  obtain ⟨g⟩ := (nerve P he D hp ρ a).1
  exact ⟨g.val, g.property⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
