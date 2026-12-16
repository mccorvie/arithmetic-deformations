module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointComparison
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLegs

/-! Complete II.3.8.4.1. The degree-zero perfected mark lifts
maps into every product of cells, including the zero ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

open PrimeComparison Points

/-- Coordinatewise lifting works over an arbitrary product. -/
public theorem product_lifts {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)]
    (f : Arrow CommRingCat.{u}) (h : ∀ i, Nonempty (Lifts f (CommRingCat.of (A i)))) :
    Nonempty (Lifts f (CommRingCat.of (∀ i, A i))) := by
  let s (i : ι) := (h i).some
  let π (i : ι) : CommRingCat.of (∀ j, A j) ⟶ CommRingCat.of (A i) :=
    CommRingCat.ofHom (Pi.evalRingHom A i)
  refine ⟨⟨fun x ↦ CommRingCat.ofHom (RingHom.pi fun i ↦ ((s i).pick (x ≫ π i)).hom),
    fun x ↦ ?_⟩⟩
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ funext fun i ↦ ?_)
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((s i).section_ (x ≫ π i))) r

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}

/-- No choice of a common lift is required as the test varies. -/
public theorem lifting (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (ι : Type u) (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsCell p.val (A i)] :
    Nonempty (Lifts (cover he D) (CommRingCat.of (∀ i, A i))) := by
  apply product_lifts
  intro i
  have h (x : (cover he D).left ⟶ CommRingCat.of (A i)) :
      ∃ y : (cover he D).right ⟶ CommRingCat.of (A i), (cover he D).hom ≫ y = x := by
    obtain ⟨g⟩ := (Points.nerve P he D hp x.hom ⦋0⦌).1
    exact ⟨CommRingCat.ofHom g.val, CommRingCat.hom_ext g.property⟩
  exact ⟨⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec⟩⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
