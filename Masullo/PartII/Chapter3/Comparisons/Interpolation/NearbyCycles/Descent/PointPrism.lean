module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResidue
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RelativeCover

/-! Complete II.3.8.4.1. A perfectoid point over R determines a
perfect marked prism. Record the lifting property before taking residues. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable {A : Type u} [CommRing A]

/-- The specialization on a test, evaluated in the chosen point. -/
@[expose] public def evaluate (Y : 𝒫) (w : (perfectResidue p R).obj Y ≃+* A) :
    Y.obj.ring →+* A :=
  w.toRingHom.comp (Ideal.Quotient.mk (H.map (algebraMap T Y.obj.ring)))

/-- A perfect marked test over a point, with unique lifts of ring maps
from perfect δ-rings. Such lifts respect δ automatically. -/
public structure Realizes (ρ : R →+* A) (Y : 𝒫) (w : (perfectResidue p R).obj Y ≃+* A) : Prop where
  mark (r : R) : w (Y.obj.point.mark r) = ρ r
  lift {S : Type u} [CommRing S] [DeltaRing p.val S]
      (hs : Function.Bijective (DeltaRing.frobenius p.val S)) (g : S →+* A) :
    ∃! f : S →+* Y.obj.ring, (evaluate Y w).comp f = g
  delta {S : Type u} [CommRing S] [ds : DeltaRing p.val S]
      (hs : Function.Bijective (DeltaRing.frobenius p.val S)) (f : S →+* Y.obj.ring)
      (s : S) : f (ds.delta s) = Y.obj.point.delta.delta (f s)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
  [Perfectoid.IsIntegralPerfectoid p.val A] [Fact (¬ IsUnit (p.val : A))]

/-- The Ainf prism of an integral perfectoid ring carries a canonical
marking determined by its given R-point. -/
public theorem exists_realization (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (ρ : B →+* A) :
    ∃ (Y : (tests p B).FullSubcategory) (w : (perfectResidue p B).obj Y ≃+* A),
      Realizes ρ Y w := by
  let S := WittVector p.val (PreTilt A p.val)
  let φ := prismLift P hp (ρ.comp (algebraMap (T ⧸ P.ideal) B))
  let : Algebra T S := φ.toRingHom.toAlgebra
  have hi : P.ideal.map (algebraMap T S) = (Prism.ainf p.val A).ideal := φ.map_ideal_eq
  let w := (Ideal.quotEquivOfEq hi).trans (residueEquiv p.val A)
  have hw (x : S) : w (Ideal.Quotient.mk _ x) = WittVector.fontaineTheta A p.val x := by
    dsimp only [w]
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, residueEquiv_mk]
  let X : Test p B := ⟨CommAlgCat.of T S, inferInstanceAs (DeltaRing p.val S),
    Prism.ainf p.val A, Prism.isBounded_ainf, hi.symm, fun t ↦ (φ.map_delta t).symm,
    w.symm.toRingHom.comp ρ, fun t ↦ w.symm_apply_eq.mpr
      ((theta_prismLift P hp _ t).symm.trans (hw (φ t)).symm)⟩
  let Y : (tests p B).FullSubcategory := ⟨X, isPerfect_wittVector⟩
  have hθ : evaluate Y w = WittVector.fontaineTheta A p.val := RingHom.ext hw
  refine ⟨Y, w, fun r ↦ w.apply_symm_apply (ρ r), ?_, ?_⟩
  · intro U _ _ hu g
    rw [hθ]
    exact unique_theta_lift hu g
  · intro U _ _ hu f s
    exact (delta_of_witt hu.2 f).map_delta s

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
