module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltGluing

/-! Complete II.3.8.4.1. The ordinary sheaf condition from a ring-theoretic
descent statement in characteristic p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}
local notation "L" => Sharp.tilt p B e

open LiftConstants
local notation "J" => testTopology p B
local notation "N" => laurentDiagram p B e ⋙ residueGroups p

/-- Effective descent after inversion on perfect rings complete at one
parameter. Both rings can have torsion at that parameter. -/
@[expose] public def LaurentDescent (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    [PerfectRing R p] [PerfectRing S p] (d : R) (f : R →+* S),
    IsAdicComplete (Ideal.span {d}) R → IsAdicComplete (Ideal.span {f d}) S →
    ArcUntilt.Covers d f → Effective p d f

private theorem complete (he : P.ideal = Ideal.span {e}) (X : 𝒯) :
    IsAdicComplete (Ideal.span {parameter P e X}) (ModP X.obj.ring p.val) := by
  let := X.obj.point.delta
  have heq := equation X.obj he
  have h := PrismTilt.reduction_complete X.obj.point.prism ⟨_, heq⟩
    (DeltaRing.isPerfect_iff.mp X.property)
  rw [heq, Ideal.map_span, Set.image_singleton] at h
  exact h

private theorem char (p : ℕ) [hp : Fact p.Prime] (U : Type u) [CommRing U]
    [Nontrivial (ModP U p)] : CharP (ModP U p) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : U)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- Valuation lifting and test-pair comparison leave only the pure
characteristic-p descent assertion for the ordinary sheaf condition. -/
public theorem of_descent (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (descent : LaurentDescent.{u} p.val) : Presheaf.IsSheaf J N := by
  apply sheaf P he hp
  intro X Y f hf _
  let := X.obj.point.delta
  let := Y.obj.point.delta
  let g := restrict P f
  rcases subsingleton_or_nontrivial (ModP Y.obj.ring p.val) with ht | ht
  · exact fun _ _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩
  have hx : Nontrivial (ModP X.obj.ring p.val) := g.domain_nontrivial
  have cx := char p.val X.obj.ring
  have cy := char p.val Y.obj.ring
  have tx := PrismTilt.perfect (DeltaRing.isPerfect_iff.mp X.property)
  have ty := PrismTilt.perfect (DeltaRing.isPerfect_iff.mp Y.property)
  refine descent _ _ (parameter P e X) (restrict P f) (complete P he X) ?_
    (ArcUntilt.marked he f hf)
  rw [restrict_parameter]
  exact complete P he Y


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
