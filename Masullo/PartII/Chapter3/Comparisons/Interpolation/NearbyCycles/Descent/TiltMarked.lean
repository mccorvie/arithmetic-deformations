module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAugmentedExact

/-! Complete II.3.8.4.1. Specialization to the single maps
generating the actual marked topology. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T} {X Y : 𝒯}

/-- The prime vanishes in every reduction, including trivial tests. -/
public theorem prime_zero (X : 𝒯) : (p.val : ModP X.obj.ring p.val) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p.val : X.obj.ring)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- Invertibility of all powers of Frobenius on the reduction of a
perfect marked prism. -/
public theorem marked_powers (X : 𝒯) : Powers p.val (ModP X.obj.ring p.val) := by
  rcases subsingleton_or_nontrivial (ModP X.obj.ring p.val) with h | h
  · exact fun _ ↦ ⟨RingEquiv.refl _, fun _ ↦ Subsingleton.elim _ _⟩
  let := X.obj.point.delta
  let : CharP (ModP X.obj.ring p.val) p.val :=
    (CharP.charP_iff_prime_eq_zero p.property).mpr (prime_zero P X)
  let := PrismTilt.perfect (DeltaRing.isPerfect_iff.mp X.property)
  exact of_perfect _ _


/-- Package a map with valuative lifting in characteristic p. -/
@[expose] public def ofMap {q : ℕ} {A D : Type u} [CommRing A] [CommRing D]
    (d : A) (f : A →+* D) (hp : (q : A) = 0) (h : ArcUntilt.Covers d f) :
    TiltCochain.Cover.{u} q where
  R := A
  S := D
  action := f.toAlgebra
  d := d
  char := hp
  lift := h

/-- The reduction of a single marking-preserving cover is a cover at
the prism parameter in the sense used in the Amitsur calculation. -/
@[expose] public def markedCover (he : P.ideal = Ideal.span {e}) {U V : 𝒯} (f : U ⟶ V)
    (hf : IsArcAt p.val ((perfectResidue p B).map f).hom) : TiltCochain.Cover.{u} p.val :=
  ofMap (parameter P e U) (TiltPair.restrict P f) (prime_zero P U) (ArcUntilt.marked he f hf)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
