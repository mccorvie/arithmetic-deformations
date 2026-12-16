module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltLiftTriangle

/-! Complete II.3.8.4.1. Universal property of a relative tensor
power after completion, and its interpretation on marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


variable {ι : Type}

/-- A ring with copies of S over R, universal for maps into algebras
complete at the image of d. This is the mapping property needed of
the completed tensor powers. -/
@[expose] public def CompletedPower {R S V : Type u} [CommRing R] [CommRing S] [CommRing V]
    (d : R) (f : R →+* S) (a : R →+* V) (l : ι → S →+* V) : Prop :=
  (∀ i, (l i).comp f = a) ∧
    ∀ (D : Type u) [CommRing D] (b : R →+* D), IsAdicComplete (Ideal.span {b d}) D →
      ∀ t : ι → S →+* D, (∀ i, (t i).comp f = b) →
        ∃! u : V →+* D, u.comp a = b ∧ ∀ i, u.comp (l i) = t i

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

/-- A family of arrows exhibiting a coproduct of copies of Y under
the fixed source X, stated in the orientation of the ring maps. -/
@[expose] public def TestPower {X Y Z : 𝒯} (f : X ⟶ Y) (a : X ⟶ Z) (l : ι → (Y ⟶ Z)) : Prop :=
  (∀ i, f ≫ l i = a) ∧
    ∀ (W : 𝒯) (b : X ⟶ W) (t : ι → (Y ⟶ W)), (∀ i, f ≫ t i = b) →
      ∃! u : Z ⟶ W, a ≫ u = b ∧ ∀ i, l i ≫ u = t i

/-- Every test reduction is a legitimate target for the completed
universal property. -/
public theorem reduction_complete (he : P.ideal = Ideal.span {e}) (X : 𝒯) :
    IsAdicComplete (Ideal.span {parameter P e X}) (ModP X.obj.ring p.val) := by
  let := X.obj.point.delta
  have eq := equation X.obj he
  have h := PrismTilt.reduction_complete X.obj.point.prism ⟨_, eq⟩
    (DeltaRing.isPerfect_iff.mp X.property)
  rw [eq, Ideal.map_span, Set.image_singleton] at h
  exact h

/-- Compatibility of reduction with composition. -/
public theorem restrict_comp {X Y Z : 𝒯} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TiltPair.restrict P (f ≫ g) = (TiltPair.restrict P g).comp (TiltPair.restrict P f) := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [TiltPair.restrict, RingHom.comp_apply, ModP.map_mk]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
