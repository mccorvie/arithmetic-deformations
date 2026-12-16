module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMarkedComplete

/-! Complete II.3.8.4.1. Exactness of the algebraic complex
for every single arc covering of marked prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T} {X Y : 𝒯}

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action Terms.ring Terms.action

/-- Exactness on the algebraic complex associated to a cover. -/
@[expose] public def Cover.ExactAt {q : ℕ} [Fact q.Prime] (U : TiltCochain.Cover.{u} q)
    (n : ℕ) : Prop :=
  Function.Exact (punctured U.d ((amitsur q n).δ U))
    (punctured U.d (step ((amitsur q n).δ U)))

/-- The completed localized complex attached to an actual generator
of the marked topology is exact in every positive degree. -/
public theorem marked_exact (he : P.ideal = Ideal.span {e}) {U V : 𝒯} (f : U ⟶ V)
    (hf : IsArcAt p.val ((perfectResidue p B).map f).hom) (n : ℕ) :
    (markedCover P he f hf).ExactAt n :=
  amitsur_exact (markedCover P he f hf) (marked_powers P U) (marked_powers P V) n

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
