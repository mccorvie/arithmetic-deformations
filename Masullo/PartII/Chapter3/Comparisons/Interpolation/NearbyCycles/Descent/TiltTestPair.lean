module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRealize
import TauCeti.RingTheory.AdicCompletion.Principal

/-! Complete II.3.8.4.1. Testing pairs of maps in the tilt using actual
parallel maps of marked prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
local notation "M" => perfectMarking p B

variable {e : T} {W : Type u} [CommRing W] [CharP W p.val] [PerfectRing W p.val]
    [Nontrivial W]

/-- A pair of specializations of the target to a perfect algebra complete
at the image of the equation, agreeing on the source, factors through a
pair of arrows to a single perfect marked test. -/
public theorem pair (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y : 𝒯} (f : X ⟶ Y) (a b : Y.obj.ring →+* W)
    (h : a.comp f.hom.val.hom.toRingHom = b.comp f.hom.val.hom.toRingHom)
    [IsAdicComplete (Ideal.span {a (algebraMap T Y.obj.ring e)}) W] :
    ∃ (Z : 𝒯) (s t : Y ⟶ Z) (π : Z.obj.ring →+* W), f ≫ s = f ≫ t ∧
      π.comp s.hom.val.hom.toRingHom = a ∧ π.comp t.hom.val.hom.toRingHom = b := by
  let := X.obj.point.delta
  let := Y.obj.point.delta
  have hu : ¬ IsUnit (a (algebraMap T Y.obj.ring e)) :=
    IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self _)
  obtain ⟨A, c, hA, hnu, i, g, k, hg, ha, hb⟩ :=
    common Y.obj.point.prism ⟨_, equation Y.obj he⟩ Y.obj.point.ideal_eq
      (DeltaRing.isPerfect_iff.mp X.property) (DeltaRing.isPerfect_iff.mp Y.property)
      f.hom.val.hom.toRingHom (algebraMap T X.obj.ring e) (f.hom.val.hom.commutes e) a b h hu
  have heq : g.comp ((F).map f).hom = k.comp ((F).map f).hom := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hg x
  exact realize P hp f a b i g k heq ha hb


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
