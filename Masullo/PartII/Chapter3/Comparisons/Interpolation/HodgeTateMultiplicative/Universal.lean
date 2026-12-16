module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Special
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-! The special-fibre morphism in Complete II.3.8.3.1. -/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

private theorem universal_of_prime_power {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Nat.Primes) (hp : (p.val : S) = 0)
    (hker : RingHom.ker f ≤ nilradical R)
    (hpow : ∀ x : S, x ^ p.val ∈ f.range) :
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom f)) := by
  apply (universalHomeomorphism_iff_integral_universallyInjective_surjective _).mpr
  have hi : f.IsIntegral := by
    let : Algebra R S := f.toAlgebra
    intro x
    obtain ⟨a, ha⟩ := hpow x
    apply IsIntegral.of_pow p.property.pos
    rw [← ha]
    exact isIntegral_algebraMap
  refine ⟨IsIntegralHom.SpecMap_iff.mpr hi, ?_, ?_⟩
  · apply ((tfae_universallyInjective _).out 2 1).mp
    intro K _ x y hxy
    obtain ⟨a, rfl⟩ := Spec.map_surjective x
    obtain ⟨b, rfl⟩ := Spec.map_surjective y
    have h : a.hom.comp f = b.hom.comp f :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective (by
        simpa only [← Spec.map_comp] using hxy))
    have : Fact p.val.Prime := ⟨p.property⟩
    have : CharP K p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr (by
      rw [← map_natCast a.hom, hp, map_zero])
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext z
    apply frobenius_inj K p.val
    obtain ⟨r, hr⟩ := hpow z
    change a.hom z ^ p.val = b.hom z ^ p.val
    rw [← map_pow, ← map_pow, ← hr]
    exact congrArg (fun g : R →+* K => g r) h
  · exact ⟨(PrimeSpectrum.isHomeomorph_comap f
      (fun x => ⟨p.val, p.property.pos, hpow x⟩) hker).surjective⟩

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local notation "R" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J

/-- Adams base change on special fibres is a universal homeomorphism.
Neither injectivity of the Adams map nor perfectness is assumed. -/
public theorem specialAdams_universal (N : Normalization G) :
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (specialAdams G p))) := by
  apply universal_of_prime_power _ p _ (specialAdams_ker G p N) (specialAdams_pow G p N)
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p.val : C)})),
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _


local notation "k₀" => R ⧸ Ideal.span {(p.val : R)}
local notation "k₁" => C ⧸ Ideal.span {(p.val : C)}

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The closed characteristic p fibre of the original scheme. -/
public def closedFibre : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p.val : R)}))))

/-- The map from this closed fibre to the residue base. -/
public def fibreStructure : closedFibre p f ⟶ Spec (CommRingCat.of k₀) :=
  pullback.snd _ _

/-- The special fibre of the completed Adams pullback, as an iterated base change. -/
public def adamsFibre : Scheme.{u} :=
  pullback (fibreStructure p f) (Spec.map (CommRingCat.ofHom (specialAdams G p)))

/-- Projection to the untwisted fibre. -/
public def fibreProjection : adamsFibre p f ⟶ closedFibre p f :=
  pullback.fst _ _

/-- This morphism is universally a homeomorphism, even for nonreduced fibres. -/
public theorem fibreProjection_universal (N : Normalization G) :
    UniversalHomeomorphism (fibreProjection p f) := by
  exact ⟨MorphismProperty.pullback_fst (fibreStructure p f) _
    (specialAdams_universal p N).universally_isHomeomorph⟩

/-- The natural morphism from the Adams special fibre to the original scheme. -/
public def fibreToScheme : adamsFibre p f ⟶ X :=
  fibreProjection p f ≫
    pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p.val : R)}))))


/-- Structure map of the special fibre to the special fibre of the
completed Cartier quotient. -/
public def adamsStructure : adamsFibre p f ⟶ Spec (CommRingCat.of k₁) :=
  pullback.snd _ _

/-- The iterated pullback is the actual base change along σ followed
by reduction modulo p. -/
public theorem adamsFibre_isPullback :
    IsPullback (fibreToScheme p f) (adamsStructure p f) f
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p.val : C)}))) ≫
        Spec.map (CommRingCat.ofHom (completedResidue G p))) := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p.val : R)})))
  let s := Spec.map (CommRingCat.ofHom (specialAdams G p))
  have e : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p.val : C)}))) ≫
      Spec.map (CommRingCat.ofHom (completedResidue G p)) = s ≫ i := by
    unfold s i
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    change Ideal.Quotient.mk _ (completedResidue G p a) = specialAdams G p (Ideal.Quotient.mk _ a)
    rw [specialAdams, Ideal.quotientMap_mk]
  rw [e]
  exact (IsPullback.of_hasPullback (fibreStructure p f) s).paste_horiz
    (IsPullback.of_hasPullback f i)

end Masullo.ADIV.PrimeComparison.HodgeTateCup
