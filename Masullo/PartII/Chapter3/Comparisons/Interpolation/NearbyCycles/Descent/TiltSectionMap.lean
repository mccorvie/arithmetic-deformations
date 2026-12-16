module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCoordinateSlots

/-! Complete II.3.8.4.1. Bounded numerators for the actual Laurent
sections of a marked power. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)

variable {e : T}

local notation "L" => Sharp.tilt p B e
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
local notation "C(" d "," X ")" =>
  AdicCompletion (Ideal.map (algebraMap R X) (Ideal.span (singleton d : Set R))) X
local notation "j(" d "," X ")" => algebraMap X C(d,X)

/-- Map from the completed module to the Laurent sections, using
the specified identification after reduction. -/
@[expose] public def sectionMap (e : T) (Z : 𝒯) (d : R)
    (i : ModP Z.obj.ring p.val ≃+* C(d,A)) :
    AdicCompletion (Ideal.span {d}) A →+ (Sharp.tilt p B e).obj Z :=
  (loc P e Z).toAddMonoidHom.comp (coordinates i).toAddMonoidHom

/-- Marked sections are obtained by clearing powers of one element. -/
public theorem section_numerators (Z : 𝒯) (d : R)
    (i : ModP Z.obj.ring p.val ≃+* C(d,A))
    (hi : i (parameter P e Z) = j(d,A) (algebraMap R A d)) :
    Numerators d (loc P e Z (parameter P e Z)) (sectionMap P e Z d i) := by
  have h (m : AdicCompletion (Ideal.span {d}) A) :
      sectionMap P e Z d i m = loc P e Z (coordinates i m) := rfl
  refine ⟨TiltPair.unit P e Z, ?_, ?_, ?_⟩
  · intro n m
    rw [h, h, coordinates_smul i d _ hi, map_mul, map_pow, mul_comm]
  · intro l
    obtain ⟨n, a, ha⟩ := fraction P Z l
    refine ⟨n, (coordinates i).symm a, ?_⟩
    rw [h, AddEquiv.apply_symm_apply, ha]
  · intro m hm
    rw [h, ← map_zero (loc P e Z)] at hm
    obtain ⟨n, hn⟩ := TiltPair.clear P e Z _ _ hm
    refine ⟨n, (coordinates i).injective ?_⟩
    rw [map_zero, coordinates_smul i d _ hi, hn, mul_zero]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
