module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMatching
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcEqualizer

/-! Complete II.3.8.4.1. From effective descent of numerators in
characteristic p to the ordinary Laurent sheaf condition. -/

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
local notation "M" => laurentDiagram p B e ⋙ residueGroups p

/-- Every matching numerator comes from the base after multiplication
by a power of the parameter. -/
@[expose] public def Effective (p : ℕ) [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    (d : R) (f : R →+* S) : Prop :=
  ∀ y, Matches p d f y → ∃ (n : ℕ) (x : R), f x = y * f d ^ n

private theorem descend {X Y : 𝒯} (f : X ⟶ Y)
    (z : (L).obj Y) (m : ℕ) (y : ModP Y.obj.ring p.val)
    (hy : z * loc P e Y (parameter P e Y) ^ m = loc P e Y y)
    (n : ℕ) (x : ModP X.obj.ring p.val)
    (hx : restrict P f x = y * restrict P f (parameter P e X) ^ n) :
    ∃ w : (L).obj X, ((L).map f).hom w = z := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp ((unit P e X).pow (m+n))
  let w := loc P e X x * u
  have hw : w * loc P e X (parameter P e X) ^ (m+n) = loc P e X x := by
    rw [show w = loc P e X x * u from rfl, mul_assoc, hu, mul_one]
  have he := congrArg ((L).map f).hom hw
  rw [map_mul, map_pow, loc_natural, restrict_parameter, loc_natural, hx, map_mul (loc P e Y),
    map_pow, restrict_parameter, ← hy, mul_assoc, ← pow_add] at he
  exact ⟨w, ((unit P e Y).pow (m+n)).mul_right_cancel he⟩

/-- It suffices to prove effectiveness separately on the reduced rings
of the covering maps. No condition on denominators is needed beyond
invertibility on the chosen opens. -/
public theorem sheaf (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (eff : ∀ {X Y : 𝒯} (f : X ⟶ Y), IsArcAt p.val ((F).map f).hom →
      MarkedCover.Universal Y → Effective p.val (parameter P e X) (restrict P f)) :
    Presheaf.IsSheaf J M := by
  apply (ArcSeparated.sheaf_iff P he hp).mpr
  intro X Y f hf hu
  obtain ⟨Z, a, b, h, hZ, ha⟩ := ArcSeparated.pair P hp f
  refine ⟨Z, a, b, h, hZ, ha, fun z hz ↦ ?_⟩
  obtain ⟨m, y, hy⟩ := fraction P Y z
  have hm : Matches p.val (parameter P e X) (restrict P f) y := by
    apply numerator P he hp f
    intro U s t ht
    rw [← loc_natural, ← loc_natural, ← hy, map_mul, map_mul, map_pow, map_pow,
      loc_natural, loc_natural, restrict_parameter, restrict_parameter,
      ArcSeparated.match_pair P he hp f h ha z hz s t ht]
  obtain ⟨n, x, hx⟩ := eff f hf hu y hm
  exact descend P f z m y hy n x hx


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
