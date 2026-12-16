module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpNatural
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcTiltCover

/-! Complete II.3.8.4.1. Actual mod-p Laurent coefficients are obtained
by inverting the image of the equation, naturally in the marked test. -/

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

/-- The image of the base equation on the mod-p reduction of a test. -/
@[expose] public def parameter (e : T) (X : 𝒯) : ModP X.obj.ring p.val :=
  Ideal.Quotient.mk _ (algebraMap T X.obj.ring e)

/-- The unlocalized reduction map. -/
@[expose] public def restrict {X Y : 𝒯} (f : X ⟶ Y) :
    ModP X.obj.ring p.val →+* ModP Y.obj.ring p.val :=
  ModP.map p.val f.hom.val.hom.toRingHom

/-- Map to the Laurent coefficients by localizing before reduction. -/
@[expose] public def loc (e : T) (X : 𝒯) : ModP X.obj.ring p.val →+* (Sharp.tilt p B e).obj X :=
  Sharp.modMap p.val (algebraMap X.obj.ring (Localization (Completed.orbit p e X.obj.ring)))

/-- The reduced parameter is functorial. -/
public theorem restrict_parameter (e : T) {X Y : 𝒯} (f : X ⟶ Y) :
    restrict P f (parameter P e X) = parameter P e Y := by
  rw [parameter, restrict, ModP.map_mk]
  exact congrArg (Ideal.Quotient.mk _) (f.hom.val.hom.commutes e)

/-- Naturality of the localization map. -/
public theorem loc_natural (e : T) {X Y : 𝒯} (f : X ⟶ Y) (x : ModP X.obj.ring p.val) :
    ((Sharp.tilt p B e).map f).hom (loc P e X x) = loc P e Y (restrict P f x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [show restrict P f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f.hom.val.hom x) from ModP.map_mk p.val f.hom.val.hom.toRingHom x]
  exact congrArg (Ideal.Quotient.mk (Ideal.span {(p.val : Localization (Completed.orbit p e Y.obj.ring))}))
    (Choices.changeRing_loc X.obj.point Y.obj.point e f.hom.val x)

private theorem away (e : T) (X : 𝒯) :
    letI := (loc P e X).toAlgebra
    IsLocalization.Away (parameter P e X) ((Sharp.tilt p B e).obj X) := by
  let := X.obj.point.delta
  let E := Localization (Completed.orbit p e X.obj.ring)
  let := (Sharp.modMap p.val (algebraMap X.obj.ring E)).toAlgebra
  let S := Submonoid.closure (Set.range (fun n : ℕ =>
    (DeltaRing.frobenius p.val X.obj.ring)^[n] (algebraMap T X.obj.ring e)))
  have h : IsLocalization S E := Choices.orbit_localizes X.obj.point e
  let π := Ideal.Quotient.mk (Ideal.span {(p.val : X.obj.ring)})
  change IsLocalization (Submonoid.powers (π (algebraMap T X.obj.ring e))) (ModP E p.val)
  rw [← PrismTilt.orbit_mod]
  apply IsLocalization.of_surjective S E π Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span {(p.val : E)})) Ideal.Quotient.mk_surjective
    rfl
  simp only [π, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast, le_refl]

/-- Each local section has a numerator before localization. -/
public theorem fraction (X : 𝒯) (x : (L).obj X) :
    ∃ (n : ℕ) (a : ModP X.obj.ring p.val),
      x * loc P e X (parameter P e X) ^ n = loc P e X a := by
  let := (loc P e X).toAlgebra
  have := away P e X
  exact IsLocalization.Away.surj (parameter P e X) x

/-- The reduced parameter is invertible in Laurent coefficients. -/
public theorem unit (e : T) (X : 𝒯) : IsUnit (loc P e X (parameter P e X)) := by
  let := (loc P e X).toAlgebra
  have := away P e X
  exact IsLocalization.Away.algebraMap_isUnit (S := (Sharp.tilt p B e).obj X) (parameter P e X)

/-- After clearing a power of the parameter, equal images in the Laurent
coefficients yield equal elements before localization. -/
public theorem clear (e : T) (X : 𝒯) (a b : ModP X.obj.ring p.val)
    (h : loc P e X a = loc P e X b) :
    ∃ n : ℕ, parameter P e X ^ n * a = parameter P e X ^ n * b := by
  let := (loc P e X).toAlgebra
  have := away P e X
  exact IsLocalization.Away.exists_of_eq (S := (Sharp.tilt p B e).obj X) (parameter P e X) h


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
