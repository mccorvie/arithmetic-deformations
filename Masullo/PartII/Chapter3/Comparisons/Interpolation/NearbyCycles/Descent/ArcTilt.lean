module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSharp
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPunctured
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpNatural

/-! Complete II.3.8.4.1. Detection of local sections on the perfect marked site. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)


variable {e : T}

local notation "F" => perfectResidue p R
local notation "U" => Sharp.untilt p R
local notation "L" => Sharp.tilt p R e

/-- The multiplicative map supplied by a perfect test detects vanishing. -/
public theorem test_zero (he : H = Ideal.span {e}) (X : 𝒫) (x : (L).obj X) : (Sharp.test he X).generic x = 0 ↔ x = 0 := by
  let := X.obj.point.delta
  have hloc : IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p.val X.obj.ring)^[n] (algebraMap T X.obj.ring e))))
      (Localization (Completed.orbit p e X.obj.ring)) := Choices.orbit_localizes X.obj.point e
  suffices ∀ M : Sharp.Model p.val (Ideal.Quotient.mk (H.map (algebraMap T X.obj.ring)))
      ((Big.toPunctured p.val).app ((F).obj X)).hom (Localization (Completed.orbit p e X.obj.ring)),
      M.generic x = 0 ↔ x = 0 from this (Sharp.test he X)
  change ∀ M : Sharp.Model p.val (Ideal.Quotient.mk (H.map (algebraMap T X.obj.ring)))
      ((Big.toPunctured p.val).app (CommRingCat.of
        (X.obj.ring ⧸ H.map (algebraMap T X.obj.ring)))).hom (Localization (Completed.orbit p e X.obj.ring)),
      M.generic x = 0 ↔ x = 0
  rw [← X.obj.point.ideal_eq]
  intro M
  let := M.complete
  obtain ⟨w, hw⟩ := Big.punctured_complete p.val (CommRingCat.of (X.obj.ring ⧸ X.obj.point.prism.ideal))
  exact sharp_zero X.obj.point.prism ⟨_, equation X.obj he⟩ X.obj.point.bounded
    (DeltaRing.isPerfect_iff.mp X.property) M w hw x

/-- Injectivity on the completed generic fibres of marked tests. -/
public theorem generic_injective (he : H = Ideal.span {e}) {X Y : 𝒫} (f : X ⟶ Y)
    (ha : IsArcAt p.val ((F).map f).hom) :
    Function.Injective ((U).map f).hom := by
  let := X.obj.point.delta
  let hX : IsAdicComplete (Ideal.span {(p.val : (F).obj X)}) ((F).obj X) := (Sharp.test he X).complete
  let hY : IsAdicComplete (Ideal.span {(p.val : (F).obj Y)}) ((F).obj Y) := (Sharp.test he Y).complete
  apply punctured _ _ ((F).map f) ha
  · change (⊥ : Subalgebra (X.obj.ring ⧸ H.map (algebraMap T X.obj.ring))
      (Localization.Away (p.val : X.obj.ring ⧸ H.map (algebraMap T X.obj.ring)))).IsPRootClosed p.val
    rw [← X.obj.point.ideal_eq]
    exact PrismTilt.root_closed_image X.obj.point.prism ⟨_, equation X.obj he⟩
      (DeltaRing.isPerfect_iff.mp X.property) _
  · change ∀ z : X.obj.ring ⧸ H.map (algebraMap T X.obj.ring), algebraMap _
      (Localization.Away (p.val : X.obj.ring ⧸ H.map (algebraMap T X.obj.ring))) z = 0 →
        (p.val : X.obj.ring ⧸ H.map (algebraMap T X.obj.ring)) * z = 0
    rw [← X.obj.point.ideal_eq]
    exact fun z hz ↦ PrismTilt.kernel_killed X.obj.point.prism ⟨_, equation X.obj he⟩
      (DeltaRing.isPerfect_iff.mp X.property) hz

/-- A section of the mod-p Laurent ring is detected after any singleton
arc cover of its perfect marked test. -/
public theorem tilt_injective (he : H = Ideal.span {e}) {X Y : 𝒫} (f : X ⟶ Y)
    (ha : IsArcAt p.val ((F).map f).hom) :
    Function.Injective ((L).map f).hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply (test_zero he X x).mp
  apply generic_injective he f ha
  rw [Sharp.test_natural he f x, hx]
  exact ((test_zero he Y 0).mpr rfl).trans (map_zero ((U).map f).hom).symm


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
