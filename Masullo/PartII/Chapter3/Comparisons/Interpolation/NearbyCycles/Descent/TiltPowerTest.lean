module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPowerRing

/-! Complete II.3.8.4.1. Realizing all legs and the universal property
of a completed power of the reduction in the marked category. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


variable {ι : Type}

private theorem transport {R S W D : Type u} [CommRing R] [CommRing S] [CommRing W] [CommRing D]
    {d : R} {f : R →+* S} {a : R →+* W} {l : ι → S →+* W}
    (h : CompletedPower d f a l) (i : D ≃+* W) (b : R →+* D)
    (hi : i.toRingHom.comp b = a) :
    CompletedPower d f b (fun j ↦ i.symm.toRingHom.comp (l j)) := by
  have hb : i.symm.toRingHom.comp a = b := by
    rw [← hi]
    exact RingHom.ext fun x ↦ i.symm_apply_apply (b x)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [RingHom.comp_assoc, h.1, hb]
  intro A inst c hc t ht
  obtain ⟨u, ⟨hu, hl⟩, he⟩ := h.2 A c hc t ht
  refine ⟨u.comp i.toRingHom, ⟨by rw [RingHom.comp_assoc, hi, hu], fun j ↦ ?_⟩, ?_⟩
  · refine RingHom.ext fun x ↦ ?_
    change u (i (i.symm (l j x))) = t j x
    rw [i.apply_symm_apply]
    exact RingHom.congr_fun (hl j) x
  rintro w ⟨hw, hw'⟩
  have eq : w.comp i.symm.toRingHom = u :=
    he _ ⟨by rw [RingHom.comp_assoc, hb, hw], fun j ↦ by rw [RingHom.comp_assoc, hw']⟩
  rw [← eq]
  exact RingHom.ext fun x ↦ (congrArg w (i.symm_apply_apply x)).symm

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

/-- A completed power with perfect terms gives a power under X,
with its specified maps on reductions. -/
public theorem realize_power (he : P.ideal = Ideal.span {e}) {X Y : 𝒯} (f : X ⟶ Y)
    {W : Type u} [CommRing W] (a : ModP X.obj.ring p.val →+* W)
    (l : ι → ModP Y.obj.ring p.val →+* W)
    (hw : Powers p.val W) (hc : IsAdicComplete (Ideal.span {a (parameter P e X)}) W)
    (h : CompletedPower (parameter P e X) (TiltPair.restrict P f) a l) :
    ∃ (Z : 𝒯) (b : X ⟶ Z) (s : ι → (Y ⟶ Z)) (i : ModP Z.obj.ring p.val ≃+* W),
      TestPower P f b s ∧ i.toRingHom.comp (TiltPair.restrict P b) = a ∧
      ∀ j, i.toRingHom.comp (TiltPair.restrict P (s j)) = l j := by
  obtain ⟨Z, b, i, hi⟩ := realize_power_ring P he f a l hw hc h
  obtain ⟨s, hs, ht⟩ := testPower_of_completed P he f b _ (transport h i _ hi)
  refine ⟨Z, b, s, i, ht, hi, fun j ↦ ?_⟩
  rw [hs]
  exact RingHom.ext fun x ↦ i.apply_symm_apply (l j x)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
