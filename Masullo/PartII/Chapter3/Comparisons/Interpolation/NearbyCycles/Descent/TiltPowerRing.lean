module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltWittTest

/-! Complete II.3.8.4.1. Realization of a reduction equipped with a
diagonal, allowing the zero ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


/-- Recover ordinary perfectness using the first power. -/
public theorem Powers.perfect {p : ℕ} {W : Type u} [CommRing W] (hw : Powers p W) :
    PerfectRing W p := by
  obtain ⟨f, hf⟩ := hw 1
  rw [pow_one] at hf
  exact ⟨show Function.Bijective (fun x : W ↦ x ^ p) from (funext hf) ▸ f.bijective⟩

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

/-- The diagonal to Y makes the trivial case automatic. If the
candidate power is zero then Y already realizes that reduction. -/
public theorem realize_power_ring (he : P.ideal = Ideal.span {e}) {X Y : 𝒯} (f : X ⟶ Y)
    {W : Type u} [CommRing W] (a : ModP X.obj.ring p.val →+* W)
    {ι : Type} (l : ι → ModP Y.obj.ring p.val →+* W)
    (hw : Powers p.val W) (hc : IsAdicComplete (Ideal.span {a (parameter P e X)}) W)
    (h : CompletedPower (parameter P e X) (TiltPair.restrict P f) a l) :
    ∃ (Z : 𝒯) (b : X ⟶ Z) (i : ModP Z.obj.ring p.val ≃+* W),
      i.toRingHom.comp (TiltPair.restrict P b) = a := by
  rcases subsingleton_or_nontrivial W with ht | ht
  · have hy := reduction_complete P he Y
    rw [← restrict_parameter P e f] at hy
    obtain ⟨g, _, _⟩ := h.2 _ (TiltPair.restrict P f) hy
      (fun _ ↦ RingHom.id _) (fun _ ↦ rfl)
    have hz : (0 : ModP Y.obj.ring p.val) = 1 := by
      rw [← map_zero g, ← map_one g, Subsingleton.elim (0 : W) 1]
    have := subsingleton_of_zero_eq_one hz
    let i := RingEquiv.ofBijective g
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    exact ⟨Y, f, i.symm, RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : CharP W p.val := (CharP.charP_iff_prime_eq_zero (Fact.out : p.val.Prime)).mpr (by
    rw [← map_natCast a, prime_zero P X, map_zero])
  have := hw.perfect
  exact realize_witt P he X a

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
