module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltTestPower

/-! Complete II.3.8.4.1. A completed tensor power on reductions
represents the tuples of marked maps under the original test. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

variable {ι : Type}

/-- Lift the legs of the completed tensor power as well as its
universal property. The target test is only required to carry the
specified reduction and a map from the original base test. -/
public theorem testPower_of_completed (he : P.ideal = Ideal.span {e})
    {X Y Z : 𝒯} (f : X ⟶ Y) (a : X ⟶ Z)
    (l : ι → ModP Y.obj.ring p.val →+* ModP Z.obj.ring p.val)
    (h : CompletedPower (parameter P e X) (TiltPair.restrict P f) (TiltPair.restrict P a) l) :
    ∃ s : ι → (Y ⟶ Z), (∀ i, TiltPair.restrict P (s i) = l i) ∧ TestPower P f a s := by
  choose s hs using fun i ↦ (lift_triangle P he f a (l i) (h.1 i)).exists
  refine ⟨s, fun i ↦ (hs i).2, fun i ↦ (hs i).1, ?_⟩
  intro W b t ht
  have hc : IsAdicComplete (Ideal.span {TiltPair.restrict P b (parameter P e X)})
      (ModP W.obj.ring p.val) := by
    rw [restrict_parameter]
    exact reduction_complete P he W
  have ht' (i) : (TiltPair.restrict P (t i)).comp (TiltPair.restrict P f) =
      TiltPair.restrict P b := by rw [← restrict_comp, ht]
  obtain ⟨u, ⟨hu, hl⟩, huniq⟩ := h.2 _ _ hc (fun i ↦ TiltPair.restrict P (t i)) ht'
  obtain ⟨v, ⟨hv, hv'⟩, _⟩ := lift_triangle P he a b u hu
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · intro i
    apply restrict_injective P he
    rw [restrict_comp, hv', (hs i).2, hl]
  · rintro w ⟨hw, hw'⟩
    apply restrict_injective P he
    rw [hv']
    apply huniq
    refine ⟨by rw [← restrict_comp, hw], fun i ↦ ?_⟩
    rw [← (hs i).2, ← restrict_comp, hw']

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
