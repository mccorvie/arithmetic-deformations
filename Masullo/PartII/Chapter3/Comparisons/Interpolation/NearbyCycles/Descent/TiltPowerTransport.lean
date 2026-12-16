module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAlternating

/-! Complete II.3.8.4.1. The slot description of the reductions is
independent of the chosen relative coproduct in marked tests. -/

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

private theorem inverse_restrict {Z W : 𝒯} {g : Z ⟶ W} {v : W ⟶ Z}
    (h : g ≫ v = 𝟙 Z) :
    Function.LeftInverse (TiltPair.restrict P v) (TiltPair.restrict P g) := by
  intro x
  rw [← RingHom.comp_apply, ← restrict_comp, h]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [TiltPair.restrict, ModP.map_mk]
  rfl

/-- Transport the identification of a reduction and its legs to any
other power with the same universal property. -/
public theorem TestPower.transport {X Y Z W : 𝒯} {f : X ⟶ Y}
    {a : X ⟶ Z} {b : X ⟶ W} {s : ι → (Y ⟶ Z)} {t : ι → (Y ⟶ W)}
    (hs : TestPower P f a s) (ht : TestPower P f b t)
    {D : Type u} [CommRing D] (i : ModP W.obj.ring p.val ≃+* D) :
    ∃ k : ModP Z.obj.ring p.val ≃+* D,
      k.toRingHom.comp (TiltPair.restrict P a) = i.toRingHom.comp (TiltPair.restrict P b) ∧
      ∀ j, k.toRingHom.comp (TiltPair.restrict P (s j)) =
        i.toRingHom.comp (TiltPair.restrict P (t j)) := by
  obtain ⟨g, ⟨hg, ht'⟩, _⟩ := hs.2 W b t ht.1
  obtain ⟨v, ⟨hv, hs'⟩, _⟩ := ht.2 Z a s hs.1
  have h₁ : g ≫ v = 𝟙 Z := by
    apply (hs.2 Z a s hs.1).unique
    · exact ⟨by rw [← Category.assoc, hg, hv], fun j ↦ by rw [← Category.assoc, ht', hs']⟩
    · exact ⟨Category.comp_id _, fun _ ↦ Category.comp_id _⟩
  have h₂ : v ≫ g = 𝟙 W := by
    apply (ht.2 W b t ht.1).unique
    · exact ⟨by rw [← Category.assoc, hv, hg], fun j ↦ by rw [← Category.assoc, hs', ht']⟩
    · exact ⟨Category.comp_id _, fun _ ↦ Category.comp_id _⟩
  let u := RingEquiv.ofBijective (TiltPair.restrict P g)
    ⟨(inverse_restrict P h₁).injective, (inverse_restrict P h₂).surjective⟩
  refine ⟨u.trans i, ?_, fun j ↦ ?_⟩
  · rw [← hg, restrict_comp]
    rfl
  · rw [← ht' j, restrict_comp]
    rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
