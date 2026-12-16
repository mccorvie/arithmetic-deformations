module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedUniversal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Topology

/-! Complete II.3.8.4.1. For a pullback of a singleton cover it suffices to
construct a covering square. No pullback in the category of prisms is assumed. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B

/-- Refine the ordinary tensor product of the two residue rings by a marked
test, then lift both sides and detect commutativity by universality. -/
public theorem square (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y Z : 𝒯} (f : X ⟶ Y) (g : X ⟶ Z) (hg : IsArcAt p.val ((F).map g).hom) :
    ∃ (W : 𝒯) (a : Y ⟶ W) (b : Z ⟶ W),
      f ≫ a = g ≫ b ∧ IsArcAt p.val ((F).map a).hom ∧ Universal W := by
  let i := pushout.inl ((F).map f) ((F).map g)
  let j := pushout.inr ((F).map f) ((F).map g)
  have he : (F).map f ≫ i = (F).map g ≫ j := pushout.condition
  have hi : IsArcAt p.val i.hom := by
    let L := RingHom.toMorphismProperty (IsArcAt.{u} p.val)
    have : L.IsStableUnderCobaseChange :=
      RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr (IsArcAt.baseChange p.val)
    exact L.pushout_inl _ _ hg
  have hm : (perfectMarking p B).app Y ≫ i = (perfectMarking p B).app Z ≫ j := by
    rw [← mark f, ← mark g, Category.assoc, Category.assoc, he]
  obtain ⟨W, k, hk, hw, hu⟩ := refine_under P hp ((perfectMarking p B).app Y ≫ i)
  obtain ⟨a, ha, _⟩ := lift hp hu (i ≫ k) (by rw [← Category.assoc, hw])
  obtain ⟨b, hb, _⟩ := lift hp hu (j ≫ k) (by rw [← Category.assoc, ← hm, hw])
  refine ⟨W, a, b, ext hp hu ?_, ?_, hu⟩
  · rw [Functor.map_comp, Functor.map_comp, ha, hb, ← Category.assoc, ← Category.assoc, he]
  · rw [ha]
    exact hi.comp hk


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
