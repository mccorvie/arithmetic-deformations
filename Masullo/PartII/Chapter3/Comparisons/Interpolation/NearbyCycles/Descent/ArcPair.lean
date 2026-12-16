module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcGluing

/-! Complete II.3.8.4.1. One marked overlap suffices. Take an arc refinement
of the ordinary tensor product of the two residue rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B


open LiftConstants

/-- The residue pushout is used only as a ring, without a prism structure. -/
@[expose] public def overlap {X Y Z : 𝒯} (f : X ⟶ Y) {a b : Y ⟶ Z}
    (h : f ≫ a = f ≫ b) :
    pushout ((F).map f) ((F).map f) ⟶ (F).obj Z :=
  pushout.desc ((F).map a) ((F).map b) (by
    rw [← Functor.map_comp, ← Functor.map_comp, h])

/-- A single universal target covering the ordinary overlap is available
even without a tensor product construction in marked perfect prisms. -/
public theorem pair (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y : 𝒯} (f : X ⟶ Y) :
    ∃ (Z : 𝒯) (a b : Y ⟶ Z) (h : f ≫ a = f ≫ b),
      MarkedCover.Universal Z ∧ IsArcAt p.val (overlap P f h).hom := by
  let i := pushout.inl ((F).map f) ((F).map f)
  let j := pushout.inr ((F).map f) ((F).map f)
  have he : (F).map f ≫ i = (F).map f ≫ j := pushout.condition
  have hm : (perfectMarking p B).app Y ≫ i = (perfectMarking p B).app Y ≫ j := by
    rw [← MarkedCover.mark f, Category.assoc, Category.assoc, he]
  obtain ⟨Z, k, hk, hw, hu⟩ := MarkedCover.refine_under P hp ((perfectMarking p B).app Y ≫ i)
  obtain ⟨a, ha, _⟩ := MarkedCover.lift hp hu (i ≫ k) (by rw [← Category.assoc, hw])
  obtain ⟨b, hb, _⟩ := MarkedCover.lift hp hu (j ≫ k) (by rw [← Category.assoc, ← hm, hw])
  have h : f ≫ a = f ≫ b := MarkedCover.ext hp hu (by
    rw [Functor.map_comp, Functor.map_comp, ha, hb, ← Category.assoc, ← Category.assoc, he])
  have h' : overlap P f h = k := by
    apply pushout.hom_ext
    · exact (pushout.inl_desc _ _ _).trans ha
    · exact (pushout.inr_desc _ _ _).trans hb
  exact ⟨Z, a, b, h, hu, h'.symm ▸ hk⟩

private theorem refine_span (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {A : CommRingCat.{u}} {X Y : 𝒯} (r : A ⟶ (F).obj X) (s : A ⟶ (F).obj Y)
    (hs : IsArcAt p.val s.hom) (ρ : CommRingCat.of B ⟶ A)
    (hr : ρ ≫ r = (perfectMarking p B).app X) (ht : ρ ≫ s = (perfectMarking p B).app Y) :
    ∃ (W : 𝒯) (u : X ⟶ W) (v : Y ⟶ W), MarkedCover.Universal W ∧
      IsArcAt p.val ((F).map u).hom ∧ r ≫ (F).map u = s ≫ (F).map v := by
  let i := pushout.inl r s
  let j := pushout.inr r s
  have hi : IsArcAt p.val i.hom := by
    let L' := RingHom.toMorphismProperty (IsArcAt.{u} p.val)
    have : L'.IsStableUnderCobaseChange :=
      RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr (IsArcAt.baseChange p.val)
    exact L'.pushout_inl _ _ hs
  have he : r ≫ i = s ≫ j := pushout.condition
  have hm : (perfectMarking p B).app X ≫ i = (perfectMarking p B).app Y ≫ j := by
    rw [← hr, ← ht, Category.assoc, Category.assoc, he]
  obtain ⟨W, k, hk, hw, hu⟩ := MarkedCover.refine_under P hp ((perfectMarking p B).app X ≫ i)
  obtain ⟨u, ha, _⟩ := MarkedCover.lift hp hu (i ≫ k) (by rw [← Category.assoc, hw])
  obtain ⟨v, hb, _⟩ := MarkedCover.lift hp hu (j ≫ k) (by rw [← Category.assoc, ← hm, hw])
  refine ⟨W, u, v, hu, ?_, ?_⟩
  · rw [ha]
    exact hi.comp hk
  · rw [ha, hb, ← Category.assoc, ← Category.assoc, he]

/-- Every pair of lifts agrees with the chosen pair after passing to a
single covering refinement of its target. -/
public theorem refine_pair (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Y Z V : 𝒯} (f : X ⟶ Y) {a b : Y ⟶ Z} (h : f ≫ a = f ≫ b)
    (ha : IsArcAt p.val (overlap P f h).hom)
    {c d : Y ⟶ V} (k : f ≫ c = f ≫ d) :
    ∃ (W : 𝒯) (u : V ⟶ W) (v : Z ⟶ W), IsArcAt p.val ((F).map u).hom ∧
      c ≫ u = a ≫ v ∧ d ≫ u = b ≫ v := by
  let i := pushout.inl ((F).map f) ((F).map f)
  let j := pushout.inr ((F).map f) ((F).map f)
  obtain ⟨W, u, v, hu, hc, he⟩ := refine_span P hp (overlap P f k) (overlap P f h) ha
    ((perfectMarking p B).app Y ≫ pushout.inl ((F).map f) ((F).map f))
    (by rw [Category.assoc, overlap, pushout.inl_desc, MarkedCover.mark])
    (by rw [Category.assoc, overlap, pushout.inl_desc, MarkedCover.mark])
  refine ⟨W, u, v, hc, MarkedCover.ext hp hu ?_, MarkedCover.ext hp hu ?_⟩
  · have e₁ := congrArg (i ≫ ·) he
    dsimp only [i] at e₁
    rw [← Category.assoc, ← Category.assoc, overlap, overlap,
      pushout.inl_desc, pushout.inl_desc] at e₁
    rw [Functor.map_comp, Functor.map_comp, e₁]
  · have e₂ := congrArg (j ≫ ·) he
    dsimp only [j] at e₂
    rw [← Category.assoc, ← Category.assoc, overlap, overlap,
      pushout.inr_desc, pushout.inr_desc] at e₂
    rw [Functor.map_comp, Functor.map_comp, e₂]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
