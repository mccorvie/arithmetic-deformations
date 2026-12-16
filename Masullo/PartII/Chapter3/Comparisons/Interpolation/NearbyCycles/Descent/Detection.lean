module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Topology

/-! Complete II.3.8.4.1. Detecting isomorphisms on a class of
covering objects, without assuming this class closed under fibre products. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open CategoryTheory Category Limits Opposite
universe u v w

variable {p : ℕ} {C : Type v} [Category.{w} C]
    {F G : Sheaf (topology.{u} p) C} (α : F ⟶ G)
    {X Y : CommRingCat.{u}ᵒᵖ} (f : Y ⟶ X)

private theorem mono_of_local (hf : IsArcAt p f.unop.hom) [Mono (α.hom.app (op Y))] :
    Mono (α.hom.app (op X)) := by
  have := mono_restriction F f hf
  constructor
  intro E a b h
  apply (cancel_mono (F.obj.map f.op)).mp
  apply (cancel_mono (α.hom.app (op Y))).mp
  rw [assoc, assoc, α.hom.naturality, ← assoc, ← assoc, h]

private theorem glue (hf : IsArcAt p f.unop.hom) [IsIso (α.hom.app (op Y))]
    (hm : ∀ Z, Mono (α.hom.app (op Z))) :
    IsIso (α.hom.app (op X)) := by
  let g : ∀ _ : Unit, Y ⟶ X := fun _ => f
  have hs : Sieve.ofArrows _ g ∈ topology p X :=
    ⟨Y, f, Sieve.ofArrows_mk _ g (), hf⟩
  let x := G.obj.map f.op ≫ inv (α.hom.app (op Y))
  have hx : x ≫ α.hom.app (op Y) = G.obj.map f.op := by
    dsimp only [x]
    rw [assoc, IsIso.inv_hom_id, comp_id]
  have hc {Z : CommRingCat.{u}ᵒᵖ} (a b : Z ⟶ Y) (h : a ≫ f = b ≫ f) :
      x ≫ F.obj.map a.op = x ≫ F.obj.map b.op := by
    have := hm Z
    apply (cancel_mono (α.hom.app (op Z))).mp
    rw [assoc x, assoc x, α.hom.naturality a.op, α.hom.naturality b.op, ← assoc x, ← assoc x, hx,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]
  obtain ⟨u, hu, _⟩ := F.property.existsUnique_amalgamation_ofArrows g hs
    (fun _ => x) (fun _ _ _ a b w => hc a b w)
  have he : u ≫ α.hom.app (op X) = 𝟙 _ := by
    have := mono_restriction G f hf
    apply (cancel_mono (G.obj.map f.op)).mp
    rw [assoc, ← α.hom.naturality, ← assoc, id_comp]
    exact (congrArg (· ≫ α.hom.app (op Y)) (hu ())).trans hx
  have := hm X
  exact ⟨u, by rw [← cancel_mono (α.hom.app (op X)), assoc, he, comp_id, id_comp], he⟩

/-- It suffices that each affine admit some single cover on which the
given morphism of sheaves is an isomorphism. The cover can vary with the
affine. This also applies when the chosen objects are products of cells. -/
public theorem isIso_of_covers
    (h : ∀ X : CommRingCat.{u}ᵒᵖ, ∃ (Y : CommRingCat.{u}ᵒᵖ) (f : Y ⟶ X),
      IsArcAt p f.unop.hom ∧ IsIso (α.hom.app (op Y))) : IsIso α := by
  have hm (X) : Mono (α.hom.app (op X)) := by
    obtain ⟨Y, g, hg, i⟩ := h X
    exact mono_of_local α g hg
  have hi (Z) : IsIso (α.hom.app Z) := by
    obtain ⟨Y, g, hg, i⟩ := h Z.unop
    exact glue α g hg hm
  have : IsIso ((sheafToPresheaf _ _).map α) := NatIso.isIso_of_isIso_app α.hom
  exact isIso_of_reflects_iso α (sheafToPresheaf _ _)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
