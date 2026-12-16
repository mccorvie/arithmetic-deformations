module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointCover
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Topology

/-! Complete II.3.8.4.1. A map bijective on cell points is inverted
by every sheaf for the single-cover arc topology at p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti PadicTest CategoryTheory Category Opposite
universe u v w

/-- Evaluation at every cell gives a bijection. -/
@[expose] public def CellEquivalence (p : ℕ) [Fact p.Prime] {B C : CommRingCat.{u}}
    (f : B ⟶ C) : Prop :=
  ∀ (A : Type u) [CommRing A] [IsCell p A], Function.Bijective
    (fun g : C ⟶ CommRingCat.of A ↦ f ≫ g)

variable {p : ℕ} [Fact p.Prime] {B C : CommRingCat.{u}} {f : B ⟶ C}
  {E : Type v} [Category.{w} E]

/-- Surjectivity alone makes this a cover. -/
public theorem CellEquivalence.arc (h : CellEquivalence p f) : IsArcAt p f.hom := by
  apply arc_of_cells
  intro A _ _ ρ
  obtain ⟨g, hg⟩ := (h A).2 (CommRingCat.ofHom ρ)
  exact ⟨g.hom, congrArg CommRingCat.Hom.hom hg⟩

/-- Two maps which agree after restriction to the source already
agree on the universal cover by a product of cells. -/
public theorem CellEquivalence.separate (h : CellEquivalence p f)
    {Z : CommRingCat.{u}} (a b : C ⟶ Z) (he : f ≫ a = f ≫ b) :
    a ≫ CommRingCat.ofHom (coveringRingHom p Z) =
      b ≫ CommRingCat.ofHom (coveringRingHom p Z) := by
  refine CommRingCat.hom_ext (RingHom.ext fun x ↦ funext fun I ↦ ?_)
  let A := MvPolynomial (TestRing.SolutionName Z) Z ⧸ I.val
  have : IsCell p A := I.property
  let π : Z ⟶ CommRingCat.of A := CommRingCat.ofHom
    ((Pi.evalRingHom _ I).comp (coveringRingHom p Z))
  have eq : a ≫ π = b ≫ π := (h A).1 (by
    change f ≫ a ≫ π = f ≫ b ≫ π
    rw [← assoc, he, assoc])
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom eq) x

/-- Descent of the identity along this cover gives the inverse on
sections. No assumption about preservation of products is needed. -/
public theorem CellEquivalence.iso (h : CellEquivalence p f)
    (F : Sheaf (topology.{u} p) E) : IsIso (F.obj.map f.op.op) := by
  let g : ∀ _ : Unit, op C ⟶ op B := fun _ ↦ f.op
  have hs : Sieve.ofArrows _ g ∈ topology p (op B) :=
    ⟨op C, f.op, Sieve.ofArrows_mk _ g (), h.arc⟩
  have hc {Z : CommRingCat.{u}ᵒᵖ} (a b : Z ⟶ op C) (he : a ≫ f.op = b ≫ f.op) :
      F.obj.map a.op = F.obj.map b.op := by
    let v := CommRingCat.ofHom (coveringRingHom p Z.unop)
    have := mono_restriction F v.op (covering_arc p Z.unop)
    apply (cancel_mono (F.obj.map v.op.op)).mp
    rw [← Functor.map_comp, ← Functor.map_comp]
    have eq := h.separate a.unop b.unop (congrArg Quiver.Hom.unop he)
    exact congrArg F.obj.map (congrArg (fun r ↦ r.op.op) eq)
  obtain ⟨u, hu, _⟩ := F.property.existsUnique_amalgamation_ofArrows g hs
    (fun _ ↦ 𝟙 (F.obj.obj (op (op C)))) (fun _ _ _ a b e ↦ by rw [hc a b e])
  have := mono_restriction F f.op h.arc
  have hi : u ≫ F.obj.map f.op.op = 𝟙 _ := hu ()
  exact ⟨u, by rw [← cancel_mono (F.obj.map f.op.op), assoc, hi, comp_id, id_comp], hi⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
