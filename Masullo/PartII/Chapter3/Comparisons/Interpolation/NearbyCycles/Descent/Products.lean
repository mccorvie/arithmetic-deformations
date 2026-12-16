module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Covering
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Detection

/-! Complete II.3.8.4.1. The universal product covers detect
isomorphisms of sheaves on the site of affine rings. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open CategoryTheory Opposite TauCeti PadicTest
universe u v w

/-- A morphism of sheaves for the single-map topology at p is an
isomorphism if it is one on products of cells. Include the empty
product since some affines have no punctured p-adic points. -/
public theorem isIso_of_products {p : ℕ} [Fact p.Prime] {C : Type v} [Category.{w} C]
    {F G : Sheaf (topology.{u} p) C} (α : F ⟶ G)
    (h : ∀ (ι : Type u) (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, IsCell p (R i)],
      IsIso (α.hom.app (op (op (CommRingCat.of (∀ i, R i)))))) :
    IsIso α := by
  apply isIso_of_covers α
  intro X
  let B := X.unop
  let A := fun i : CoveringCellIndex p B => MvPolynomial (TestRing.SolutionName B) B ⧸ i.val
  have : ∀ i, IsCell p (A i) := fun i => i.property
  let f : B ⟶ CommRingCat.of (∀ i, A i) := CommRingCat.ofHom (coveringRingHom p B)
  exact ⟨_, f.op, covering_arc p B, h _ A⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
