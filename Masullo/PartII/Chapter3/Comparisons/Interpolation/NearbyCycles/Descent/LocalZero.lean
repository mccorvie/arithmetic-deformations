module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Products
public import Mathlib.CategoryTheory.Sites.Sheafification

/-! Complete II.3.8.4.1. Vanishing on the test rings suffices for
vanishing of the associated sheaf. This concerns presheaf values before
sheafification and requires no commutation with evaluation. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open CategoryTheory Category Limits Opposite TauCeti PadicTest
universe u v w

variable {p : ℕ} [Fact p.Prime] {C : Type v} [Category.{w} C] [HasZeroMorphisms C]
    (K : (CommRingCat.{u}ᵒᵖ)ᵒᵖ ⥤ C)

private theorem from_presheaf {F : Sheaf (topology.{u} p) C}
    (h : ∀ (ι : Type u) (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, IsCell p (R i)],
      IsZero (K.obj (op (op (CommRingCat.of (∀ i, R i)))))) (a b : K ⟶ F.obj) : a = b := by
  ext Z
  let B := Z.unop.unop
  let A := fun i : CoveringCellIndex p B => MvPolynomial (TestRing.SolutionName B) B ⧸ i.val
  have : ∀ i, IsCell p (A i) := fun i => i.property
  let f : B ⟶ CommRingCat.of (∀ i, A i) := CommRingCat.ofHom (coveringRingHom p B)
  have hf := mono_restriction F f.op (covering_arc p B)
  apply (cancel_mono (F.obj.map f.op.op)).mp
  rw [← a.naturality, ← b.naturality, (h _ A).eq_of_src (a.app _) (b.app _)]

/-- Any presheaf vanishing on all products of cells has zero associated
sheaf. In particular a presheaf of obstructions may be tested on these
products without choosing compatible local null-homotopies. -/
public theorem sheafify_zero_on_products [HasWeakSheafify (topology.{u} p) C]
    (h : ∀ (ι : Type u) (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, IsCell p (R i)],
      IsZero (K.obj (op (op (CommRingCat.of (∀ i, R i)))))) :
    IsZero ((presheafToSheaf (topology p) C).obj K) := by
  rw [IsZero.iff_id_eq_zero]
  let S := (presheafToSheaf (topology p) C).obj K
  apply ((sheafificationAdjunction (topology p) C).homEquiv K S).injective
  exact from_presheaf K (F := S) h _ _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
