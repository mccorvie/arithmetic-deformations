module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Common
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Inversion

/-! Complete II.3.8.4.1. Combining integral comparisons along arbitrary
finite zigzags of maps inverted by derived reduction. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.CommonTarget
open CategoryTheory Category Pretriangulated DerivedCategory PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : ℕ} {P X Y Z : DerivedCategory AddCommGrpCat.{u}}

/-- A span of equivalences after reduction can be completed to a commutative
square of integral maps with the same property. -/
public theorem fill (a : P ⟶ X) (f : P ⟶ Y)
    (ha : IsIso ((derivedReduction p).map a)) (hf : IsIso ((derivedReduction p).map f)) :
    ∃ w : CommonTarget p X Y, a ≫ w.left = f ≫ w.right := by
  obtain ⟨L, b, c, ht⟩ := distinguished_cocone_triangle a
  have hL : IsIso (p • 𝟙 L) := (Primary.reduction_iff p _ ht).mp ha
  obtain ⟨T, g, h, hu⟩ := distinguished_cocone_triangle₂ (c ≫ f⟦1⟧')
  obtain ⟨k, hk, _⟩ := complete_distinguished_triangle_morphism₂ _ _ ht hu f (𝟙 L) (by simp)
  change X ⟶ T at k
  change a ≫ k = f ≫ g at hk
  have hg : IsIso ((derivedReduction p).map g) := Primary.reduction_of_triangle p _ hu hL
  refine ⟨⟨T, k, g, ?_, hg⟩, hk⟩
  rw [← isIso_comp_left_iff ((derivedReduction p).map a),
    ← Functor.map_comp, hk, Functor.map_comp]
  infer_instance

/-- Reverse a comparison, retaining its integral target. -/
@[expose] public def reverse (w : CommonTarget p X Y) : CommonTarget p Y X :=
  ⟨w.target, w.right, w.left, w.right_iso, w.left_iso⟩

/-- Any finite succession of comparisons therefore gives a single common
integral target with compatibility at all powers of p. -/
public theorem join (u : CommonTarget p X Y) (v : CommonTarget p Y Z) :
    Nonempty (CommonTarget p X Z) := by
  obtain ⟨w, _⟩ := fill u.right v.left u.right_iso v.left_iso
  refine ⟨⟨w.target, u.left ≫ w.left, v.right ≫ w.right, ?_, ?_⟩⟩
  · have := u.left_iso
    have := w.left_iso
    rw [Functor.map_comp]
    infer_instance
  · have := v.right_iso
    have := w.right_iso
    rw [Functor.map_comp]
    infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.CommonTarget
