module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Common
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Identification
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Fibre
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Cone

/-! Complete II.3.8.4.1. A common target from the comparison in degree
zero when both derived reductions have no other cohomology. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary
open CategoryTheory Category Limits Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe v

local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

local notation:max "R" p:arg => PrimeComparison.FiniteFixed.derivedReduction p

private theorem cospan (p : ℕ) {X Y P L : DerivedCategory AddCommGrpCat.{v}}
    (a : P ⟶ X) (b : X ⟶ L) (c : L ⟶ P⟦1⟧)
    (ht : Triangle.mk a b c ∈ distTriang _) (hL : IsIso (p • 𝟙 L))
    (f : P ⟶ Y) (hf : IsIso ((R p).map f)) :
    Nonempty (CommonTarget p X Y) := by
  obtain ⟨Z, g, h, hu⟩ := distinguished_cocone_triangle₂ (c ≫ f⟦1⟧')
  obtain ⟨k, hk, _⟩ := complete_distinguished_triangle_morphism₂ _ _ ht hu f (𝟙 L) (by simp)
  change X ⟶ Z at k
  change a ≫ k = f ≫ g at hk
  have ha : IsIso ((R p).map a) :=
    reduction_of_triangle p _ ht hL
  have hg : IsIso ((R p).map g) :=
    reduction_of_triangle p _ hu hL
  refine ⟨⟨Z, k, g, ?_, hg⟩⟩
  rw [← isIso_comp_left_iff ((R p).map a),
    ← Functor.map_comp, hk, Functor.map_comp]
  infer_instance

/-- Concentration in degree zero of both reductions and an isomorphism
between their degree-zero groups suffice for an integral common target.
Neither integral object is required to be bounded or torsion free. -/
public theorem common_of_concentrated {p : ℕ} (hp : p.Prime)
    (X Y : DerivedCategory AddCommGrpCat.{v})
    (hx : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj ((R p).obj X)))
    (hy : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj ((R p).obj Y)))
    (e : (H 0).obj ((R p).obj X) ≅ (H 0).obj ((R p).obj Y)) :
    Nonempty (CommonTarget p X Y) := by
  obtain ⟨P, L, a, b, c, ht, hL, ha, tx⟩ := exists_fibre p X
  obtain ⟨Q', _, d, _, _, _, _, hd, ty⟩ := exists_fibre p Y
  let i := asIso ((R p).map a)
  let j := asIso ((R p).map d)
  obtain ⟨u⟩ := iso_primary hp P Q' tx ty
    (fun n hn => (hx n hn).of_iso ((H n).mapIso i))
    (fun n hn => (hy n hn).of_iso ((H n).mapIso j))
    ((H 0).mapIso i ≪≫ e ≪≫ (H 0).mapIso j.symm)
  apply cospan p a b c ht hL (u.hom ≫ d)
  rw [Functor.map_comp]
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
