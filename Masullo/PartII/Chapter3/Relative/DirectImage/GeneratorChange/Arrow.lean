module

public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Site
public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Marking
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. The actual maps of sections on the smooth site
and the maps of §3 agree on each whole affine with varying generators. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

attribute [local instance] charts
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y Z : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    (T : SmoothSite g N)

section
variable {x : Z ⟶ Y} {C D : DiagonalChart (x ≫ g)}

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On an enlargement, the morphism of the
whole-section diagram, in the above coordinates, is the precise finite
substitution used in the completed diagram of Definition 3.1.3. -/
public theorem enlargement_map (s : Smooth (x ≫ g)) (c : C.U = ⊤) (b : D.U = ⊤)
    (h : C.Refines D) {i j : Δ} {p q : Prec} (θ : i ⟶ j) (d : p ⟶ q)
    (z : (finite T).obj (⟨Z, x, s, C, c⟩, i, p)) :
    letI := s
    (coordinates T ⟨Z, x, s, D, b⟩ j q).hom
        ((finite T).map (X := (⟨Z, x, s, C, c⟩, i, p)) (Y := (⟨Z, x, s, D, b⟩, j, q))
          (enlargement s c b h, θ, d) z) =
      DiagonalChart.coefficientMap N h θ (leOfHom d).1 (leOfHom d).2
        ((coordinates T ⟨Z, x, s, C, c⟩ i p).hom z) := by
  exact (coordinate_map T (X := ⟨Z, x, s, C, c⟩) (X' := ⟨Z, x, s, D, b⟩)
    (enlargement s c b h) θ d z).trans
    (RingHom.congr_fun (enlargement_substitution T s c b h θ d) _)

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
