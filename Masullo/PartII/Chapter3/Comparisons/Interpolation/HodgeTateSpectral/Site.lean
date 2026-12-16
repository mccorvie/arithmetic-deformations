module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Charts
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Projection
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat

/-!
# The Cartier fibre of the limit of the affine resolutions

The two diagrams of modules here use the same pairs of charts and
simplices. The prismatic site uses the factorially completed envelopes.
The primewise model uses Čech–Alexander algebras over the completed base.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open AlgebraicGeometry CategoryTheory PrimeComparison
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)
    [Smooth f]

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)

/-- The diagram of completed envelopes used by prismatic sections computes
`RGamma` with exactly the derived limit used for the truncation construction. -/
public theorem derivedRow_site :
    Nonempty (derivedRow (PrismaticOpen.completedDiagram f N) ≅ PrismaticOpen.RGamma f N) := by
  obtain ⟨L, hL⟩ := PrismaticOpen.site_sections f N
  exact ⟨(derivedRow_resolution _ L).some ≪≫ hL.some.symm⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The integral affine
resolution, as a module diagram on pairs of charts and simplices over B. -/
@[expose] public def chartModules :
    DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} B :=
  Functor.uncurry.obj (resolutionDiagram f N p) ⋙
    forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B)

private theorem regular : IsRegular (toCompletedBase G p (N.d p)) := by
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  exact isLeftRegular_iff_isRegular.mp ((N.denom_regular p 0).isSMulRegular.of_flat (S := B))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The derived Cartier
fibre commutes with sections on the affine resolution. This identifies
the abutment for the complex whose cohomology diagrams are the forms. -/
public theorem chart_cartier :
    Nonempty ((scalarExtension (Ideal.Quotient.mk J)).obj (derivedRow (chartModules f N p)) ≅
      derivedDiagram (chartCochains f N p)) := by
  apply derivedDiagram_cartier J (toCompletedBase G p (N.d p))
    (by rw [← N.generates p, Ideal.map_span, Set.image_singleton]) (regular N p)
    (resolutionDiagram f N p)
  intro U a
  obtain ⟨V, D, _, _, h⟩ := resolutionDiagram_affine f N p U
  rw [h]
  exact markedGenerator_regular D a

end Masullo.ADIV.Interpolation.HodgeTateSpectral
