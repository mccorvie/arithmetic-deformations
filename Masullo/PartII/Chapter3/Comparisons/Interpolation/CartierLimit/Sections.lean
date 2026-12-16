module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Passage
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Factorial

/-!
# The completed sections of the Adams diagram over A

Use the two strict arrows out of the original envelopes. All maps between
charts and simplices are retained as we pass to derived sections.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeComparison DerivedCategory
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes) [Smooth f]

local notation "pc" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)
local notation "res" => ModuleCat.restrictScalars (toCompletedBase G p)
local notation "S" => DerivedCategory.singleFunctor (ModuleCat A) 0

private theorem adams_vertex (i : DiagonalChart f × SimplexCategory) :
    IsIso ((pc A).map ((S).map ((toAdams f N p).app i))) := by
  obtain ⟨e, he⟩ := toAdams_completion f N p i
  rw [← he, CategoryTheory.Functor.map_comp]
  have := complete_unit_iso p ((S).obj ((envelopes f N).obj i))
  infer_instance

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. After forming the
derived limit, the Adams and factorial diagrams have the same p-completion. -/
public theorem adams_completed_rows :
    Nonempty ((pc A).obj (derivedRow (adamsModules f N p ⋙ res)) ≅
      (pc A).obj (derivedRow (PrismaticOpen.completedDiagram f N))) :=
  ⟨(completed_rows p (toAdams f N p) (adams_vertex f N p)).some.symm ≪≫
    (completed_rows p (toFactorial f N) (toFactorial_isIso f N p)).some⟩

/-- Completed extension to any coefficient ring, including the Cartier quotient,
identifies the derived sections of the two diagrams over A. -/
public theorem adams_extension_rows {T : Type u} [CommRing T] (b : A →+* T) :
    Nonempty ((pc T).obj ((scalarExtension b).obj (derivedRow (adamsModules f N p ⋙ res))) ≅
      (pc T).obj ((scalarExtension b).obj (derivedRow (PrismaticOpen.completedDiagram f N)))) :=
  completed_extension p b (adams_completed_rows f N p).some

end Masullo.ADIV.Interpolation.HodgeTateSpectral
