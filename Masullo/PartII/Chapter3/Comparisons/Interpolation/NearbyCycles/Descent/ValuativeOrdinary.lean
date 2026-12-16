module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeTarget
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryReduction

/-! Complete II.3.8.4.1. Reduction of ordinary arc descent to testing
single covers of absolutely integrally closed valuation domains. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
universe u

open CategoryTheory Limits Generic ArcHigher HomologicalComplex
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "N" => ComplexShape.up ℕ

open ValuativeArrow ValuativeUnder ValuativeDetection
variable {B C : CommRingCat.{u}} (f : B ⟶ C)
    (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

open ArcOrdinary

private theorem at_base (h : QuasiIso ((compare f F).app (Under.mk (𝟙 B)))) :
    Descends F (Arrow.mk f) := by
  let g := pushout.inl (𝟙 B) f
  let e : Arrow.mk f ≅ Arrow.mk g :=
    Arrow.isoMk (Iso.refl _) (asIso (pushout.inr (𝟙 B) f)) pushout.condition
  have ht : Descends F (Arrow.mk g) := h
  refine (transport f g e.hom F rfl ?_).mpr ht
  intro j
  let L := CosimplicialObject.cechConerve ⋙
    (evaluation SimplexCategory CommRingCat.{u}).obj j ⋙ F
  exact inferInstanceAs (IsIso (L.map e.hom))

/-- Descent can be tested on algebras that are absolutely integrally closed
valuation domains, provided the two cohomology functors have finite gluing
and the indicated ultrafilter germs. -/
public theorem of_tests (hd : DescentAll F) (p : ProductData (Under.forget B ⋙ F))
    (q : ProductData (target f F))
    (test : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V],
      IsAbsolutelyIntegrallyClosed V → ∀ b : B ⟶ CommRingCat.of V,
        Descends F ((change f).obj (Under.mk b))) :
    Descends F (Arrow.mk f) :=
  at_base f F (ValuativeDetection.detect (compare f F) p q test
    (ValuativeUnder.forget B hd) (target_descent f F hd) _)

/-- Arc descent tested on absolutely integrally closed valuation domains
of arbitrary rank. The two product hypotheses are on cohomology. -/
public theorem ordinary (hd : DescentAll F)
    (p : ∀ B, ProductData (Under.forget B ⋙ F))
    (q : ∀ {R S : CommRingCat.{u}} (g : R ⟶ S), g.hom.IsArcCover → ProductData (target g F))
    (test : ∀ {V W : CommRingCat.{u}} [IsDomain V] [ValuationRing V],
      IsAbsolutelyIntegrallyClosed V → ∀ g : V ⟶ W, g.hom.IsArcCover → Descends F (Arrow.mk g)) :
    Ordinary F := by
  intro a ha
  refine of_tests a.hom F hd (p _) (q _ ha) ?_
  intro V i d v hv b
  exact test (V := CommRingCat.of V) hv _ (arc a.hom ha (Under.mk b))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDiagram
