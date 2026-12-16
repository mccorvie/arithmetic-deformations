module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeDetection
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeCover
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeGluing
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import Mathlib.Algebra.Category.Ring.Colimits

/-! Complete II.3.8.4.1. Testing maps of nonnegative cochain complexes
on absolutely integrally closed valuation domains over a given ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
universe u


open CategoryTheory Limits ValuativeBoolean ArcHigher HomologicalComplex
universe v

variable {B : CommRingCat.{u}}
    {F G : Under B ⥤ CochainComplex AddCommGrpCat.{v} ℕ}

local notation "H" n:arg => homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n

/-- Čech descent for covers tested by valuation domains of all ranks. -/
@[expose] public def VDescent (F : Under B ⥤ CochainComplex AddCommGrpCat.{v} ℕ) : Prop :=
  ∀ (R S : Under B) (a : R ⟶ S), a.right.hom.IsVCover → Descends F (Arrow.mk a)

/-- The cohomology groups have finite gluing and the expected ultrafilter germs
on products of absolutely integrally closed valuation domains. -/
@[expose] public def ProductData (F : Under B ⥤ CochainComplex AddCommGrpCat.{v} ℕ) : Prop :=
  ∀ {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, ValuationRing (A i)], (∀ i, IsAbsolutelyIntegrallyClosed (A i)) →
    ∀ (b : B ⟶ CommRingCat.of (∀ i, A i)) (n : ℕ), LocalData A b (F ⋙ H n)

variable (f : F ⟶ G) (pf : ProductData F) (pg : ProductData G)
    (test : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V],
      IsAbsolutelyIntegrallyClosed V →
        ∀ b : B ⟶ CommRingCat.of V, QuasiIso (f.app (Under.mk b)))

include pf pg test in
/-- A comparison on valuation domains extends to arbitrary products, even
when maps out of those products need not factor through a coordinate. -/
public theorem products {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]
    [∀ i, IsDomain (A i)] [∀ i, ValuationRing (A i)]
    (ha : ∀ i, IsAbsolutelyIntegrallyClosed (A i)) (b : B ⟶ CommRingCat.of (∀ i, A i)) :
    QuasiIso (f.app (Under.mk b)) := by
  apply (quasiIso_iff _).mpr
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine product_iso A b (Functor.whiskerRight f (H n)) (pf A ha b n) (pg A ha b n) ?_
  intro U
  let T := (∀ i, A i) ⧸ ideal A U
  have : ValuationRing T := quotient_valuationRing A U
  have h := test T (quotient_aic A U ha) (b ≫ quotient A U)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp h n)

include pf pg test in
/-- A comparison of complexes satisfying v-descent and the product conditions
is detected by absolutely integrally closed valuation domains of arbitrary rank. -/
public theorem detect (hf : VDescent F) (hg : VDescent G) (R : Under B) :
    QuasiIso (f.app R) := by
  refine of_covers f (fun X ↦ ?_) R
  obtain ⟨ι, A, c, d, v, ha, g, h⟩ := ValuativeCover.exists_cover X.right
  let b := X.hom ≫ CommRingCat.ofHom g
  let a : X ⟶ Under.mk b := Under.homMk (CommRingCat.ofHom g) rfl
  exact ⟨_, a, hf _ _ a h, hg _ _ a h, products f pf pg test A ha b⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
