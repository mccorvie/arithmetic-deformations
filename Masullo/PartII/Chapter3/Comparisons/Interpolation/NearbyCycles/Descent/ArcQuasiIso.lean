module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcIsomorphism
public import Mathlib.Algebra.Homology.Functor

/-! Complete II.3.8.4.1. Passing from pointwise quasi-isomorphisms
on products of cells to a quasi-isomorphism of sheaf complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti HomologicalComplex
universe u


private theorem mapped_iff {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (S : C ⥤ D) [S.Additive] [S.PreservesHomology] {X Y : ShortComplex C} (f : X ⟶ Y) :
    ShortComplex.QuasiIso (S.mapShortComplex.map f) ↔
      IsIso (S.map (ShortComplex.homologyMap f)) := by
  rw [ShortComplex.quasiIso_iff]
  exact (MorphismProperty.isomorphisms D).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app (Arrow.mk f))

variable (p : ℕ) [Fact p.Prime]
variable [HasSheafify (topology.{u} p) AddCommGrpCat.{u+1}]

/-- A quasi-isomorphism on products of cells becomes a quasi-isomorphism
after sheafification. Products include the empty one. -/
public theorem quasiIso_of_products {I : Type*} {c : ComplexShape I}
    {K L : HomologicalComplex (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) c} (f : K ⟶ L)
    (h : ∀ (ι : Type u) (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsCell p (A i)],
      QuasiIso ((((evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj
        (op (op (CommRingCat.of (∀ i, A i))))).mapHomologicalComplex c).map f)) :
    QuasiIso (((presheafToSheaf (topology p) AddCommGrpCat.{u+1}).mapHomologicalComplex c).map f) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff]
  let r := (shortComplexFunctor _ c j).map f
  apply (mapped_iff (presheafToSheaf (topology p) AddCommGrpCat.{u+1}) r).mpr
  apply iso_of_products
  intro ι A _ _
  let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj (op (op (CommRingCat.of (∀ i, A i))))
  exact (mapped_iff E r).mp ((quasiIsoAt_iff _ j).mp ((quasiIso_iff _).mp (h ι A) j))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
