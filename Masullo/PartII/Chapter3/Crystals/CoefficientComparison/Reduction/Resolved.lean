module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Factorial
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Charts
public import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Comparing resolved coefficient diagrams

ADIV v1, Corollary 4.1.5, p. 21. The actual global resolutions used to
take limits give complexes on the chart category before taking limits.
Their comparison can also be expressed using the roofs of ChainComparison.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {C : Type u} [SmallCategory C] {A : Type u} [CommRing A]
    {P : C ⥤ ModuleCat.{u} A} (J : InjectiveResolution P)

private def singleEval :
    P ⋙ CochainComplex.singleFunctor _ 0 ≅ ((CochainComplex.singleFunctor _ 0).obj P).asFunctor :=
  NatIso.ofComponents (fun i =>
    ((singleMapHomologicalComplex ((evaluation _ (ModuleCat.{u} A)).obj i) (.up ℤ) 0).app P).symm)
    (by
      intro i j g
      ext n : 1
      by_cases hn : n = 0
      · subst n
        rfl
      exact (isZero_single_obj_X (.up ℤ) 0 (P.obj i) n hn).eq_of_src _ _)

/-- The augmentation of the global diagram resolution, as an isomorphism
of derived-valued functors on the indexing category. -/
def resolutionDiagramIso :
    P ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} A) 0 ≅
      J.cochainComplex.asFunctor ⋙ DerivedCategory.Q := by
  let m := Functor.whiskerRight (complexOfFunctorsToFunctorToComplex.map J.ι') DerivedCategory.Q
  have : IsIso m := by
    apply (NatTrans.isIso_iff_isIso_app m).mpr
    intro i
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_iff_evaluation J.ι').mp inferInstance i)
  let e := asIso m
  exact Functor.isoWhiskerRight (singleEval (P := P)) DerivedCategory.Q ≪≫ e

/-- Compare the two actual resolutions on charts using the prescribed
pointwise reduction of the coefficient map. -/
theorem resolved_chainComparison (G : GlobalPrism A) {N : C ⥤ ModuleCat.{u} (A ⧸ G.I)}
    (K : InjectiveResolution N) (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ N)
    (h : ∀ i, IsIso (liftReduction (G := G) (k.app i))) :
    ChainComparison G J.cochainComplex.asFunctor K.cochainComplex.asFunctor := by
  obtain ⟨e, _⟩ := lift_diagram G k h
  exact (chainComparison_iff G _ _).mpr
    ⟨Functor.isoWhiskerRight (resolutionDiagramIso J).symm (derivedReduction G) ≪≫
      e ≪≫ resolutionDiagramIso K⟩

end
end Masullo.ADIV.CoefficientReduction
