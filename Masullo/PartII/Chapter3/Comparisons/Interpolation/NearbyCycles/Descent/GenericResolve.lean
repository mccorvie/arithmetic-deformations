module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericUnit

/-! Complete II.3.8.4.1. Compute a comparison to derived sections on any
termwise injective resolution of the bounded below complex. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
universe u

open CategoryTheory Category DerivedCategory PrimeComparison.FiniteFixed
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive] (K : CochainComplex.Plus C)
local notation "Z" => ComplexShape.up ℤ

/-- From sections taken termwise to derived sections in the unbounded category. -/
@[expose] public def derive :
    Q.obj ((G.mapHomologicalComplex Z).obj K.obj) ⟶
      (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj K :=
  DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app K)

private theorem iso_derive [∀ i, Injective (K.obj.X i)] : IsIso (derive G K) := by
  obtain ⟨j, hj⟩ := K.property
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ K.obj inferInstance
  have hL : L.IsStrictlyGE j := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact hj
  let L' : CochainComplex.Plus (InjectiveObject C) := ⟨L, j, hL⟩
  have : IsIso (G.rightDerivedFunctorPlusUnit.app K) :=
    inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L')))
  unfold derive
  infer_instance

/-- On any bounded below complex of injectives the unit computes
the right derived functor by ordinary application degree by degree. -/
public def deriveIso [∀ i, Injective (K.obj.X i)] :
    Q.obj ((G.mapHomologicalComplex Z).obj K.obj) ≅
      (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj K :=
  have := iso_derive G K
  asIso (derive G K)

variable {K} {I : CochainComplex.Plus C}

private theorem natural (t : K ⟶ I) :
    Q.map ((G.mapHomologicalComplex Z).map t.hom) ≫ derive G I =
      derive G K ≫ (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι).map t := by
  have h := congrArg DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.naturality t)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- The test is independent of the bounded below injective replacement. -/
public theorem resolve_iff (m : ℕ) {A : CochainComplex D ℤ}
    (a : A ⟶ (G.mapHomologicalComplex Z).obj K.obj)
    [∀ i, Injective (I.obj.X i)] (t : K ⟶ I) (ht : QuasiIso t.hom) :
    IsIso ((PrimeComparison.FiniteFixed.derivedReduction m).map (Q.map a ≫ derive G K)) ↔
      QuasiIso ((reduction m).map (a ≫ (G.mapHomologicalComplex Z).map t.hom)) := by
  let F := DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  have : IsIso (DerivedCategory.Plus.Q.map t) := by
    have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map t)) :=
      (isIso_Q_map_iff_quasiIso C _).mpr ht
    exact isIso_of_fully_faithful DerivedCategory.Plus.ι _
  have : IsIso (F.map t) := inferInstanceAs (IsIso
    ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map (DerivedCategory.Plus.Q.map t)))
  have := iso_derive G I
  rw [← isIso_derivedReduction_map_iff,
    ← isIso_comp_right_iff _ ((PrimeComparison.FiniteFixed.derivedReduction m).map (F.map t)),
    ← Functor.map_comp, assoc, ← natural G t, ← assoc, ← Functor.map_comp,
    Functor.map_comp, isIso_comp_right_iff]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
