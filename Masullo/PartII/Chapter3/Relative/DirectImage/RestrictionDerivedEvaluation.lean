module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFubini
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. Derived totals at each individual smooth test. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits
universe u v

variable {A : Type u} [CommRing A] {C : Type v} [Category.{u} C] {D : Type} [SmallCategory D]

section
variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{u} B]
    [∀ (J : Type u), HasExactColimitsOfShape (Discrete J) B]

private theorem evaluation_injective (x : C) :
    ((evaluation C B).obj x).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint B x).PreservesMonomorphisms := by
    constructor
    intro M N f hf
    have happ (y : C) : Mono (((evaluationLeftAdjoint B x).map f).app y) := by
      let η : (Discrete.functor fun _ : x ⟶ y => M) ⟶
          (Discrete.functor fun _ : x ⟶ y => N) := Discrete.natTrans fun _ => f
      have (j : Discrete (x ⟶ y)) : Mono (η.app j) := hf
      have : Mono η := NatTrans.mono_of_mono_app η
      exact Limits.colim.map_mono' η
        (colimit.isColimit (Discrete.functor fun _ : x ⟶ y => M))
        (colimit.isColimit (Discrete.functor fun _ : x ⟶ y => N))
        (((evaluationLeftAdjoint B x).map f).app y)
        (fun j => by
          cases j with
          | mk α => exact Limits.Sigma.ι_comp_desc _ α)
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight B x)

end

private theorem curry_equivalence :
    (Functor.curry : (C × D ⥤ ModuleCat.{u} A) ⥤ _).IsEquivalence :=
  Functor.currying.isEquivalence_inverse

attribute [local instance] curry_equivalence
attribute [local instance] fibreLimit_zero

/-- The complex of partial limits is termwise injective on the chart category. -/
public theorem totals_injective {X : C × D ⥤ ModuleCat.{u} A}
    (I : InjectiveResolution X) (n : ℕ) :
    Injective ((fibreLimit C D A).obj (I.cocomplex.X n)) := by
  let E := ModuleCat.{u} A
  let adj := (constLimAdj (J := D) (C := E)).whiskerRight C
  have : Injective (Functor.curry.obj (I.cocomplex.X n)) :=
    Functor.curry.injective_obj_of_injective (I.injective n)
  exact adj.map_injective _ this

/-- Restriction of the chosen resolution to one chart is an injective
resolution in the simplex and precision variables. Thus its ordinary limit
computes exactly the derived total used at this test. -/
public theorem totals_at_chart {X : C × D ⥤ ModuleCat.{u} A}
    (I : InjectiveResolution X) (x : C) :
    let E := (evaluation C (ModuleCat.{u} A)).obj x
    let K := ((fibreLimit C D A).mapHomologicalComplex _).obj I.cocomplex
    ∃ J : InjectiveResolution ((Functor.curry.obj X).obj x),
      (E.mapHomologicalComplex _).obj K = (lim.mapHomologicalComplex _).obj J.cocomplex := by
  let F := (Functor.curry : (C × D ⥤ ModuleCat.{u} A) ⥤ _) ⋙ (evaluation _ _).obj x
  have : ((evaluation C (D ⥤ ModuleCat.{u} A)).obj x).PreservesInjectiveObjects :=
    evaluation_injective x
  have : F.Additive := ⟨by intros; rfl⟩
  let J : InjectiveResolution (F.obj X) :=
    { cocomplex := (F.mapHomologicalComplex _).obj I.cocomplex
      ι := (HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app X ≫
        (F.mapHomologicalComplex _).map I.ι
      injective := fun n => F.injective_obj_of_injective (I.injective n) }
  exact ⟨J, rfl⟩

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
