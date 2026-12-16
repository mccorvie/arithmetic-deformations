module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sections
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology

/-! Complete II.3.8.4.1. Restriction of a single injective resolution
on the big étale site to each small étale site. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
open AlgebraicGeometry CategoryTheory Limits Opposite PrimeComparison.EtaleCoefficients
open Stacks.Cohomology.BiggerSite
universe u

/-- Choose resolutions in the universe shared with the small étale values. -/
public theorem enough :
    EnoughInjectives (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) := by
  have : EssentiallySmall.{u+1} Scheme.{u} := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  infer_instance

variable (X : Scheme.{u})
local notation "i" => Scheme.Etale.forget X
local notation "J" => X.smallEtaleTopology
local notation "G" => (Scheme.Etale.forget X ⋙ Over.forget X)

private theorem dense : (i).LocallyCoverDense (Scheme.etaleTopology.over X) := by
  have h : MorphismProperty.IsMultiplicative (@Etale.{u}) := inferInstance
  have : MorphismProperty.IsStableUnderComposition (@Etale.{u}) := h.toIsStableUnderComposition
  exact Scheme.locallyCoverDense_of_le (P := @Etale.{u}) (Q := @Etale.{u}) X le_rfl

private theorem continuous : (G).IsContinuous J Scheme.etaleTopology.{u} := by
  have := dense X
  have := flat_of_preservesFiniteLimits (i)
  have : (i).IsContinuous J (Scheme.etaleTopology.over X) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((i).coverPreserving_restrictedTopology (Scheme.etaleTopology.over X))
  exact Functor.isContinuous_comp _ _ _ (Scheme.etaleTopology.over X) _

private theorem cocontinuous : (G).IsCocontinuous J Scheme.etaleTopology.{u} := by
  have := dense X
  have : (i).IsCocontinuous J (Scheme.etaleTopology.over X) := by
    change (i).IsCocontinuous ((i).restrictedTopology (Scheme.etaleTopology.over X)) _
    infer_instance
  exact isCocontinuous_comp _ _ _ (Scheme.etaleTopology.over X)

attribute [local instance] continuous cocontinuous

private def restrict :
    Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1} :=
  (G).sheafPushforwardContinuous _ J Scheme.etaleTopology.{u}

private instance additive : (restrict X).Additive := ⟨by intros; rfl⟩

private theorem exact_restrict : (restrict X).PreservesHomology := by
  have : PreservesFiniteColimits (restrict X) :=
    preservesFiniteColimits_sheafPushforwardContinuous J Scheme.etaleTopology.{u} (G) _
  have : PreservesFiniteLimits (restrict X) := by unfold restrict; infer_instance
  infer_instance

private theorem injectives : (restrict X).PreservesInjectiveObjects := by
  have : HasSheafify Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} := inferInstance
  exact @preservesInjectiveObjects_sheafPushforwardContinuous.{u+1} _ _ _ _ J
    Scheme.etaleTopology.{u} (G) (continuous X) (inferInstanceAs (HasSheafify J AddCommGrpCat.{u+1}))
    this inferInstance inferInstance inferInstance inferInstance
    (fun P => inferInstanceAs ((G).op.HasPointwiseLeftKanExtension P))

private def constants (A : AddCommGrpCat.{u+1}) :
    (constantSheaf J _).obj A ≅
      (restrict X).obj ((constantSheaf Scheme.etaleTopology.{u} _).obj A) :=
  ((G).pushforwardContinuousSheafificationCompatibility _ J Scheme.etaleTopology.{u}).app
    ((Functor.const _).obj A)

attribute [local instance] exact_restrict injectives HasDerivedCategory.standard

/-- The big-site resolution computes the small étale value at X.
The identity chart on X evaluates to X itself in the big site. -/
public def valueIso (m : ℕ)
    (I : InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))) :
    DerivedCategory.Q.obj
      ((((sheafToPresheaf Scheme.etaleTopology AddCommGrpCat.{u+1} ⋙
        (evaluation _ _).obj (op X)).mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat) ≅ value X m := by
  let L := (restrict X).mapInjectiveResolution I
  let A := AddCommGrpCat.of (ULift.{u+1} (ZMod m))
  exact modelIso L (identityTerminal X) ≪≫ (derivedSections X).mapIso (constants X A).symm

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big
