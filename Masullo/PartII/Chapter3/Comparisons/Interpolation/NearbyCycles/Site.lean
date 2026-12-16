module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Sections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose

/-! Complete II.3.8.4.1. Transport of the integral sections along the
isomorphism of generic fibres obtained by changing the order of completion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard

universe u
variable {X Y : Scheme.{u}}

private def baseId (X : Scheme.{u}) :
    smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale := by
  let F := smallEtaleBaseChange (𝟙 X)
  have : F.IsEquivalence :=
    Stacks.Etale.etalePullback_isEquivalence_of_surjective_isClosedImmersion (𝟙 X)
      (fun x => ⟨x, rfl⟩)
  apply Functor.fullyFaithfulCancelRight F
  exact (smallEtaleBaseChangeComp (𝟙 X) (𝟙 X)).symm ≪≫
    eqToIso (congrArg smallEtaleBaseChange (Category.id_comp (𝟙 X))) ≪≫ F.leftUnitor.symm

private def push (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} :=
  (smallEtaleBaseChange f).sheafPushforwardContinuous _
    Y.smallEtaleTopology X.smallEtaleTopology

private def push_cancel (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 _) :
    push f ⋙ push g ≅ 𝟭 _ := by
  let e := (smallEtaleBaseChangeComp f g).symm ≪≫
    eqToIso (congrArg smallEtaleBaseChange h) ≪≫ baseId X
  exact Functor.sheafPushforwardContinuousComp' e AddCommGrpCat.{u+1}
    X.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology ≪≫
    Functor.sheafPushforwardContinuousId _ _

private def siteEquiv (e : X ≅ Y) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1} ≌
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} :=
  CategoryTheory.Equivalence.mk (push e.hom) (push e.inv) (push_cancel _ _ e.hom_inv_id).symm
    (push_cancel _ _ e.inv_hom_id)

private def pushConstants (e : X ≅ Y) :
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1} ⋙ (siteEquiv e).functor ≅
      constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u+1} := by
  have h := (identityTerminal X).isTerminalObj (smallEtaleBaseChange e.inv) _
  exact Adjunction.leftAdjointUniq
    ((constantSheafAdj X.smallEtaleTopology _ (identityTerminal X)).comp
      (siteEquiv e).toAdjunction)
    (constantSheafAdj Y.smallEtaleTopology _ h)

/-- Integral derived étale sections agree along an isomorphism of schemes.
The equivalence takes the constant sheaf to the constant sheaf and carries
an injective resolution to one evaluated on the corresponding terminal chart. -/
public theorem sections_iso (e : X ≅ Y) :
    Nonempty (integralSections X ≅ integralSections Y) := by
  have := enoughInjectives X
  let A := AddCommGrpCat.of (ULift.{u+1} ℤ)
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).obj A
  let I : InjectiveResolution F := InjectiveResolution.of _
  let U := (siteEquiv e).functor
  have : U.Additive := ⟨by intros; rfl⟩
  have : U.PreservesHomology := by infer_instance
  have : U.PreservesInjectiveObjects := by infer_instance
  let J := U.mapInjectiveResolution I
  have h := (identityTerminal Y).isTerminalObj (smallEtaleBaseChange e.hom) _
  exact ⟨(modelIso I h).symm ≪≫ modelIso J (identityTerminal Y) ≪≫
    (derivedSections Y).mapIso ((pushConstants e).app A)⟩

end Masullo.ADIV.Interpolation.NearbyCycles
