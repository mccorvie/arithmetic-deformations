module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Universal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekTypeExactness
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Sheaves

/-! From affine étale charts to the small étale site after a morphism of schemes. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u
variable {X Y : Scheme.{u}} (g : Y ⟶ X)
local notation "D" => Scheme.AffineEtale.topology X

/-- Extend the chart values along the dense inclusion and take inverse image
along the morphism of small étale sites. -/
public def chartInverseImage :
    (X.AffineEtaleᵒᵖ ⥤ Type u) ⥤ Sheaf Y.smallEtaleTopology (Type (u+1)) :=
  (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u+1,u} ⋙
    presheafToSheaf D _ ⋙
    ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous (Type (u+1)) D
      X.smallEtaleTopology).asEquivalence.inverse ⋙
    (smallEtaleBaseChange g).sheafPullback (Type (u+1)) X.smallEtaleTopology Y.smallEtaleTopology

public instance chartInverseImage_lex :
    PreservesFiniteLimits (chartInverseImage g) := by
  have ht : Y.smallEtaleTopology.CoversTop (smallEtaleBaseChange g).obj := by
    intro W
    apply Y.smallEtaleTopology.superset_covering _ (Y.smallEtaleTopology.top_mem W)
    intro Z _ _
    exact ⟨⊤_ X.Etale, ⟨(terminalIsTerminal.isTerminalObj (smallEtaleBaseChange g)).from Z⟩⟩
  have h := Stacks.Sites.LowerShriek.sheafPullback_preservesFiniteLimits_of_coversTop.{u+1}
    (smallEtaleBaseChange g) X.smallEtaleTopology Y.smallEtaleTopology ht
  unfold chartInverseImage
  infer_instance

/-- The module-valued version, with the same scalar ring on both sites. -/
public def chartModules (S : Type u) [CommRing S] :
    (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} S) ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{u+1} S) :=
  letI : HasSheafify D (ModuleCat.{u+1} S) := CrystallineTower.Linear.sheafifyModules.{u+1} D S
  letI : HasSheafify Y.smallEtaleTopology (ModuleCat.{u+1} S) :=
    CrystallineTower.Linear.sheafifyModules.{u+1} Y.smallEtaleTopology S
  letI (U : X.Etaleᵒᵖ) : HasLimitsOfShape
      (StructuredArrow U (Scheme.AffineEtale.Spec X).op) (ModuleCat.{u+1} S) :=
    ModuleCat.hasLimitsOfShape
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.uliftFunctor.{u+1} S) ⋙
    presheafToSheaf D _ ⋙
    ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous (ModuleCat.{u+1} S) D
      X.smallEtaleTopology).asEquivalence.inverse ⋙
    Functor.sheafPullbackConstruction.sheafPullback (smallEtaleBaseChange g)
      _ X.smallEtaleTopology Y.smallEtaleTopology

end Masullo.ADIV.PrimeComparison.HodgeTateCup

/-! Forgetting module structure commutes with changing sites. -/
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory Functor Limits AlgebraicGeometry Stacks.EtaleCohomology


section General
variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [F.IsContinuous J K] (U : A ⥤ B) [J.HasSheafCompose U] [K.HasSheafCompose U]

private def extend_compose
    [(F.sheafPushforwardContinuous A J K).IsEquivalence]
    [(F.sheafPushforwardContinuous B J K).IsEquivalence] :
    sheafCompose J U ⋙ (F.sheafPushforwardContinuous B J K).asEquivalence.inverse ≅
      (F.sheafPushforwardContinuous A J K).asEquivalence.inverse ⋙ sheafCompose K U := by
  let e := (F.sheafPushforwardContinuous A J K).asEquivalence
  let d := (F.sheafPushforwardContinuous B J K).asEquivalence
  apply Functor.fullyFaithfulCancelRight d.functor
  exact isoWhiskerLeft (sheafCompose J U) d.counitIso ≪≫
    isoWhiskerRight e.counitIso.symm (sheafCompose J U)

private def sheafify_compose [HasWeakSheafify K A] [HasWeakSheafify K B]
    [K.PreservesSheafification U] :
    (Functor.whiskeringRight _ _ _).obj U ⋙ presheafToSheaf K B ≅
      presheafToSheaf K A ⋙ sheafCompose K U :=
  sheafComposeNatIso K U (sheafificationAdjunction K A) (sheafificationAdjunction K B)

private def inverse_compose [HasWeakSheafify K A] [HasWeakSheafify K B]
    [K.PreservesSheafification U] [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ B, F.op.HasLeftKanExtension P] [U.PreservesLeftKanExtensions F.op] :
    sheafCompose J U ⋙ F.sheafPullback B J K ≅
      Functor.sheafPullbackConstruction.sheafPullback F A J K ⋙ sheafCompose K U := by
  let b := Functor.sheafPullbackConstruction.sheafPullbackIso F B J K
  let c := Functor.lanCompIsoOfPreserves U F.op
  exact isoWhiskerLeft (sheafCompose J U) b ≪≫
    isoWhiskerLeft (sheafToPresheaf J A) (isoWhiskerRight c.symm (presheafToSheaf K B) ≪≫
      isoWhiskerLeft F.op.lan (sheafify_compose K U))

end General

universe u

section Modules
variable {X Y : Scheme.{u}} (g : Y ⟶ X) (S : Type u) [CommRing S]


attribute [local instance] CrystallineTower.Linear.sheafifyModules

/-- Forgetting module structure preserves the sheaf condition on a small étale site. -/
public theorem compose_forget {C : Type (u+1)} [Category.{u} C]
    (J : GrothendieckTopology C) : J.HasSheafCompose (forget (ModuleCat.{u+1} S)) :=
  hasSheafCompose_of_preservesLimitsOfSize (J := J) (F := (forget (ModuleCat.{u+1} S)))

private theorem forget_sheafification {C : Type (u+1)} [Category.{u} C]
    (J : GrothendieckTopology C) : J.PreservesSheafification (forget (ModuleCat.{u+1} S)) := by
  have h (Z : C) : PreservesColimitsOfShape (J.Cover Z)ᵒᵖ (forget (ModuleCat.{u+1} S)) :=
    comp_preservesColimitsOfShape (forget₂ (ModuleCat.{u+1} S) AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
  have l (P : MulticospanShape.{u+1,u+1}) :
      HasLimitsOfShape (WalkingMulticospan P) (ModuleCat.{u+1} S) := ModuleCat.hasLimitsOfShape
  infer_instance

attribute [local instance] compose_forget forget_sheafification

private theorem forget_kan :
    (forget (ModuleCat.{u+1} S)).PreservesLeftKanExtensions (smallEtaleBaseChange g).op := by
  have : PreservesFilteredColimitsOfSize.{u,u+1} (forget AddCommGrpCat.{u+1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u+1,u+1,u,u+1} _
  have h (Z : Y.Etaleᵒᵖ) :
      PreservesColimitsOfShape (CostructuredArrow (smallEtaleBaseChange g).op Z) (forget (ModuleCat.{u+1} S)) :=
    comp_preservesColimitsOfShape (forget₂ (ModuleCat.{u+1} S) AddCommGrpCat.{u+1}) (forget AddCommGrpCat.{u+1})
  intro P
  infer_instance

/-- Underlying sheaves of sets, without changing the site. -/
@[expose] public def underlyingSheaf (Y : Scheme.{u}) :
    Sheaf Y.smallEtaleTopology (ModuleCat.{u+1} S) ⥤ Sheaf Y.smallEtaleTopology (Type (u+1)) :=
  letI := compose_forget S Y.smallEtaleTopology
  sheafCompose Y.smallEtaleTopology (forget (ModuleCat.{u+1} S))

/-- Forgetting after extension as sheaves of modules gives the same
functor as first forgetting on affine charts and extending as sheaves
of sets. The comparison is natural in the whole diagram. -/
public def chartUnderlying :
    (Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{u} S)) ⋙ chartInverseImage g ≅
      chartModules g S ⋙ underlyingSheaf S Y := by
  let D := Scheme.AffineEtale.topology X
  let J := X.smallEtaleTopology
  let K := Y.smallEtaleTopology
  let U := forget (ModuleCat.{u+1} S)
  letI := forget_kan g S
  letI (V : X.Etaleᵒᵖ) : HasLimitsOfShape
      (StructuredArrow V (Scheme.AffineEtale.Spec X).op) (ModuleCat.{u+1} S) :=
    ModuleCat.hasLimitsOfShape
  let e := sheafify_compose D U
  let f := extend_compose (Scheme.AffineEtale.Spec X) D J U
  let h := inverse_compose (smallEtaleBaseChange g) J K U
  let q := ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous
    (Type (u+1)) D J).asEquivalence.inverse
  let r := ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous
    (ModuleCat.{u+1} S) D J).asEquivalence.inverse
  let p := (smallEtaleBaseChange g).sheafPullback (Type (u+1)) J K
  exact isoWhiskerLeft ((Functor.whiskeringRight _ _ _).obj (ModuleCat.uliftFunctor.{u+1,u} S))
    (isoWhiskerRight e (q ⋙ p) ≪≫
      isoWhiskerLeft (presheafToSheaf D (ModuleCat.{u+1} S))
        (isoWhiskerRight f p ≪≫ isoWhiskerLeft r h))

end Modules
end Masullo.ADIV.PrimeComparison.HodgeTateCup
