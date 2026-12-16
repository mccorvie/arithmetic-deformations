module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Sections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldSheaves

/-! Complete II.3.8.4.1. Derived constant coefficients at a geometric point. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Fields

open AlgebraicGeometry CategoryTheory PrimeComparison.EtaleCoefficients
universe u

private def derivedEquivalence {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (G : C ⥤ D) [G.Additive] [G.IsEquivalence] (M : C) :
    (derivedValue G).obj M ≅ (DerivedCategory.singleFunctor D 0).obj (G.obj M) := by
  let I := InjectiveResolution.of M
  let e := ComplexShape.embeddingUpNat
  let a := (G.mapHomologicalComplex (.up ℕ)).map I.ι
  let b := HomologicalComplex.extendMap a e
  have : QuasiIso a := by unfold a; infer_instance
  have : QuasiIso b := (HomologicalComplex.quasiIso_extendMap_iff a e).mpr this
  exact (resolutionIso G I).symm ≪≫ (asIso (DerivedCategory.Q.map b)).symm ≪≫
    DerivedCategory.Q.mapIso ((e.extendFunctor D).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex G (.up ℕ) 0).app M) ≪≫
      HomologicalComplex.extendSingleIso e (G.obj M) 0 0 rfl)

attribute [local instance] HasDerivedCategory.standard enoughInjectives
variable (k : Type u) [Field k] [IsSepClosed k]
local notation "X" => Spec (CommRingCat.of k)

/-- Constants on a separably closed field have no higher étale cohomology. -/
public def constantIso (M : AddCommGrpCat.{u+1}) :
    (derivedSections X).obj ((constantSheaf (X).smallEtaleTopology AddCommGrpCat.{u+1}).obj M) ≅
      (DerivedCategory.singleFunctor AddCommGrpCat.{u+1} 0).obj M := by
  let G := sections X (Scheme.Etale.mk (𝟙 X))
  have hG : G.IsEquivalence :=
    Stacks.EtaleCohomology.isEquivalence_sheafSections_final_of_isSepClosed k AddCommGrpCat.{u+1}
  let adj := constantSheafAdj (X).smallEtaleTopology AddCommGrpCat.{u+1} (identityTerminal X)
  have := Stacks.EtaleCohomology.isEquivalence_sheafSections_final_of_isSepClosed k AddCommGrpCat.{u+1}
  have := adj.isEquivalence_left_of_isEquivalence_right
  exact derivedEquivalence G _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (asIso (adj.unit.app M)).symm

end Masullo.ADIV.Interpolation.NearbyCycles.Fields
