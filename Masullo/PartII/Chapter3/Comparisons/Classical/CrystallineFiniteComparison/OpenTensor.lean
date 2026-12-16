module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.GeometricStep
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Tensor

/-! Base change of the structure coefficient on the restricted affine thickenings. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

variable {S T : GlobalCrystallineSituation.{u}} [IsAffine S.S.scheme] [IsAffine T.S.scheme]
  (A : CrystallineThickening S) {R L : Type u} [CommRing R] [CommRing L]
  (e : R ≃+* Γ(S.S.scheme, ⊤)) (U : A.obj.thickening.target.scheme.Opens)

/-- The affine crystalline object attached to a chart in the ambient scheme. -/
@[expose] def chartThickening (hU : IsAffineOpen U) : AffineOverAffineCrystallineThickening S :=
  ⟨A.restrictOpen U, hU, ⊤, isAffineOpen_top _, le_top⟩

local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)

/-- The equivalence on a chart, sending a PD form to its tensor with the unit. -/
@[expose] def chartTensor (hU : IsAffineOpen U) (d : ℕ) :
    (ModuleCat.uliftFunctor.{u+1,u} R).obj (pdTerm (A.obj.restrictOpen U) e d) ≅
      (ModuleCat.restrictScalars.{u+1} e.toRingHom).obj
        ((Model.forms O d).obj.obj (op (A.restrictOpen U))) :=
  tensorIso (chartThickening A U hU) e d

variable (σ : SiteChange S T) {B : CrystallineThickening T}
  (a : (smallChangeBase S T σ.base σ.fibre σ.comm).obj A ⟶ B)
  (V : B.obj.thickening.target.scheme.Opens) (e' : L ≃+* Γ(T.S.scheme, ⊤))

/-- In the affine chart presentation, pullback by the actual morphism
of restricted thickenings followed by sheafified change of site yields
the action on PD forms, including the structure coefficient. -/
theorem chartTensor_pull (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ a.hom.targetHom.hom ⁻¹ᵁ V) (d : ℕ) (x : pdTerm (B.obj.restrictOpen V) e' d) :
    (sheafMap σ d).hom.app (op (A.restrictOpen U))
      (((Model.forms O' d).obj.map (openArrow σ A a U V h).op)
        ((chartTensor B e' V hV d).hom (ULift.up x))) =
    (chartTensor A e U hU d).hom (ULift.up (openAction σ A a U V e e' h d x)) :=
  tensorIso_pull (chartThickening A U hU) e σ e' (chartThickening B V hV)
    (openArrow σ A a U V h) d x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
