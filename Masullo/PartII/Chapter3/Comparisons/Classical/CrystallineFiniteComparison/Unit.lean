module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Model
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenForms
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.AffineDeRhamSectionsComplex

/-!
The canonical connection on the structure crystal kills the unit.
Consequently its extended differential on a tensor with first factor 1
is exactly the crystalline exterior differential.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open AffineConnection AffineOverAffineCrystallineThickening
open scoped TensorProduct

universe u

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

variable {S : GlobalCrystallineSituation.{u}}
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)

/-- The section 1 of the unit crystal. -/
@[expose] public def unitSection (B : CrystallineThickening S) : (O).val.obj (op B) :=
  (1 : S.crysFormRing B.obj)

/-- The two pullbacks appearing in the connection formula both send 1 to 1. -/
public theorem restrict_unit {B B' : CrystallineThickening S} (k : B ⟶ B') :
    crysSiteRestrict O k (unitSection B') = unitSection B :=
  map_one (structurePresheaf S |>.map k.op).hom

/-- The canonical connection, computed from the diagonal, annihilates 1. -/
public theorem connection_unit (B : CrystallineThickening S)
    (he : Function.Bijective (crysExtensionSectionsMap O B)) :
    connection he (unitSection B) = 0 := by
  rw [connection_apply, connectionDifference_apply, restrict_unit, restrict_unit, sub_self, map_zero]

/-- Tensoring a crystalline exterior form with 1 in the unit crystal. -/
@[expose] public def tensorUnit (B : CrystallineThickening S) (n : ℕ) :
    (⋀[S.crysFormRing B.obj]^n ((S.crysDifferentials).obj (op B.obj))) ≃ₗ[S.crysFormRing B.obj]
    ((O).val.obj (op B) ⊗[S.crysFormRing B.obj]
      ⋀[S.crysFormRing B.obj]^n ((S.crysDifferentials).obj (op B.obj))) :=
  (TensorProduct.lid (S.crysFormRing B.obj)
    ↥(⋀[S.crysFormRing B.obj]^n ((S.crysDifferentials).obj (op B.obj)))).symm

/-- The tensor identifications are natural already before sheafification. -/
public theorem tensorUnit_natural {B B' : CrystallineThickening S} (k : B ⟶ B') (n : ℕ)
    (x : ⋀[S.crysFormRing B'.obj]^n ((S.crysDifferentials).obj (op B'.obj))) :
    restrictForms O k n (tensorUnit B' n x) = tensorUnit B n (S.crysFormMap k.hom x) := by
  refine (restrictForms_tmul O k n (unitSection B') x).trans ?_
  rw [restrict_unit]
  rfl

/-- At the unit the connection differential agrees with the exterior differential. -/
public theorem tensorUnit_d (B : AffineOverAffineCrystallineThickening S) (n : ℕ)
    (x : ⋀[S.crysFormRing B.obj.obj]^n ((S.crysDifferentials).obj (op B.obj.obj))) :
    extDiff B.top_le_preimage_baseOpen B.isAffineOpen_baseOpen
        (bijective_crysExtensionSectionsMap_affine hO B) n (tensorUnit B.obj n x) =
      tensorUnit B.obj (n+1) ((crysDeRhamComplex S).differential n B.obj.obj x) := by
  refine (extDiff_tmul _ _ _ n (unitSection B.obj) x).trans ?_
  rw [ringConnection_apply, connection_unit, map_zero, map_zero, zero_add]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
