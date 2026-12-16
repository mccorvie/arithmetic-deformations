module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftFixed
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Total

/-! Complete II.3.8.4.1. The integral map from alternating cochains
of tilted locally constant functions into completed fixed points. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open CategoryTheory Coherent CochainComplex PrimeComparison ArtinSchreier
universe u

variable (p : Nat.Primes) [Fact p.val.Prime] {X : CosimplicialObject CommRingCat.{u}}

/-- The source consists of alternating cochains of locally constant
integers on the reduction of the Laurent rings. -/
@[expose] public def constants (X : CosimplicialObject CommRingCat.{u}) :
    CochainComplex AddCommGrpCat.{u+1} ℤ :=
  (alternate _).obj (X ⋙ Sharp.modFunctor p.val ⋙ Sharp.functions (ULift.{u+1} (ZMod 0)))

/-- Evaluation simplex by simplex, with the universe lift in the target. -/
@[expose] public def cochainMap (X : CosimplicialObject CommRingCat.{u}) :
    constants p X ⟶ cochains.obj ((X ⋙ completion p.val) ⋙ upper) :=
  (alternate _).map (Functor.whiskerLeft X (lift p.val))

variable (φ : X ⟶ X)

private theorem lift_comm (hp : (reduced p).map φ = power p X) :
    Functor.whiskerLeft X (lift p.val) ≫ Functor.whiskerRight φ (groups p.val) =
      Functor.whiskerLeft X (lift p.val) := by
  apply NatTrans.ext
  funext a
  apply lift_fixed
  intro x
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (NatTrans.congr_app hp a)) x

/-- Every evaluated function is fixed, already as a cochain. -/
public theorem cochainMap_fixed (hp : (reduced p).map φ = power p X) :
    cochainMap p X ≫ cochains.map (Functor.whiskerRight (action p φ) upper) =
      cochainMap p X := by
  have h := congrArg (alternate _).map (lift_comm p φ hp)
  rw [Functor.map_comp] at h
  exact h

/-- The integral fibre of one minus the completed action. -/
@[expose] public def completedFixed : CochainComplex AddCommGrpCat.{u+1} ℤ :=
  mappingCocone (𝟙 _ - cochains.map (Functor.whiskerRight (action p φ) upper))

/-- The fixed-point comparison uses the zero homotopy because the
preceding equality holds strictly. -/
public def toFixed (hp : (reduced p).map φ = power p X) :
    constants p X ⟶ completedFixed p φ :=
  mappingCocone.lift _ (cochainMap p X) 0 (by
    have h : cochainMap p X ≫
        (𝟙 _ - cochains.map (Functor.whiskerRight (action p φ) upper)) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, cochainMap_fixed p φ hp, sub_self]
    simp [h])

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
