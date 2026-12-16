module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DualChange
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Dual restrictions of cartesian modules in Complete I.3.5.6.1. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open CategoryTheory ModuleCat Module
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] (r : A →+* B)
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} B} (v : M ⟶ (restrictScalars r).obj N)

theorem baseChange_iff :
    letI := r.toAlgebra
    letI : Module A N := Module.compHom N r
    letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange B (show M →ₗ[A] N from v.hom) ↔
      IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm v) := by
  let := r.toAlgebra
  let : Module A N := Module.compHom N r
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e := (extendRestrictScalarsAdj r).homEquiv M N
  constructor
  · intro h
    let w : (extendScalars r).obj M ⟶ N := ModuleCat.ofHom (X := B ⊗[A] M) (Y := N) h.equiv.toLinearMap
    have hw : w = e.symm v := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact ModuleCat.hom_ext (LinearMap.ext fun m => by
        change h.equiv ((1 : B) ⊗ₜ[A] m) = (v m : N)
        rw [h.equiv_tmul, one_smul]
        rfl)
    rw [← hw]
    exact (ConcreteCategory.isIso_iff_bijective w).mpr h.equiv.bijective
  · intro h
    apply IsBaseChange.of_equiv (asIso (e.symm v)).toLinearEquiv
    intro m
    exact congrArg (fun w => w m) (e.apply_symm_apply v)


/-- Pullback of a linear functional along the given cartesian restriction. -/
def dualMove (hv : IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm v)) :
    ModuleCat.of A (Dual A M) ⟶ (restrictScalars r).obj (ModuleCat.of B (Dual B N)) :=
  letI := r.toAlgebra
  letI : Module A N := Module.compHom N r
  letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ModuleCat.ofHom ((baseChange_iff r v).mpr hv).toDual

theorem dualMove_apply (hv : IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm v))
    (y : Dual A M) (m : M) :
    (show Dual B N from dualMove r v hv y) (v m) = r (y m) := by
  let := r.toAlgebra
  let : Module A N := Module.compHom N r
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ((baseChange_iff r v).mpr hv).toDual_comp_apply y m

theorem dualMove_cartesian (hv : IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm v))
    [Module.Finite A M] [Module.Projective A M] :
    IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm (dualMove r v hv)) := by
  let := r.toAlgebra
  let : Module A N := Module.compHom N r
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (baseChange_iff r (dualMove r v hv)).mp
    (dual_baseChange ((baseChange_iff r v).mpr hv))

theorem dualMove_ext (hv : IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm v))
    {a b : Dual B N} (h : ∀ x : M, a (v x) = b (v x)) : a = b := by
  let := r.toAlgebra
  let : Module A N := Module.compHom N r
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ((baseChange_iff r v).mpr hv).algHom_ext a b h

end Masullo.ADII.Scholze.TaylorCrystal
