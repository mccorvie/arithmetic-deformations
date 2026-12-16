module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartCommon
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Comparison of the derived chart limits by the units from an injective replacement. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard openLimits chartEnough chartAdd chartConst
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
universe u
variable {C : Type u} [SmallCategory C] {R S : Type u} [CommRing R] [CommRing S] (q : R →+* S)
local notation "W" => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.restrictScalars q)
local notation "Q₀" => HomotopyCategory.Plus.quotient _

/-- The derived chart unit is invertible on complexes of injective diagrams. -/
theorem chartUnit_isIso (X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R))
    (hX : ∀ n, Injective (X.obj.X n)) : IsIso (chartUnit X) := by
  have (n : ℤ) : Injective (((Q₀).obj X).obj.as.X n) := hX n
  let L := lim (J := C) (C := ModuleCat.{u+1} R)
  let Y := (Q₀).obj X
  have hi := L.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic Y
    (fun n => L.rightAcyclic_of_injective (Y.obj.as.X n))
  exact inferInstanceAs (IsIso ((quotientCompQhIso (ModuleCat.{u+1} R)).inv.app
    ((L.mapHomologicalComplex (.up ℤ)).obj X.obj) ≫ Plus.ι.map (L.rightDerivedFunctorPlusUnith.app Y)))

/-- Scalar restriction preserves invertibility of this unit. -/
theorem chartUnit_restrict (X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} S))
    [IsIso (chartUnit X)] : IsIso (chartUnit ((W).mapCochainComplexPlus.obj X)) := by
  have hi : IsIso (chartLimitRestriction q X) := by
    have : (ModuleCat.restrictScalars.{u+1} q).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} q).isRightAdjoint
    let e := preservesLimitNatIso (J := C) (ModuleCat.restrictScalars.{u+1} q)
    exact inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex e (.up ℤ)).inv.app X.obj))
  rw [← isIso_comp_right_iff _ (chartLimitScalars q X).hom, chartUnit_scalars]
  infer_instance

/-- A replacement on which the ordinary chart sections calculate derived sections. -/
theorem exists_chartReplacement (X : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)) :
    ∃ (I : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)) (j : X ⟶ I),
      IsIso (chartLimitMap j) ∧ IsIso (chartUnit I) := by
  obtain ⟨n, hn⟩ := X.property
  obtain ⟨J, i, hi, hinj, hj⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective X.obj n
  let Y : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R) := ⟨J, n, hj⟩
  exact ⟨Y, ObjectProperty.homMk i, chartLimitMap_isIso _ hi, chartUnit_isIso Y hinj⟩

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
