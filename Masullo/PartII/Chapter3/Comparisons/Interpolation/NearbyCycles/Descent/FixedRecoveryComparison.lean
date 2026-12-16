module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryCoefficient
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoverySingle

/-! Complete II.3.8.4.1. Equivariant comparison with total cochains
on an injective sheaf resolution. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite HomologicalComplex CochainComplex Generic ArcResolution
open AlgebraicTopology
attribute [local instance] AffineCris.cochainSigns
universe u

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u+1}]
    (M : Cᵒᵖ ⥤ AddCommGrpCat.{u+1})
    (I : InjectiveResolution ((presheafToSheaf J _).obj M))
    (S : SimplexCategory ⥤ Cᵒᵖ)

/-- The canonical cochain map from alternating cochains to total
cochains of the chosen injective resolution. -/
public def comparison :
    (alternatingCofaceMapComplex _).obj (S ⋙ M) ⟶
      (totalCochains _).obj (S ⋙ (underlying J M I).asFunctor) :=
  singleEdge S M ≫ (totalCochains _).map (recover J M I S)

/-- It suffices to recover the coefficients after derived reduction
on each simplex, even if the original presheaf takes nondivisible values. -/
public theorem comparison_mod (m : ℕ) (hm : m ≠ 0)
    (h : ∀ a, QuasiIso ((modCoefficients m).map ((recover J M I S).app a))) :
    QuasiIso ((modCoefficients m).map (comparison J M I S)) := by
  unfold comparison
  rw [Functor.map_comp]
  have := mod_quasi m _ (singleEdge_quasi S M)
  have := recover_total J M I S m hm h
  infer_instance

variable (g : M ⟶ M) (v : InjectiveResolution.Hom I I ((presheafToSheaf J _).map g))

private theorem square :
    restrictMap S ((single₀ _).map g) ≫ recover J M I S =
      recover J M I S ≫ restrictMap S (lifted J M I v.hom) := by
  have e := congrArg (fun f ↦ restrictMap S f) (unit_natural J M I g v)
  exact e

/-- Endomorphisms lifted to the resolution commute with the comparison
as actual cochain maps. -/
public theorem comparison_natural :
    (alternatingCofaceMapComplex _).map (Functor.whiskerLeft S g) ≫ comparison J M I S =
      comparison J M I S ≫ (totalCochains _).map (restrictMap S (lifted J M I v.hom)) := by
  unfold comparison
  rw [← Category.assoc, singleEdge_natural, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, square J M I S g v]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
