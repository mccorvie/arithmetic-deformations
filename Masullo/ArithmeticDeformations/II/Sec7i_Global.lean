module

public import Masullo.ArithmeticDeformations.II.Sec7i_BarBaseEdge
import Mathlib.Algebra.Homology.Functor
import Masullo.ArithmeticDeformations.II.Sec7i_BarModel
import Masullo.ArithmeticDeformations.II.Sec7i_BarLinear
import Masullo.ArithmeticDeformations.II.Sec7i_BarRows
import Masullo.ArithmeticDeformations.II.Sec7g_BarInjective
import Masullo.ArithmeticDeformations.II.Sec7g_SmoothResolution

/-! ADII v1, Theorem 7.3.1, p. 16. Global descent for the affine bar algebra. -/

public section
noncomputable section
namespace Masullo.ADII.Descent
namespace BarCovers

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open SmallCharts Higher

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "ModSh" => (ModuleCat Sh : Type 1)
local notation "Cx" => CochainComplex ModSh ℕ
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "ForAb" => (forget₂ ModSh Ab₀)
attribute [local instance] cochainProducts

variable (X : Covered)

private theorem quasiIso_injective_sections
    (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ) (hJ : ∀ q, Injective (J.X q)) :
    QuasiIso (totalAugmentation (schemeAugmentation X (sectionComplex J))) := by
  apply quasiIso_scheme_of_injective_rows
  intro q
  exact ⟨(sheafCompose etaleTopology ForAb).obj (J.X q),
    injective_forgetScalars_X J hJ q, ⟨sectionComplexIso J q⟩⟩

private theorem transfer_presheaf
    {K L : CochainComplex (Cᵒᵖ ⥤ ModSh) ℕ} (i : K ⟶ L) (hi : QuasiIso i)
    (P : (Scheme.{0}ᵒᵖ ⥤ Cx) → Prop)
    (hP : ∀ {G H : Scheme.{0}ᵒᵖ ⥤ Cx} (τ : G ⟶ H),
      (∀ Y, QuasiIso (τ.app Y)) → (P G ↔ P H)) :
    P (AffineBar.bar U (sectionDiagram K) ⋙ additiveTotal Sh) ↔
      P (AffineBar.bar U (sectionDiagram L) ⋙ additiveTotal Sh) := by
  let τ : sectionDiagram K ⟶ sectionDiagram L :=
    HomologicalComplex.complexOfFunctorsToFunctorToComplex.map i
  exact BarLinear.transfer_coefficients U τ
    (fun Y => HomologicalComplex.quasiIso_map_of_preservesHomology i
      ((evaluation _ ModSh).obj Y)) P hP

/-- Paper: Theorem 7.3.1, p. 16. On any smooth scheme, the canonical map
from the bar algebra on all smooth charts to its values on an affine
étale hypercover is a quasi-isomorphism on normalized cochains. -/
theorem quasiIso_fromBase :
    QuasiIso (normalizeMap (fromBase.app (op X))) := by
  let P := fun G : Scheme.{0}ᵒᵖ ⥤ Cx =>
    QuasiIso (totalAugmentation (schemeAugmentation X G))
  have hP : ∀ {G H : Scheme.{0}ᵒᵖ ⥤ Cx} (τ : G ⟶ H),
      (∀ Y, QuasiIso (τ.app Y)) → (P G ↔ P H) :=
    fun τ => schemeAugmentation_quasiIso_iff_of_map X τ
  apply (fromBase_quasiIso_iff_additive X).mpr
  apply (BarLinear.transfer P hP).mpr
  obtain ⟨J, i, hi, hJ⟩ := exists_injective_resolution_cochains
  apply (transfer_presheaf i hi P hP).mpr
  exact (hP (sectionBarComparison J) (quasiIso_sectionBarComparison J hJ)).mp
    (quasiIso_injective_sections X J hJ)

end BarCovers

open Higher

/-- Paper: Theorem 7.3.1, p. 16. The affine algebra functor admits the
multiplicative hypersheaf extension with these comparison maps. -/
theorem globalization {M : DiscreteModel} (T : Totalization M) : Nonempty (GlobalModel T) :=
  globalModel_of_bar_comparison T BarCovers.quasiIso_fromBase

end Masullo.ADII.Descent
