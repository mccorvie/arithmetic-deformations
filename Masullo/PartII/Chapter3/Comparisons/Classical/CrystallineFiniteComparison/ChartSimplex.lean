module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LargeSquare
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartOrdinary

/-! Natural comparison of the simplex cochain complex with derived projection. -/
public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard openLimits
universe u
variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]

local notation "P" => C × SimplexCategory
local notation "p₁" => CategoryTheory.Prod.fst C SimplexCategory
local notation "N" => ComplexShape.up ℕ
local notation "π" => Functor.ran p₁ (H := ModuleCat R)
local notation "A" => Functor.mapHomologicalComplex π N
local notation:max "L" K:arg => chartLimit (largeDiagram K)
local notation:max "M" g:arg => chartLimitMap (largeMap g)

theorem largeLimitMap_comp {X Y Z : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ}
    (x : X ⟶ Y) (y : Y ⟶ Z) : M (x ≫ y) = M x ≫ M y := by
  rw [← chartLimitMap_comp]
  apply congrArg chartLimitMap
  apply ObjectProperty.hom_ext
  dsimp only [largeMap, ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom]
  rw [extendMap_comp, Functor.map_comp]
  rfl

variable {D E : C × SimplexCategory ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (K : InjectiveResolution E)
local notation:max "a" I:arg => Prod.fst (Sigma.snd (simplexResolution I))
local notation:max "b" I:arg => Prod.snd (Sigma.snd (simplexResolution I))

/-- The two edges identify the derived sections on charts. -/
@[expose] def chartSimplexIso : L ((A).obj J.cocomplex) ≅ L (simplexComplex.obj D) :=
  (@asIso _ _ _ _ (M ((a J).val)) (chartLimitMap_isIso _ (largeMap_quasiIso _ (a J).property))) ≪≫
    (@asIso _ _ _ _ (M ((b J).val)) (chartLimitMap_isIso _ (largeMap_quasiIso _ (b J).property))).symm

/-- The edge identification commutes with all morphisms of resolutions. -/
theorem chartSimplexIso_natural {f : D ⟶ E} (x : InjectiveResolution.Hom J K f) :
    M ((A).map x.hom) ≫ (chartSimplexIso K).hom =
      (chartSimplexIso J).hom ≫ M (simplexComplex.map f) := by
  obtain ⟨w, hw, hw'⟩ := simplexResolution_natural x
  have h := congrArg (fun i => M i) hw
  have h' := congrArg (fun i => M i) hw'
  rw [largeLimitMap_comp, largeLimitMap_comp] at h h'
  have hJ := chartLimitMap_isIso _ (largeMap_quasiIso _ (b J).property)
  have hK := chartLimitMap_isIso _ (largeMap_quasiIso _ (b K).property)
  change _ ≫ M ((a K).val) ≫ inv (M ((b K).val)) =
    (M ((a J).val) ≫ inv (M ((b J).val))) ≫ _
  rw [← cancel_mono (M ((b K).val)), Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, Category.assoc, ← h', Category.assoc, IsIso.inv_hom_id_assoc, h]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
