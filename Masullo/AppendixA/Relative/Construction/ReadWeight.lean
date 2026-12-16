module

public import Masullo.AppendixA.Relative.Construction.Cup
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra

/-! Evaluation of the chosen relative chain algebra before normalization. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory AlgebraicTopology Masullo.ADII.Higher Masullo.ADII.Higher.Weighted
open Masullo.ADII.Scholze.RelativeAlgebra
open scoped Simplicial

variable {B : Type} [CommRing B] (X : SimplexCategory ⥤ CommAlgCat.{0} B)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "twoI" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat B)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "coeff" => SimplexWeights.coefficients
local notation "DX" => X ⋙ DiscreteAlgebras.embed (discrete B)

/-- Read the n-th alternating cochain after extension by zero. -/
@[expose] def readAlt (n : ℕ) :
    ((((Alt).obj ((modules B).obj X)).extend emb).X n) →ₗ[B] X.obj ⦋n⦌ :=
  (((Alt).obj ((modules B).obj X)).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom.hom

/-- The signed simplex formula with the coefficient in the given algebra. -/
theorem read_weight (I : FintypeCat.{0})
    {K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} B) ℤ}
    (u : simplexChains B ⟶ K) (n : ℕ)
    (x : ((total K).obj ((DX) ⋙ coeff I)).X n) :
    readAlt X n ((weightEvaluation B X I u).f n x) =
      ((discrete B).value (X.obj ⦋n⦌) I).hom
        (sample (X := (DX) ⋙ coeff I) u n x) := by
  unfold weightEvaluation
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  unfold readAlt
  erw [singletonDiscreteIso_inv_f_apply, projection_precomp, ModuleCat.comp_apply,
    projection_total_map, ModuleCat.comp_apply]
  unfold sample
  erw [map_zsmul]
  change sign n • ((eqToHom (discrete_level B I)).app (X.obj ⦋n⦌)).f 0 _ = _
  rw [discrete_level_zero]
  rfl

theorem read_weight_map (I : FintypeCat.{0})
    {K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} B) ℤ}
    (u : simplexChains B ⟶ K) (n : ℕ)
    (x : ((total K).obj ((DX) ⋙ coeff I)).X n)
    {a : SimplexCategory} (f : ⦋n⦌ ⟶ a) :
    (X.map f).hom (readAlt X n ((weightEvaluation B X I u).f n x)) =
      ((discrete B).value (X.obj a) I).hom
        ((((DX) ⋙ coeff I).map f).f 0 (sample (X := (DX) ⋙ coeff I) u n x)) := by
  rw [read_weight]
  exact ConcreteCategory.congr_hom ((discrete B).map_value (X.map f) I).symm _

end Masullo.ADI.Scholze.Construction.AW
