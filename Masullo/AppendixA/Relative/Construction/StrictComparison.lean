module

public import Masullo.AppendixA.Relative.Construction.SpecialAlgebra
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! The natural comparison on the strict quotient algebra. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
open Masullo.ADII (h)
open Masullo.ADII.Scholze RelativeTotal RelativeNerve
open Masullo.ADII.Scholze.RelFrame.Precision (gen map_gen)
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
local notation "oneI" => FintypeCat.of (Fin 1)

open SpecialComparison
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "K" => chainModel F
local notation "U" => ModuleCat.restrictScalars (constAug R)
local notation "D" => totalDerivedExtensionScalars (constAug R)

local notation "emb" => ComplexShape.embeddingUpNat
local notation "L" => ModuleCat.extendScalars (constAug R)
local notation "LZ" => CategoryTheory.Functor.mapHomologicalComplex (L) (ComplexShape.up ℤ)
local notation "LN" => CategoryTheory.Functor.mapHomologicalComplex (L) (ComplexShape.up ℕ)
local notation "ι(" B ")" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B)

/-- The specified normalization map of the chain model. -/
@[expose] def normalizeModel : K ⋙ ChainAlgebra.evaluation _ ⟶ relativeComplex F ⋙ ι(A) :=
  Functor.whiskerLeft (relativeNerve F) (RelativeAlgebra.κ (A)) ≫
    Functor.whiskerRight (relativeNormalizationIso F).hom ι(A)

theorem normalizeModel_quasiIso (E : Sm) : QuasiIso ((normalizeModel F).app E) :=
  quasiIso_comp _ ((ι(A)).map ((relativeNormalizationIso F).hom.app E))
    (hφ := RelativeAlgebra.quasiIso_κ_app (A) ((relativeNerve F).obj E))

/-- The normalized special-fibre map, including the extension to integers. -/
@[expose] def normalizedLeg : (relativeComplex F ⋙ ι(A)) ⋙ LZ ⟶ relDeRham R ⋙ ι(R) where
  app E := (mapHomologicalComplexExtendIso (L) ((relativeComplex F).obj E) emb).inv ≫
    extendMap (((relativeReduction F).hom ≫ specialToForms F).app E) emb
  naturality {i j} a := by
    change (LZ).map (extendMap ((relativeComplex F).map a) emb) ≫ _ =
      _ ≫ extendMap ((relDeRham R).map a) emb
    rw [← Category.assoc, mapHomologicalComplexExtendIso_inv_naturality, Category.assoc,
      Category.assoc]
    let E := ι(R)
    exact congrArg (_ ≫ ·) ((E.map_comp _ _).symm.trans
      ((congrArg E.map (((relativeReduction F).hom ≫ specialToForms F).naturality a)).trans
        (E.map_comp _ _)))

theorem normalizedLeg_quasiIso (E : Sm) : QuasiIso ((normalizedLeg F).app E) := by
  refine quasiIso_comp (mapHomologicalComplexExtendIso (L) ((relativeComplex F).obj E) emb).inv _
    (hφ' := (quasiIso_extendMap_iff _ emb).mpr ?_)
  exact quasiIso_comp ((relativeReduction F).hom.app E) _ (hφ' := specialToForms_quasiIso F E)

/-- Comparison to differential forms on the strict algebra itself. -/
@[expose] def toDeRham :
    reduced F ⋙ ChainAlgebra.evaluation _ ⟶ relDeRham R ⋙ ι(R) :=
  Functor.whiskerRight (normalizeModel F) (LZ) ≫ normalizedLeg F

theorem toDeRham_quasiIso (E : Sm) : QuasiIso ((toDeRham F).app E) :=
  quasiIso_comp _ _ (hφ := reduce_quasi («A» := CommRingCat.of (A)) (B := CommRingCat.of R)
    (constAug R) ((normalizeModel F).app E) (normalizeModel_quasiIso F E)
      (levels_compute F E oneI ⟨0⟩) (relativeComplex_constAug_comparison F E))
    (hφ' := normalizedLeg_quasiIso F E)

/-- Natural derived identification on the specified strict model. -/
@[expose] def deRhamIso : reduced F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
    relDeRham R ⋙ ι(R) ⋙ DerivedCategory.Q := by
  let a := Functor.whiskerRight (toDeRham F) DerivedCategory.Q
  have h (E : Sm) : IsIso (a.app E) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toDeRham_quasiIso F E)
  letI := NatIso.isIso_of_isIso_app a
  exact asIso a

end Masullo.ADI.Scholze.Construction
