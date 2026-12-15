module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Masullo.PartI.Chapter3.Relative.ProperCohomology.ModelAssembly

/-! Complete I.3.5.5.1. Comparison of chain algebra evaluation with
the normalized relative complex over the completed base. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "emb" => ComplexShape.embeddingUpNat

/-- The relative chain algebra of the expanded nerve over the completed base. -/
@[expose] def chainModel : Sm ⥤ ChainAlgebra (CommRingCat.of (A)) :=
  relativeNerve F ⋙ RelativeAlgebra.functor (A)

private theorem postcompose {B : Type} [CommRing B] {X Y Z : CochainComplex (ModuleCat.{0} B) ℤ}
    (f : X ⟶ Y) (e : Y ≅ Z) (hf : QuasiIso f) : QuasiIso (f ≫ e.hom) := by infer_instance

/-- Paper: Complete, Theorem I.3.5.5.1, pp. 107–108. On the actual expanded
nerve, evaluation of the chain algebra has a natural comparison with the
normalized relative complex. -/
theorem chainModel_comparison :
    ∃ κ : chainModel F ⋙ ChainAlgebra.evaluation _ ⟶
        relativeComplex F ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} (A)),
      ∀ E, QuasiIso (κ.app E) := by
  obtain ⟨κ, hκ⟩ := RelativeAlgebra.comparison (A) (relativeNerve F)
  let e := Functor.isoWhiskerRight (relativeNormalizationIso F)
    (ComplexShape.embeddingUpNat.extendFunctor _)
  refine ⟨κ ≫ e.hom, fun E => ?_⟩
  exact postcompose (κ.app E) (e.app E) (hκ E)

/-- Paper: Complete, Theorem I.3.5.5.1, pp. 107–108. For this fixed pair of
functors it suffices to compare the special nerve with forms, supply the
rational diagrams and identify the framed complexes. -/
theorem chainModel_of_comparisons (hrat : RationalDiagrams (relativeComplex F))
    (hfibre : ∃ (W : Sm ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
        (u : specialModules F ⋙ normalization R ⟶ W) (v : relDeRham R ⟶ W),
        ∀ E, QuasiIso (u.app E) ∧ QuasiIso (v.app E))
    (hframe : ∀ (E : Sm) {e : ℕ} (L : RelFrame d e R E.obj),
      L.base = F → Nonempty (DerivedCategory.Q.obj (((relativeComplex F).obj E).extend emb) ≅
        DerivedCategory.Q.obj (L.relComplex.extend emb))) :
    IsRelativeComplexModel F (chainModel F) (relativeComplex F) ∧
      ProperProjective (relativeComplex F) := by
  refine isRelativeComplexModel_and_properProjective_of_diagrams F (chainModel F)
    (relativeComplex F) hrat (relative_complete F) (relativeComplex_constAug_comparison F)
      ?_ (chainModel_comparison F) hframe
  obtain ⟨W, u, v, huv⟩ := hfibre
  refine ⟨W, (relativeReduction F).hom ≫ u, v, fun E => ⟨?_, (huv E).2⟩⟩
  have := (huv E).1
  exact inferInstanceAs (QuasiIso ((relativeReduction F).hom.app E ≫ u.app E))

end Masullo.ADII.Scholze.RelativeTotal
