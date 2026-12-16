module

public import Masullo.AppendixA.Relative.Construction.Ordered
public import Masullo.AppendixA.Relative.Construction.Extension

/-! Reading the derived comparison through signed cochains. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory Masullo.ADII.Scholze SpecialComparison
open Masullo.ADII (h)
open Crystalline RelativeNerve RelativeTotal
open scoped Simplicial TensorProduct
open KaehlerDifferential

variable {d : ℕ} {R : Type} [CommRing R] (F : Masullo.ADII.Scholze.ZFrame d R)
variable (E : (Masullo.ADII.Scholze.smoothAlgebras R).FullSubcategory) {p q n : ℕ}
local notation "Ω[" k "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^k
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X" => Functor.obj (diagonalAlgebras F) E
local notation "V[" k "]" => (Functor.obj (X) ⦋k⦌ : CommAlgCat R)
local notation "Y" => Functor.obj (relativeNerve F) E
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "U" => ModuleCat.restrictScalars (constAug R)
local notation "Y₀" => Functor.obj (RelativeAlgebra.modules (A)) (Y)

open HomologicalComplex AlgebraicTopology Masullo.ADII.Higher
open Masullo.ADII.Scholze.RelFrame.Precision (gen map_gen gen_induction)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "LZ" => CategoryTheory.Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (constAug R)) (ComplexShape.up ℤ)
local notation "DR" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
local notation "Alt" => HomologicalComplex.extend
  (CategoryTheory.Functor.obj (alternatingCofaceMapComplex (ModuleCat (A))) (Y₀)) emb
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "twoI" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "e₀" => (Function.Embedding.mk Fin.elim0 (fun x => Fin.elim0 x) : emptyI ↪ oneI)
local notation "il" => (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 1)
local notation "K" => Functor.obj (chainModel F) E
local notation "Kr" => Functor.obj (reduced F) E

section

/-- Apply the original normalized comparison to a finite-set evaluation. -/
@[expose] def viaAlt {P : CochainComplex (ModuleCat.{0} (A)) ℤ} (g : P ⟶ Alt) : (LZ).obj P ⟶ (DR).extend emb :=
  (LZ).map ((g ≫ extendMap ((projection (A)).app (Y₀)) emb) ≫
    extendMap ((relativeNormalizationIso F).hom.app E) emb) ≫ (normalizedLeg F).app E

theorem viaAlt_comp {P : CochainComplex (ModuleCat.{0} (A)) ℤ} (g : P ⟶ Alt) {Q : CochainComplex (ModuleCat.{0} (A)) ℤ} (f : Q ⟶ P) :
    (LZ).map f ≫ viaAlt F E g = viaAlt F E (f ≫ g) := by
  unfold viaAlt
  erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc]

theorem viaAlt_gen {P : CochainComplex (ModuleCat.{0} (A)) ℤ} (g : P ⟶ Alt) (n : ℕ) (x : P.X n) :
    ((DR).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
      ((viaAlt F E g).f n (gen (constAug R) _ x)) =
      forms F E n (toDiagonal F E ⦋n⦌ (readAlt (Y) n (g.f n x))) := by
  let t := (g ≫ extendMap ((projection (A)).app (Y₀)) emb) ≫
    extendMap ((relativeNormalizationIso F).hom.app E) emb
  let u := (mapHomologicalComplexExtendIso (ModuleCat.extendScalars (constAug R))
    ((relativeComplex F).obj E) emb).inv
  let v := ((relativeReduction F).hom ≫ specialToForms F).app E
  change ((DR).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
    ((extendMap v emb).f n (u.f n ((ModuleCat.extendScalars (constAug R)).map (t.f n)
      (gen (constAug R) _ x)))) = _
  erw [map_gen, read_extend, extend_gen]
  unfold t
  erw [HomologicalComplex.comp_f, ModuleCat.comp_apply, read_extend,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, read_extend]
  exact normalized_ordered F E n _

end

/-- The singleton leg recovers the original comparison, including its
specific normalization and degree extension. -/
theorem viaAlt_original :
    viaAlt F E ((RelativeAlgebra.toAlternating (A)).app (Y)) = (toDeRham F).app E := rfl

theorem original_gen (n : ℕ) (x : ((K).level oneI).X n) :
    ((DR).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
      (((toDeRham F).app E).f n (reduction F E oneI n x)) =
      forms F E n (toDiagonal F E ⦋n⦌
        (readAlt (Y) n (((RelativeAlgebra.toAlternating (A)).app (Y)).f n x))) :=
  viaAlt_gen F E _ _ _

end Masullo.ADI.Scholze.Construction.AW
