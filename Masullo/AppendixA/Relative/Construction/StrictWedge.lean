module

public import Masullo.AppendixA.Relative.Construction.ViaAlternating

/-! The unit and external product of the actual strict reduction. -/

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

local notation "c" => NatTrans.app (toDeRham F) E
local notation "s" => NatTrans.app (RelativeAlgebra.toAlternating (A)) (Y)
local notation "eval[" i "]" => Iso.hom (HomologicalComplex.extendXIso (DR) emb
  (ComplexShape.embeddingUpNat_f i))

private theorem forms_one :
    forms F E 0 1 = ⟨1, SetLike.GradedOne.one_mem⟩ := by
  have h : word F E (fun _ : Fin 1 => 1) = 1 := by
    simp only [word, map_one, Finset.prod_const_one]
  rw [← h, forms_word, one_smul]
  apply Subtype.ext
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]

theorem comparison_unit :
    eval[0] ((c).f 0 ((((Kr).rename e₀).f 0) (Kr).unit)) = ⟨1, SetLike.GradedOne.one_mem⟩ := by
  have hu := (reduction_preserves F E).2.2.2.1
  have hr := (reduction_preserves F E).2.2.1 (I := emptyI) (J := oneI) e₀ 0 (K).unit
  have ht := (toAlternating_isCup (Y)).1
  erw [← hu, hr, original_gen F E 0, ht, map_one]
  exact forms_one F E

theorem reduction_surj (I : FintypeCat.{0}) (j : ℤ) :
    Function.Surjective (reduction F E I j) :=
  gen_surj («A» := CommRingCat.of (A)) (B := CommRingCat.of R)
    (constAug R) (aug_surj R) (((K).level I).X j)

theorem binary_compatible (g : (K).level twoI ⟶ Alt)
    (hg : (K).rename il ≫ g = (s)) :
    (Kr).rename il ≫ viaAlt F E g = (c) :=
  (viaAlt_comp F E g ((K).rename (I := oneI) (J := twoI) il)).trans
    ((congrArg (viaAlt F E) hg).trans (viaAlt_original F E))

theorem comparison_product (g : (K).level twoI ⟶ Alt)
    (hg : ∀ (p q : ℕ) (x : ((K).level oneI).X p) (y : ((K).level oneI).X q),
      readAlt (Y) (p+q) (g.f (p+q : ℕ)
        ((((K).level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom ((K).mul oneI oneI p q x y))) =
      cup (Y) rfl (readAlt (Y) p ((s).f p x)) (readAlt (Y) q ((s).f q y)))
    (p q : ℕ) (x : ((Kr).level oneI).X p) (y : ((Kr).level oneI).X q)
    (hy : deRhamDifferential («A» := R) q (eval[q] ((c).f q y)) = 0) :
    eval[p+q] ((viaAlt F E g).f (p+q : ℕ)
      ((((Kr).level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom
        ((Kr).mul oneI oneI p q x y))) =
      exteriorPower.wedgeMul p q (eval[p] ((c).f p x)) (eval[q] ((c).f q y)) := by
  obtain ⟨x,rfl⟩ := reduction_surj F E oneI p x
  obtain ⟨y,rfl⟩ := reduction_surj F E oneI q y
  have hm := (reduction_preserves F E).2.2.2.2 oneI oneI p q x y
  erw [← hm, original_gen F E p x, original_gen F E q y]
  erw [original_gen] at hy
  erw [viaAlt_gen F E g (p+q) ((((K).level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom
    ((K).mul oneI oneI p q x y)), hg, toDiagonal_cup]
  exact forms_cup F E _ _ hy

/-- Multiplicative comparison on representatives of the actual reduction,
with the binary comparison restricting to the original singleton map. -/
theorem strict_wedge :
    ∃ g : (Kr).level twoI ⟶ (DR).extend emb,
      (Kr).rename il ≫ g = (c) ∧
      ∀ (p q : ℕ) (x : ((Kr).level oneI).X p) (y : ((Kr).level oneI).X q),
        deRhamDifferential («A» := R) q (eval[q] ((c).f q y)) = 0 →
        eval[p+q] (g.f (p+q : ℕ)
          ((((Kr).level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom
            ((Kr).mul oneI oneI p q x y))) =
          exteriorPower.wedgeMul p q (eval[p] ((c).f p x)) (eval[q] ((c).f q y)) := by
  obtain ⟨g, hg, h⟩ := cup_comparison (Y) _ _ (toAlternating_isCup (Y))
  exact ⟨viaAlt F E g, binary_compatible F E g hg, comparison_product F E g h⟩

end Masullo.ADI.Scholze.Construction.AW
