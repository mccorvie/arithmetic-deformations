module

public import Masullo.AppendixA.Relative.Construction.Wedge
public import Masullo.AppendixA.Relative.Construction.StrictComparison

/-! Factorization through the specified Dold–Kan projector. -/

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

/-- The multiplicative specialization of each cosimplicial coefficient,
followed by evaluation on the completed diagonal. -/
@[expose] def toDiagonal (a : SimplexCategory) : (Y).obj a →+* (X).obj a :=
  (((SpecialComparison.comparison F).app E).app a).hom.toRingHom.comp (specializeAt F E a)

theorem toDiagonal_natural {a b : SimplexCategory} (f : a ⟶ b) (x : (Y).obj a) :
    toDiagonal F E b (((Y).map f).hom x) = ((X).map f).hom (toDiagonal F E a x) := by
  have he : specializeAt F E b (((Y).map f).hom x) =
      (((specialNerve F).obj E).map f).hom (specializeAt F E a x) := by
    rw [← specialization_apply, ← specialization_apply]
    exact ConcreteCategory.congr_hom (((specialization F).app E).naturality f) x
  unfold toDiagonal
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [he]
  exact ConcreteCategory.congr_hom (((SpecialComparison.comparison F).app E).naturality f) _

theorem toDiagonal_cup (x : (Y).obj ⦋p⦌) (y : (Y).obj ⦋q⦌) :
    toDiagonal F E ⦋p+q⦌ (cup (Y) rfl x y) =
      cup (X) rfl (toDiagonal F E _ x) (toDiagonal F E _ y) := by
  unfold cup
  rw [map_mul, toDiagonal_natural, toDiagonal_natural]

private def ordered (n : ℕ) :
    (Y₀).obj ⦋n⦌ ⟶ (U).obj (ModuleCat.of R Ω[n]) :=
  (algebraModules (A)).map (((specialization F).app E).app ⦋n⦌) ≫
    (U).map ((((moduleComparison F).app E).app ⦋n⦌) ≫ ModuleCat.ofHom (forms F E n))

private theorem ordered_apply (n : ℕ) (x : (Y).obj ⦋n⦌) :
    ordered F E n x = forms F E n (toDiagonal F E ⦋n⦌ x) := by
  exact congrArg (fun z => forms F E n ((((SpecialComparison.comparison F).app E).app ⦋n⦌).hom z))
    (specialization_apply F E ⦋n⦌ x)

/-- The ordered comparison annihilates the discarded summand of the
normalization projector since every positive-index coface has zero form. -/
theorem ordered_projection (n : ℕ) (x : (Y).obj ⦋n⦌) :
    forms F E n (toDiagonal F E ⦋n⦌ ((((projection (A)).app (Y₀)).f n x).val)) =
      forms F E n (toDiagonal F E ⦋n⦌ x) := by
  cases n with
  | zero => erw [projection_zero_val]
  | succ n =>
    erw [← ordered_apply, ← ordered_apply]
    apply projection_factor (Y₀) (ordered F E (n+1))
    intro i
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    change ordered F E (n+1) (((Y).map (SimplexCategory.δ i.succ)).hom z) = 0
    erw [ordered_apply, toDiagonal_natural]
    erw [forms_coface, ite_eq_right (Fin.succ_ne_zero i)]
    rfl

open Masullo.ADII.Scholze.RelFrame.Precision (gen)

/-- Read the actual normalized reduction on an alternating cochain.
The intermediate projection drops out by vanishing on higher cofaces. -/
theorem normalized_ordered (n : ℕ) (x : (Y).obj ⦋n⦌) :
    (((relativeReduction F).hom ≫ specialToForms F).app E).f n
      (gen (constAug R) (((relativeComplex F).obj E).X n)
        (((relativeNormalizationIso F).hom.app E).f n
          (((projection (A)).app (Y₀)).f n x))) =
    forms F E n (toDiagonal F E ⦋n⦌ x) := by
  let z := ((relativeNormalizationIso F).hom.app E).f n (((projection (A)).app (Y₀)).f n x)
  let w := ((relativeReduction F).hom.app E).f n
    (gen (constAug R) (((relativeComplex F).obj E).X n) z)
  change forms F E n (((RelativeTotal.inclusion R).app ((diagonalModules F).obj E)).f n
    (((normalization R).map ((moduleComparison F).app E)).f n w)) = _
  erw [inclusion_val, normalization_map_val]
  have he : w.val = specializeAt F E ⦋n⦌ ((((projection (A)).app (Y₀)).f n x).val) :=
    (relativeReduction_unit F E n z).trans
      (congrArg _ (relativeNormalizationIso_hom_val F E n _))
  rw [he]
  exact ordered_projection F E n x

end Masullo.ADI.Scholze.Construction.AW
