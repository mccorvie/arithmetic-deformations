module

public import Masullo.AppendixA.Relative.Construction.Renaming
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Cochain
public import StacksFrontier.RingTheory.DeRham.WedgeLeibniz

/-! Ordered forms and the first vertex of the completed diagonal. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory Masullo.ADII.Scholze SpecialComparison
open Crystalline RelativeNerve RelativeTotal
open scoped Simplicial
open KaehlerDifferential

variable {d : ℕ} {R : Type} [CommRing R] (F : Masullo.ADII.Scholze.ZFrame d R)
variable (E : (Masullo.ADII.Scholze.smoothAlgebras R).FullSubcategory) {p q n : ℕ}
local notation "Ω[" k "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^k
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X" => Functor.obj (diagonalAlgebras F) E
local notation "V[" k "]" => (Functor.obj (X) ⦋k⦌ : CommAlgCat R)
local notation "D[" k "]" => CompatibleTarget.object
  (Presentation.envelope (identity F E) k)

theorem word_head (a : Fin (n+1) → E.obj) (b : E.obj) :
    vertex F E ⦋n⦌ 0 b * word F E a =
      word F E (Fin.cons (b*a 0) (fun i => a i.succ)) := by
  unfold word
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, map_mul, mul_assoc]
  simp only [Fin.cons_succ]

/-- Multiplying at the first vertex acts as scalar multiplication under
the ordered comparison on the entire completed diagonal. -/
theorem forms_head (b : E.obj) (x : V[n]) :
    forms F E n (vertex F E ⦋n⦌ 0 b * x) = b • forms F E n x := by
  have he : (forms F E n).comp (LinearMap.mul R V[n] (vertex F E ⦋n⦌ 0 b)) =
      b • forms F E n := by
    apply word_ext F E _ _ (2^n)
    · intro z w h
      refine forms_level F E n _ _ ?_
      change readLevel D[n] _ (_ * z) = readLevel D[n] _ (_ * w)
      erw [map_mul, map_mul, h]
    · intro z w h
      exact congrArg (b • ·) (forms_level F E n _ _ h)
    · intro a
      change forms F E n (vertex F E ⦋n⦌ 0 b * word F E a) = b • forms F E n (word F E a)
      rw [word_head, forms_word, forms_word, Fin.cons_zero, mul_smul]
      simp only [Fin.cons_succ]
  exact DFunLike.congr_fun he x

theorem word_succ (a : Fin (n+2) → E.obj) :
    word F E a = vertex F E ⦋n+1⦌ 0 (a 0) *
      (X).δ 0 (word F E (fun i : Fin (n+1) => a i.succ)) := by
  rw [word_coface, word_head, Fin.insertNth_zero', Fin.cons_zero, mul_one]
  apply congrArg (word F E)
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

theorem forms_succ (a : Fin (n+2) → E.obj) :
    forms F E (n+1) (word F E a) =
      a 0 • deRhamDifferential (A := R) n
        (forms F E n (word F E (fun i : Fin (n+1) => a i.succ))) := by
  rw [word_succ, forms_head, forms_coface, ite_eq_left rfl]

end Masullo.ADI.Scholze.Construction.AW
