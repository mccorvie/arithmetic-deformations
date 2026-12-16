module

public import Masullo.AppendixA.Relative.Construction.Vertex
public import Masullo.AppendixA.Relative.Construction.CupFaces

/-! The ordered form of a cup product with a closed right factor. -/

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
local notation "Λ" => ExteriorAlgebra (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
  (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))

theorem cup_head (h : p+q=n) (b : E.obj) (x : V[p]) (y : V[q]) :
    cup (X) h (vertex F E ⦋p⦌ 0 b * x) y =
      vertex F E ⦋n⦌ 0 b * cup (X) h x y := by
  unfold cup
  rw [map_mul, mul_assoc]
  erw [vertex_simplex F (front h)]
  rfl

theorem cup_word_zero (a : Fin 1 → E.obj) (y : V[q]) :
    cup (X) (zero_add q) (word F E a) y = vertex F E ⦋q⦌ 0 (a 0) * y := by
  unfold cup word
  rw [Fin.prod_univ_one, back_head, CategoryTheory.Functor.map_id]
  erw [vertex_simplex F (front (zero_add q))]
  rfl

theorem cup_word_succ (h : p+q=n) (a : Fin (p+2) → E.obj) (y : V[q]) :
    cup (X) (show p+1+q=n+1 by omega) (word F E a) y =
      vertex F E ⦋n+1⦌ 0 (a 0) *
        (X).δ 0 (cup (X) h (word F E (fun i : Fin (p+1) => a i.succ)) y) := by
  rw [word_succ, cup_head, cup_first _ h]

theorem forms_cup_word (y : V[q]) (hy : deRhamDifferential (A := R) q (forms F E q y) = 0)
    (h : p+q=n) (a : Fin (p+1) → E.obj) :
    (forms F E n (cup (X) h (word F E a) y) : Λ) =
      (forms F E p (word F E a) : Λ) * (forms F E q y : Λ) := by
  induction p generalizing n with
  | zero =>
    have e : n = q := by omega
    revert h
    rw [e]
    intro h
    rw [cup_word_zero, forms_head, forms_word, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]
  | succ p ih =>
    let b := fun i : Fin (p+1) => a i.succ
    have e : n = p+q+1 := by omega
    revert h
    rw [e]
    intro h
    have he : forms F E (p+q) (cup (X) rfl (word F E b) y) =
        exteriorPower.wedgeMul p q (forms F E p (word F E b)) (forms F E q y) := by
      apply Subtype.ext
      rw [ih rfl b, exteriorPower.wedgeMul_apply_coe]
    rw [cup_word_succ F E (show p+q=p+q from rfl), forms_head, forms_coface,
      ite_eq_left rfl, he, forms_succ, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      smul_mul_assoc, coe_deRhamDifferential_wedgeMul, hy, Submodule.coe_zero, mul_zero,
      mul_zero, add_zero]

/-- On the entire completed diagonal the ordered form map carries cup
products to wedge products as soon as the right form is closed. -/
theorem forms_cup (x : V[p]) (y : V[q])
    (hy : deRhamDifferential (A := R) q (forms F E q y) = 0) :
    forms F E (p+q) (cup (X) rfl x y) =
      exteriorPower.wedgeMul p q (forms F E p x) (forms F E q y) := by
  let f : V[p] →ₗ[R] Ω[p+q] := (forms F E (p+q)).comp
    (((LinearMap.mul R V[p+q]).flip ((X).map (back (show p+q=p+q from rfl)) y)).comp
      ((X).map (front (show p+q=p+q from rfl))).hom.toLinearMap)
  let g : V[p] →ₗ[R] Ω[p+q] :=
    (((exteriorPower.wedgeMul p q).flip (forms F E q y)).restrictScalars R).comp (forms F E p)
  suffices h : f = g from DFunLike.congr_fun h x
  apply word_ext F E _ _ (2^(p+q))
  · intro u v e
    refine forms_level F E (p+q) _ _ ?_
    change readLevel D[p+q] _ (cup (X) rfl u y) = readLevel D[p+q] _ (cup (X) rfl v y)
    unfold cup
    erw [map_mul, map_mul]
    exact congrArg (· * _) (readLevel_map (Presentation.substitution (identity F E).refl
      (front (show p+q=p+q from rfl)).toOrderHom) e)
  · intro u v e
    exact congrArg (fun z => exteriorPower.wedgeMul p q z (forms F E q y))
      (forms_level F E p u v (readLevel_mono (Nat.pow_le_pow_right (by decide)
        (Nat.le_add_right p q)) e))
  · intro a
    refine Subtype.ext ?_
    exact forms_cup_word F E y hy rfl a

end Masullo.ADI.Scholze.Construction.AW
