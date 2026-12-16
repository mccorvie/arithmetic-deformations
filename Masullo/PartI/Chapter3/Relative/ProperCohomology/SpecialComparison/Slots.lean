module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Rows
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Unramified

/-! ADII 9.3.1, p. 26, and Complete I.3.5.5.1, pp. 107–108.
Tensor the signed rows with the actual modules of relative forms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "D(" E "," n ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z(" E "," a ")" => (Functor.obj (Functor.obj (diagonalAlgebras F) E) a : CommAlgCat R)

open KaehlerDifferential
local notation "Ω(" E "," n ")" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "V(" E "," n ")" => Z(E,⦋n⦌)

open AlgebraicTopology HomologicalComplex
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "X(" E ")" => Functor.obj (diagonalModules F) E
local notation "DR(" E ")" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)

open scoped TensorProduct
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "K" => Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) X(E)
local notation "C" => Functor.obj (diagonalAlgebras F) E

attribute [local instance] lastAlgebra lastTower
local notation "L(" n "," q ")" => V(E,n) ⊗[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)] Ω(E,q)
local notation "u₀" => exteriorPower.ιMulti (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
  0 (Fin.elim0 : Fin 0 → KaehlerDifferential R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R))

/-- Inclusion of the old coefficients as zero-forms. -/
@[expose] def unit (n : ℕ) : V(E,n) →ₗ[R] L(n,0) :=
  ((TensorProduct.mk E.obj V(E,n) Ω(E,0)).flip (u₀)).restrictScalars R

theorem unit_injective (n : ℕ) : Function.Injective (unit F E n) := by
  let t := (TensorProduct.rid E.obj V(E,n)).toLinearMap.comp
    ((exteriorPower.zeroEquiv E.obj (KaehlerDifferential R E.obj)).toLinearMap.lTensor V(E,n))
  have h : Function.LeftInverse t (unit F E n) := by
    intro x
    change t (x ⊗ₜ[E.obj] u₀) = x
    simp only [t, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      exteriorPower.zeroEquiv_ιMulti, TensorProduct.rid_tmul, one_smul]
  exact h.injective

/-- Degree zero in the horizontal direction is exactly relative forms. -/
@[expose] def start (q : ℕ) : Ω(E,q) ≃ₗ[R] L(0,q) :=
  let i : E.obj →ₗ[E.obj] V(E,0) :=
    { toFun := vertex F E ⦋0⦌ 0
      map_add' := map_add _
      map_smul' := map_mul _ }
  ((TensorProduct.lid E.obj Ω(E,q)).symm.trans
    ((LinearEquiv.ofBijective i (vertex_zero_bijective F E)).rTensor Ω(E,q))).restrictScalars R

theorem start_apply (q : ℕ) (w : Ω(E,q)) : start F E q w = (1 : V(E,0)) ⊗ₜ[E.obj] w := by
  change vertex F E ⦋0⦌ 0 1 ⊗ₜ[E.obj] w = _
  rw [map_one]

/-- Horizontal differential on forms. -/
@[expose] def row (n q : ℕ) : L(n,q) →ₗ[R] L(n+1,q) :=
  ((horizontal F E n).rTensor Ω(E,q)).restrictScalars R

/-- Horizontal contracting homotopy on forms. -/
@[expose] def fold (n q : ℕ) : L(n+1,q) →ₗ[R] L(n,q) :=
  ((merge F E n).rTensor Ω(E,q)).restrictScalars R

theorem row_tmul (n q : ℕ) (x : V(E,n)) (ω : Ω(E,q)) :
    row F E n q (x ⊗ₜ[E.obj] ω) = horizontal F E n x ⊗ₜ[E.obj] ω := rfl

theorem fold_tmul (n q : ℕ) (x : V(E,n+1)) (ω : Ω(E,q)) :
    fold F E n q (x ⊗ₜ[E.obj] ω) = merge F E n x ⊗ₜ[E.obj] ω := rfl

theorem row_sq (n q : ℕ) (x : L(n,q)) :
    row F E (n+1) q (row F E n q x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, h, h', add_zero]
  | tmul x w => rw [row_tmul, row_tmul, horizontal_sq, TensorProduct.zero_tmul]

theorem row_contract (n q : ℕ) (x : L(n+1,q)) :
    fold F E (n+1) q (row F E (n+1) q x) = x - row F E n q (fold F E n q x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' =>
    rw [map_add, map_add, map_add, map_add, h, h', sub_add_sub_comm]
  | tmul x w => rw [row_tmul, fold_tmul, fold_tmul, row_tmul, contract, TensorProduct.sub_tmul]

theorem row_injective (q : ℕ) : Function.Injective (row F E 0 q) := by
  suffices Function.LeftInverse (fold F E 0 q) (row F E 0 q) from this.injective
  intro x
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | tmul x w => rw [row_tmul, fold_tmul, contract_zero]

theorem row_unit (n : ℕ) (x : V(E,n)) :
    row F E n 0 (unit F E n x) = unit F E (n+1) (horizontal F E n x) := rfl

/-- A word separates into an old coefficient and a last scalar. -/
theorem word_last (n : ℕ) (a : Fin (n+2) → E.obj) :
    word F E a = a (Fin.last (n+1)) • old F E n (word F E (fun i => a i.castSucc)) := by
  have h : old F E n (word F E (fun i => a i.castSucc)) =
      ∏ i : Fin (n+1), vertex F E ⦋n+1⦌ i.castSucc (a i.castSucc) := by
    change ((C).δ (Fin.last (n+1))).hom (∏ i, vertex F E ⦋n⦌ i (a i.castSucc)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    refine (vertex_simplex F (E := E) (SimplexCategory.δ (Fin.last (n+1))) i _).trans ?_
    change vertex F E ⦋n+1⦌ ((Fin.last (n+1)).succAbove i) _ = _
    rw [Fin.succAbove_last_apply]
  rw [h, Algebra.smul_def, mul_comm, word, Fin.prod_univ_castSucc]
  rfl

end Masullo.ADII.Scholze.SpecialComparison
