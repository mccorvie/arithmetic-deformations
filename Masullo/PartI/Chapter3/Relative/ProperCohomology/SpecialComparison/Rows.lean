module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Cochain

/-! Complete I.3.5.5.1, pp. 107–108. The extra copy of E is placed last.
As in ADIV Sec5b_CrystallinePoincare, sign the row so that merging the
last two vertices gives a contraction without a sign. -/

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

/-- The distinguished copy gives the coefficient algebra for the forms. -/
@[expose, instance_reducible] def lastAlgebra (n : ℕ) : Algebra E.obj V(E,n) :=
  (vertex F E ⦋n⦌ (Fin.last n)).toAlgebra

attribute [local instance] lastAlgebra

/-- Compatibility with the original Taylor scalar, including on the last copy. -/
theorem lastTower (n : ℕ) : IsScalarTower R E.obj V(E,n) :=
  IsScalarTower.of_algebraMap_eq fun r => (vertex_scalar F E ⦋n⦌ (Fin.last n) r).symm

attribute [local instance] lastTower

/-- Coface inserting a vertex before the distinguished copy. -/
@[expose] def before (n : ℕ) (i : Fin (n+1)) : V(E,n) →ₗ[E.obj] V(E,n+1) where
  toFun := (C).δ i.castSucc
  map_add' := map_add ((C).δ i.castSucc).hom
  map_smul' a x := by
    have h : ((C).δ i.castSucc).hom (algebraMap E.obj V(E,n) a) =
        algebraMap E.obj V(E,n+1) a := by
      refine (vertex_simplex F (E := E) (SimplexCategory.δ i.castSucc) (Fin.last n) a).trans ?_
      change vertex F E ⦋n+1⦌ (i.castSucc.succAbove (Fin.last n)) a = _
      rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
      rfl
    change ((C).δ i.castSucc).hom (a • x) = a • ((C).δ i.castSucc).hom x
    rw [Algebra.smul_def, map_mul, h, Algebra.smul_def]

/-- Multiplication of the penultimate and distinguished copies. -/
@[expose] def merge (n : ℕ) : V(E,n+1) →ₗ[E.obj] V(E,n) where
  toFun := (C).σ (Fin.last n)
  map_add' := map_add ((C).σ (Fin.last n)).hom
  map_smul' a x := by
    have h : ((C).σ (Fin.last n)).hom (algebraMap E.obj V(E,n+1) a) =
        algebraMap E.obj V(E,n) a := by
      refine (vertex_simplex F (E := E) (SimplexCategory.σ (Fin.last n))
        (Fin.last (n+1)) a).trans ?_
      change vertex F E ⦋n⦌ ((Fin.last n).predAbove (Fin.last n).succ) a = _
      rw [Fin.predAbove_succ_self]
      rfl
    change ((C).σ (Fin.last n)).hom (a • x) = a • ((C).σ (Fin.last n)).hom x
    rw [Algebra.smul_def, map_mul, h, Algebra.smul_def]

/-- Inserting an unused distinguished copy is only R-linear. -/
@[expose] def old (n : ℕ) : V(E,n) →ₗ[R] V(E,n+1) :=
  ((C).δ (Fin.last (n+1))).hom.toLinearMap

theorem merge_old (n : ℕ) (x : V(E,n)) : merge F E n (old F E n x) = x :=
  ConcreteCategory.congr_hom ((C).δ_comp_σ_succ (i := Fin.last n)) x

theorem merge_level (n k : ℕ) {x y : V(E,n+1)}
    (h : readLevel D(E,n+1) k x = readLevel D(E,n+1) k y) :
    readLevel D(E,n) k (merge F E n x) = readLevel D(E,n) k (merge F E n y) :=
  readLevel_map (Presentation.substitution (identity F E).refl
    (SimplexCategory.σ (Fin.last n)).toOrderHom) h

/-- Alternating horizontal sum with last coface omitted. -/
@[expose] def horizontal (n : ℕ) : V(E,n) →ₗ[E.obj] V(E,n+1) :=
  (-1 : ℤ)^n • ∑ i : Fin (n+1), (-1 : ℤ)^i.val • before F E n i

theorem horizontal_apply (n : ℕ) (x : V(E,n)) :
    horizontal F E n x =
      (-1 : ℤ)^n • ∑ i : Fin (n+1), (-1 : ℤ)^i.val • before F E n i x := by
  simp only [horizontal, LinearMap.smul_apply, LinearMap.sum_apply]

private theorem repeat_sign {V : Type} [AddCommGroup V] (n : ℕ) (x : V) :
    (-1 : ℤ)^n • (-1 : ℤ)^n • x = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private theorem merge_before (n : ℕ) (x : V(E,n)) :
    merge F E n (before F E n (Fin.last n) x) = x :=
  ConcreteCategory.congr_hom ((C).δ_comp_σ_self (i := Fin.last n)) x

/-- The horizontal homotopy, before tensoring with relative forms. -/
theorem contract (n : ℕ) (x : V(E,n+1)) :
    merge F E (n+1) (horizontal F E (n+1) x) = x - horizontal F E n (merge F E n x) := by
  have hs (i : Fin (n+1)) :
      merge F E (n+1) (before F E (n+1) i.castSucc x) =
        before F E n i (merge F E n x) :=
    ConcreteCategory.congr_hom ((C).δ_comp_σ_of_le (Fin.castSucc_le_castSucc_iff.mpr
      (Fin.le_last i))) x
  rw [horizontal_apply, Fin.sum_univ_castSucc, map_zsmul, map_add, map_sum, map_zsmul,
    Fin.val_last, merge_before, smul_add, repeat_sign]
  simp only [map_zsmul, Fin.val_castSucc, hs]
  rw [pow_succ, mul_neg_one, neg_smul, horizontal_apply, sub_eq_add_neg]
  exact add_comm _ _

theorem contract_zero (x : V(E,0)) : merge F E 0 (horizontal F E 0 x) = x := by
  rw [horizontal_apply, Fin.sum_univ_one, pow_zero, one_zsmul, Fin.val_zero,
    pow_zero, one_zsmul]
  exact merge_before F E 0 x

private theorem row_alt_apply (n : ℕ) (x : (X(E)).obj ⦋n⦌) :
    (K).d n (n+1) x = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (X(E)).δ i x := by
  rw [show (K).d n (n+1) = AlternatingCofaceMapComplex.objD X(E) n from
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X(E)) n]
  change (AlternatingCofaceMapComplex.objD X(E) n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

/-- Alternating differential on the underlying R-modules. -/
@[expose] def altStep (n : ℕ) : V(E,n) →ₗ[R] V(E,n+1) :=
  ((K).d n (n+1)).hom

theorem horizontal_d (n : ℕ) (x : V(E,n)) :
    horizontal F E n x = (-1 : ℤ)^n • altStep F E n x + old F E n x := by
  have h : altStep F E n x =
      (∑ i : Fin (n+1), (-1 : ℤ)^i.val • before F E n i x) +
        (-1 : ℤ)^(n+1) • old F E n x := by
    refine (row_alt_apply F E n x).trans ?_
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [h, smul_add, pow_succ, mul_neg_one, neg_smul, smul_neg, repeat_sign, neg_add_cancel_right]
  exact horizontal_apply F E n x

theorem horizontal_old (n : ℕ) (x : V(E,n)) :
    horizontal F E (n+1) (old F E n x) = (-1 : ℤ)^(n+1) • old F E (n+1) (altStep F E n x) := by
  have hj (i : Fin (n+2)) : before F E (n+1) i (old F E n x) =
      old F E (n+1) ((X(E)).δ i x) :=
    ConcreteCategory.congr_hom ((C).δ_comp_δ (Fin.le_last i)).symm x
  rw [horizontal_apply]
  have hd : altStep F E n x =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • ((C).δ i x) := row_alt_apply F E n x
  rw [hd]
  exact congrArg ((-1 : ℤ)^(n+1) • ·) ((Finset.sum_congr rfl fun i _ =>
    (congrArg ((-1 : ℤ)^i.val • ·) (hj i)).trans (map_zsmul (old F E (n+1)) _ _).symm).trans
      (map_sum (old F E (n+1)) _ _).symm)

theorem horizontal_sq (n : ℕ) (x : V(E,n)) :
    horizontal F E (n+1) (horizontal F E n x) = 0 := by
  have hz : altStep F E (n+1) (altStep F E n x) = 0 :=
    ConcreteCategory.congr_hom ((K).d_comp_d _ _ _) x
  rw [horizontal_d F E n x, map_add, map_zsmul, horizontal_d, hz, smul_zero,
    zero_add, horizontal_old, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

end Masullo.ADII.Scholze.SpecialComparison
