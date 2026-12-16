module

public import Masullo.AppendixA.Relative.Construction.Pairing

/-! Signed evaluation of a product is the Alexander–Whitney cup product. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory SimplexCategory Masullo.ADII.Higher.Weighted
open scoped Simplicial

variable {R : Type} [CommRing R]
variable {K L M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
variable (P : Masullo.ADII.Higher.Weighted.Pairing K L M)
variable (u : simplexChains R ⟶ K) (v : simplexChains R ⟶ L)

variable {X Y Z : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ}
variable (U : P.Universal)
variable (C : Masullo.ADII.Higher.Weighted.Pairing ((transpose R).obj X)
  ((transpose R).obj Y) ((transpose R).obj Z))
variable (p q : ℕ) (x : ((total K).obj X).X p) (y : ((total L).obj Y).X q)

private theorem scalar_pair {A B D : ModuleCat.{0} R} (m : A →ₗ[R] B →ₗ[R] D)
    (a b : ℤ) (x : A) (y : B) : (a*b) • m x y = m (a • x) (b • y) := by
  rw [map_zsmul m a x, LinearMap.smul_apply, map_zsmul, smul_smul]

private theorem projection_off (hX : ∀ a n, n ≠ 0 → Limits.IsZero ((X.obj a).X n))
    (k : Fin (p+q+1)) (hk : k.val ≠ p) :
    projection M Z (p+q : ℤ) (-((p+q : ℕ) : ℤ)) 0 (by omega) ⦋p+q⦌
      (totalMul U C p q x y) (cut (pulled P u v) (p+q) k) = 0 := by
  unfold cut pair
  dsimp only
  rw [pulled_mulAt, projection_totalMul_at (r := -(k.val : ℤ) + p)
    (s := -((p+q-k.val : ℕ) : ℤ)+q) (hr := rfl) (hs := rfl)]
  have he := hX ⦋p+q⦌ (-(k.val : ℤ)+p) (by omega)
  have hz (b : (X.obj ⦋p+q⦌).X (-(k.val : ℤ)+p)) : b = 0 :=
    ConcreteCategory.congr_hom (he.eq_of_src (𝟙 _) 0) b
  erw [hz (projection K X _ _ _ _ _ x _), map_zero, LinearMap.zero_apply, smul_zero]
  rfl

private theorem cut_center :
    cut (pulled P u v) (p+q) ⟨p, by omega⟩ =
      pair (pulled P u v) (show p+q=p+q from rfl)
        (front (show p+q=p+q from rfl)) (back (show p+q=p+q from rfl)) := by
  suffices h : ∀ (j : ℕ) (e : p+j=p+q),
      pair (pulled P u v) e (front e) (back e) =
      pair (pulled P u v) (show p+q=p+q from rfl)
        (front (show p+q=p+q from rfl)) (back (show p+q=p+q from rfl)) from
    h (p+q-p) (by omega)
  intro j e
  have : j = q := by omega
  subst j
  rfl

/-- Evaluating the external multiplication against the paired weight
gives the cup product on the nose, with the common vertex counted in
both factors. Only the cut p survives for discrete coefficients. -/
theorem sample_product [M.IsStrictlyLE 0]
    (hX : ∀ a n, n ≠ 0 → Limits.IsZero ((X.obj a).X n)) :
    sample (X := Z) (comparison (pulled P u v)) (p+q)
      ((((total M).obj Z).XIsoOfEq (Nat.cast_add p q).symm).hom (totalMul U C p q x y)) =
    C.mul ⦋p+q⦌ 0 0
      ((X.map (front (show p+q=p+q from rfl))).f 0 (sample u p x))
      ((Y.map (back (show p+q=p+q from rfl))).f 0 (sample v q y)) := by
  rw [sample_map, sample_map]
  unfold sample
  rw [projection_XIsoOfEq, comparison_identity, diagonal, map_sum,
    Finset.sum_eq_single (⟨p, by omega⟩ : Fin (p+q+1))]
  · erw [cut_center, pair, pulled_mulAt, projection_totalMul_at (r := 0) (s := 0)
      (hr := neg_add_cancel _) (hs := neg_add_cancel _), Pairing.mulAt_rfl,
      Units.smul_def, smul_smul, sign_product]
    exact scalar_pair _ _ _ _ _
  · intro k _ hk
    exact projection_off P u v U C p q x y hX k (fun e => hk (Fin.ext e))
  · simp

end Masullo.ADI.Scholze.Construction.AW
