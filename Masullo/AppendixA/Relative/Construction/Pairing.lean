module

public import Masullo.AppendixA.Relative.Construction.AlexanderWhitney

/-! How the signs in the simplex comparison cancel the total product sign. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory SimplexCategory Masullo.ADII.Higher.Weighted
open scoped Simplicial

variable {R : Type} [CommRing R]
variable {K L M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
variable (P : Masullo.ADII.Higher.Weighted.Pairing K L M)
variable (u : simplexChains R ⟶ K) (v : simplexChains R ⟶ L)

/-- A pair of comparisons from the standard chains gives a pairing on
standard chains with values in the original product weight. -/
@[expose] def pulled :
    Masullo.ADII.Higher.Weighted.Pairing (simplexChains R) (simplexChains R) M where
  mul a i j := (P.mul a i j).compl₁₂ ((u.f i).app a).hom ((v.f j).app a).hom
  natural f i j x y := by
    simp only [LinearMap.compl₁₂_apply]
    erw [P.natural, ← (u.f i).naturality_apply, ← (v.f j).naturality_apply]
  leibniz a i j x y := by
    simp only [LinearMap.compl₁₂_apply]
    rw [P.leibniz]
    have eu := ConcreteCategory.congr_hom (NatTrans.congr_app (u.comm i (i+1)) a) x
    have ev := ConcreteCategory.congr_hom (NatTrans.congr_app (v.comm j (j+1)) a) y
    simp only [NatTrans.comp_app, ModuleCat.comp_apply] at eu ev
    rw [eu, ev]

theorem pulled_mulAt (a : SimplexCategory) (i j n : ℤ) (h : i+j=n) x y :
    (pulled P u v).mulAt a i j n h x y =
      P.mulAt a i j n h ((u.f i).app a x) ((v.f j).app a y) := rfl

@[expose] def sign (p : ℕ) : ℤ := (-1 : ℤ) ^ (p*(p+1)/2)

private theorem triangle (p q : ℕ) :
    (p+q)*(p+q+1)/2 = p*(p+1)/2 + q*(q+1)/2 + p*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← add_assoc, Nat.succ_mul, Nat.mul_succ (p+q) (p+q+1),
      Nat.succ_mul q, Nat.mul_succ q (q+1), Nat.mul_succ p q]
    omega

theorem sign_product (p q : ℕ) :
    sign (p+q) * (((q : ℤ)*(-(p : ℤ))).negOnePow : ℤ) = sign p * sign q := by
  unfold sign
  rw [triangle, pow_add, pow_add, mul_neg, Int.negOnePow_neg, mul_comm (q : ℤ),
    ← Int.natCast_mul, Int.coe_negOnePow_natCast, mul_assoc, ← pow_add (-1 : ℤ) (p*q) (p*q), ← two_mul, pow_mul]
  simp

variable {X Y Z : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

/-- Signed evaluation on an identity simplex, before passing to normalized cochains. -/
@[expose] def sample (n : ℕ) (x : ((total K).obj X).X n) : (X.obj ⦋n⦌).X 0 :=
  sign n • projection K X n (-(n : ℤ)) 0 (neg_add_cancel _) ⦋n⦌ x
    ((u.f _).app _ (simplexChainGen R (𝟙 ⦋n⦌)))

theorem sample_map (n : ℕ) (x : ((total K).obj X).X n)
    {a : SimplexCategory} (f : ⦋n⦌ ⟶ a) :
    (X.map f).f 0 (sample u n x) =
      sign n • projection K X n (-(n : ℤ)) 0 (neg_add_cancel _) a x
        ((u.f _).app _ (simplexChainGen R f)) := by
  unfold sample
  rw [map_zsmul, ← projection_naturality, ← (u.f _).naturality_apply, simplexChainGen_map,
    Category.id_comp]

end Masullo.ADI.Scholze.Construction.AW
