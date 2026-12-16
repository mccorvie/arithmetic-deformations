module

public import Masullo.AppendixA.Relative.Construction.Faces

/-! The two contributions to the boundary of a cut simplex. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory SimplexCategory Masullo.ADII.Higher.Weighted
open scoped Simplicial


variable {R : Type} [CommRing R]
variable {M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
variable (P : Masullo.ADII.Higher.Weighted.Pairing (simplexChains R) (simplexChains R) M) {i j n : ℕ} {a : SimplexCategory}

/-- Apply the pairing to two simplices with specified total degree. -/
@[expose] def pair (h : i+j=n) (f : ⦋i⦌ ⟶ a) (g : ⦋j⦌ ⟶ a) : (M.X (-(n : ℤ))).obj a :=
  P.mulAt a (-(i : ℤ)) (-(j : ℤ)) (-(n : ℤ)) (by omega)
    (simplexChainGen R f) (simplexChainGen R g)

theorem map_pair (h : i+j=n) (f : ⦋i⦌ ⟶ a) (g : ⦋j⦌ ⟶ a) {b : SimplexCategory} (u : a ⟶ b) :
    (M.X (-(n : ℤ))).map u (pair P h f g) = pair P h (f ≫ u) (g ≫ u) := by
  unfold pair
  rw [P.natural_mulAt, simplexChainGen_map, simplexChainGen_map]

@[expose] def left (h : i+j=n+1) (f : ⦋i⦌ ⟶ a) (g : ⦋j⦌ ⟶ a) : (M.X (-(n : ℤ))).obj a :=
  P.mulAt a (-(i : ℤ)+1) (-(j : ℤ)) (-(n : ℤ)) (by omega)
    (((simplexChains R).d (-(i : ℤ)) (-(i : ℤ)+1)).app a (simplexChainGen R f)) (simplexChainGen R g)

@[expose] def right (h : i+j=n+1) (f : ⦋i⦌ ⟶ a) (g : ⦋j⦌ ⟶ a) : (M.X (-(n : ℤ))).obj a :=
  P.mulAt a (-(i : ℤ)) (-(j : ℤ)+1) (-(n : ℤ)) (by omega)
    (simplexChainGen R f) (((simplexChains R).d (-(j : ℤ)) (-(j : ℤ)+1)).app a (simplexChainGen R g))

private theorem reindex (h : i+j=n+1) (f : ⦋i⦌ ⟶ a) (g : ⦋j⦌ ⟶ a)
    (t : ℤ) (ht : t = -((n+1 : ℕ) : ℤ)+1) :
    (M.d (-((n+1 : ℕ) : ℤ)) t).app a (pair P h f g) =
      P.mulAt a (-(i : ℤ)+1) (-(j : ℤ)) t (by omega)
        (((simplexChains R).d _ _).app a (simplexChainGen R f)) (simplexChainGen R g) +
      (-(i : ℤ)).negOnePow • P.mulAt a (-(i : ℤ)) (-(j : ℤ)+1) t (by omega)
        (simplexChainGen R f) (((simplexChains R).d _ _).app a (simplexChainGen R g)) := by
  subst t
  exact P.d_mulAt _ _ _ _ _ _ _

theorem d_pair (h : i+j=n+1) (f : ⦋i⦌ ⟶ a) (g : ⦋j⦌ ⟶ a) :
    (M.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))).app a (pair P h f g) =
      left P h f g + (-1 : ℤ)^i • right P h f g := by
  rw [reindex P h f g _ (by omega), Int.negOnePow_neg, Units.smul_def, Int.coe_negOnePow_natCast]
  rfl

private theorem left_index (h : i+1+j=n+1) (f : ⦋i+1⦌ ⟶ a) (g : ⦋j⦌ ⟶ a)
    (t : ℤ) (ht : t = -((i+1 : ℕ) : ℤ)+1) :
    left P h f g = P.mulAt a t (-(j : ℤ)) (-(n : ℤ)) (by omega)
      (((simplexChains R).d _ _).app a (simplexChainGen R f)) (simplexChainGen R g) := by subst t; rfl

private theorem right_index (h : i+(j+1)=n+1) (f : ⦋i⦌ ⟶ a) (g : ⦋j+1⦌ ⟶ a)
    (t : ℤ) (ht : t = -((j+1 : ℕ) : ℤ)+1) :
    right P h f g = P.mulAt a (-(i : ℤ)) t (-(n : ℤ)) (by omega)
      (simplexChainGen R f) (((simplexChains R).d _ _).app a (simplexChainGen R g)) := by subst t; rfl

theorem left_succ (h : i+1+j=n+1) (f : ⦋i+1⦌ ⟶ a) (g : ⦋j⦌ ⟶ a) :
    left P h f g = ∑ k : Fin (i+2), (-1 : ℤ)^k.val • pair P (show i+j=n by omega)
      (δ k ≫ f) g := by
  rw [left_index P h f g (-(i : ℤ)) (by omega), simplexChains_d_gen, map_sum,
    LinearMap.sum_apply]
  simp only [pair, map_zsmul, LinearMap.smul_apply]

theorem right_succ (h : i+(j+1)=n+1) (f : ⦋i⦌ ⟶ a) (g : ⦋j+1⦌ ⟶ a) :
    right P h f g = ∑ k : Fin (j+2), (-1 : ℤ)^k.val • pair P (show i+j=n by omega)
      f (δ k ≫ g) := by
  rw [right_index P h f g (-(j : ℤ)) (by omega), simplexChains_d_gen, map_sum]
  simp only [pair, map_zsmul]

end Masullo.ADI.Scholze.Construction.AW
