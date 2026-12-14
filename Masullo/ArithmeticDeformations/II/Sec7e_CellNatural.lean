module

public import Masullo.ArithmeticDeformations.II.Sec7e_CellProducts

/-!
# Naturality of the cell products

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
In the cell resolution, restriction along a sum of injections commutes
with joining the two blocks. We first work in block order, where support
and the Koszul sign split, then use composition of restrictions to pass
to the chosen orders on the two disjoint unions.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory

section Blocks

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  (R : Type) [CommRing R] (r : LinearOrder I) (s : LinearOrder J)
  (t : LinearOrder K) (q : LinearOrder L) (u : I ↪ K) (v : J ↪ L)
  {a : SimplexCategory} {n m k : ℕ}

private theorem restrictCell_join (h : n + m = k) (x : Cells K a n) (y : Cells L a m)
    (hx : Supported u x.1.val) (hy : Supported v y.1.val)
    (hxy : Supported (u.sumMap v) (join h x y).1.val) :
    restrictCell (u.sumMap v) (join h x y) hxy =
      join h (restrictCell u x hx) (restrictCell v y hy) := by
  apply cells_ext
  rintro (i | j) <;> rfl

-- Give the pairing the same presentation of its complexes as `restrictWeight`.
private def blockPairing :
    Pairing (cellWeight R r) (cellWeight R s) (cellWeight R (sumLexOrder r s)) :=
  pairing R r s

private theorem pairing_mulAt_cellWeightGen (h : n + m = k) (x : Cells I a n) (y : Cells J a m) :
    (blockPairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        (cellWeightGen R r x) (cellWeightGen R s y) =
      cellWeightGen R (sumLexOrder r s) (join h x y) :=
  pairing_mulAt_gen R r s h x y

private theorem restrictWeight_pairing_gen (h : n + m = k) (x : Cells K a n) (y : Cells L a m) :
    (((restrictWeight R (sumLexOrder r s) (sumLexOrder t q) (u.sumMap v)).f (-(k : ℤ))).app a).hom
      ((blockPairing R t q).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        (cellWeightGen R t x) (cellWeightGen R q y)) =
    (blockPairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
      ((((restrictWeight R r t u).f (-(n : ℤ))).app a).hom (cellWeightGen R t x))
      ((((restrictWeight R s q v).f (-(m : ℤ))).app a).hom (cellWeightGen R q y)) := by
  rw [pairing_mulAt_cellWeightGen R t q h]
  have hs : Supported (u.sumMap v) (join h x y).1.val ↔
      Supported u x.1.val ∧ Supported v y.1.val := by
    rw [join_dims, supported_sumMap_iff]
  by_cases hxy : Supported (u.sumMap v) (join h x y).1.val
  · obtain ⟨hx, hy⟩ := hs.mp hxy
    rw [restrictWeight_gen R _ _ _ _ hxy, restrictCell_join u v h x y hx hy,
      join_dims, koszul_pull_sumMap, Int.cast_mul, mul_smul,
      restrictWeight_gen R r t u x hx, restrictWeight_gen R s q v y hy,
      LinearMap.map_smul₂, map_smul, pairing_mulAt_cellWeightGen R r s h]
  · rw [restrictWeight_gen_zero R _ _ _ _ hxy]
    by_cases hx : Supported u x.1.val
    · have hy : ¬ Supported v y.1.val := fun hy ↦ hxy (hs.mpr ⟨hx, hy⟩)
      rw [restrictWeight_gen_zero R s q v y hy, map_zero]
    · rw [restrictWeight_gen_zero R r t u x hx, map_zero, LinearMap.zero_apply]

private theorem weight_bilinear_ext {M : ModuleCat.{0} R}
    {f g : ((cellWeight R r).X (-(n : ℤ))).obj a →ₗ[R]
      ((cellWeight R s).X (-(m : ℤ))).obj a →ₗ[R] M}
    (h : ∀ (x : Cells I a n) (y : Cells J a m),
      f (cellWeightGen R r x) (cellWeightGen R s y) =
      g (cellWeightGen R r x) (cellWeightGen R s y)) : f = g := by
  have h₁ : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply cellWeight_gen_ext R r
    intro x
    have h₂ : ModuleCat.ofHom (f (cellWeightGen R r x)) =
        ModuleCat.ofHom (g (cellWeightGen R r x)) :=
      cellWeight_gen_ext R s (h x)
    exact congrArg ModuleCat.Hom.hom h₂
  exact congrArg ModuleCat.Hom.hom h₁

private theorem weight_eq_zero {i : ℤ} (hi : 0 < i) (x : ((cellWeight R r).X i).obj a) :
    x = 0 := by
  have h := (cellWeight R r).isZero_of_isStrictlyLE 0 i hi
  have e : 𝟙 ((cellWeight R r).X i) = 0 := h.eq_of_src _ _
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app e a)) x

private theorem restrictWeight_pairing (a : SimplexCategory) (i j d : ℤ) (hd : i + j = d)
    (w : ((cellWeight R t).X i).obj a) (z : ((cellWeight R q).X j).obj a) :
    (((restrictWeight R (sumLexOrder r s) (sumLexOrder t q) (u.sumMap v)).f d).app a).hom
        ((blockPairing R t q).mulAt a i j d hd w z) =
      (blockPairing R r s).mulAt a i j d hd
        ((((restrictWeight R r t u).f i).app a).hom w)
        ((((restrictWeight R s q v).f j).app a).hom z) := by
  rcases lt_or_ge 0 i with hi | hi
  · simp only [weight_eq_zero R t hi w, map_zero, LinearMap.zero_apply]
  rcases lt_or_ge 0 j with hj | hj
  · simp only [weight_eq_zero R q hj z, map_zero]
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hi
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hj
  obtain rfl : d = -((n + m : ℕ) : ℤ) := by omega
  have e : ((blockPairing R t q).mulAt a _ _ _ hd).compr₂
        (((restrictWeight R (sumLexOrder r s) (sumLexOrder t q) (u.sumMap v)).f _).app a).hom =
      ((blockPairing R r s).mulAt a _ _ _ hd).compl₁₂
        (((restrictWeight R r t u).f _).app a).hom (((restrictWeight R s q v).f _).app a).hom := by
    apply weight_bilinear_ext
    exact restrictWeight_pairing_gen R r s t q u v rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun e w) z

end Blocks

attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (B : CommRingCat.{0}) (o : Orders)

section Transport

-- The two presentations of each sum need not have definitionally equal
-- Fintype instances. Compose through the identity embeddings in `blockIso`.
private theorem blockIso_pull {I J K L : FintypeCat.{0}} (u : I ↪ K) (v : J ↪ L) :
    (blockIso B o K L).hom ≫
        (diagram B o).pull (I := sumI(I,J)) (J := sumI(K,L)) (u.sumMap v) =
      restrictWeight B (sumLexOrder (o I) (o J)) (sumLexOrder (o K) (o L)) (u.sumMap v) ≫
        (blockIso B o I J).hom := by
  exact (@restrictWeight_comp (I ⊕ J) (K ⊕ L) (K ⊕ L)
    (@FintypeCat.fintype sumI(I,J)) (@FintypeCat.fintype sumI(K,L)) (instFintypeSum K L)
    B _ (o sumI(I,J)) (o sumI(K,L)) (sumLexOrder (o K) (o L)) (u.sumMap v) (.refl _)).trans
      (@restrictWeight_comp (I ⊕ J) (I ⊕ J) (K ⊕ L)
        (@FintypeCat.fintype sumI(I,J)) (instFintypeSum I J) (instFintypeSum K L)
        B _ (o sumI(I,J)) (sumLexOrder (o I) (o J)) (sumLexOrder (o K) (o L))
        (.refl _) (u.sumMap v)).symm

end Transport

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: joining weights is natural for a pair of finite injections,
for any choice of orders on the finite sets. -/
theorem products_compatible_apply {I J K L : FintypeCat.{0}} (u : I ↪ K) (v : J ↪ L)
    (a : SimplexCategory) (i j : ℤ) (w : (((diagram B o).K K).X i).obj a)
    (z : (((diagram B o).K L).X j).obj a) :
    (((diagram B o).pull (I := sumI(I,J)) (J := sumI(K,L)) (u.sumMap v)).f _).app a
        (((products B o).pair K L).mul a i j w z) =
      ((products B o).pair I J).mul a i j
        ((((diagram B o).pull u).f i).app a w) ((((diagram B o).pull v).f j).app a z) := by
  have e := restrictWeight_pairing B (o I) (o J) (o K) (o L) u v a i j (i + j) rfl w z
  rw [Pairing.mulAt_rfl, Pairing.mulAt_rfl] at e
  have h := NatTrans.congr_app (HomologicalComplex.congr_hom (blockIso_pull B o u v) (i + j)) a
  exact (ConcreteCategory.congr_hom h ((pairing B (o K) (o L)).mul a i j w z)).trans
    (congrArg (((blockIso B o I J).hom.f (i + j)).app a).hom e)

end Masullo.ADII.Higher.Weighted.Cell
