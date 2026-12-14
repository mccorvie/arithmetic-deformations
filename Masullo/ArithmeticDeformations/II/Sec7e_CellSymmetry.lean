module

public import Masullo.ArithmeticDeformations.II.Sec7e_CellProducts

/-!
# Graded symmetry of the cell products

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
In the resolution of the constant diagram, exchanging two blocks crosses
each simplex in the first block with each simplex in the second. The sign
is therefore determined by the two total degrees.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory

section BlockOrder

variable (R : Type) [CommRing R] {I J : Type} [Fintype I] [Fintype J]
  (r : LinearOrder I) (s : LinearOrder J) {a : SimplexCategory} {n m k : ℕ}

private theorem restrictWeight_swap_join (h : n + m = k) (h' : m + n = k)
    (x : Cells I a n) (y : Cells J a m) :
    (((restrictWeight R (sumLexOrder r s) (sumLexOrder s r)
        (Equiv.sumComm I J).toEmbedding).f (-(k : ℤ))).app a).hom
      (cellWeightGen R (sumLexOrder s r) (join h' y x)) =
    (-(n : ℤ) * -(m : ℤ)).negOnePow •
      cellWeightGen R (sumLexOrder r s) (join h x y) := by
  have hs : Supported (Equiv.sumComm I J).toEmbedding (join h' y x).1.val :=
    fun z hz ↦ (hz ((Equiv.sumComm I J).surjective z)).elim
  have hc : restrictCell (Equiv.sumComm I J).toEmbedding (join h' y x) hs = join h x y := by
    apply cells_ext
    rintro (i | j) <;> rfl
  rw [restrictWeight_gen _ _ _ _ _ hs, ← dim_restrictCell _ _ hs, hc, join_dims,
    koszul_symm, koszul_sumComm, x.1.property, y.1.property, Int.cast_smul_eq_zsmul,
    Units.smul_def, neg_mul_neg, ← Nat.cast_mul, Int.coe_negOnePow_natCast]

-- Compare the two bilinear maps one input at a time on the cell bases.
private theorem weight_swap_ext {M N : ModuleCat.{0} R}
    (f : ((cellWeight R r).X (-(n : ℤ))).obj a →ₗ[R]
      ((cellWeight R s).X (-(m : ℤ))).obj a →ₗ[R] M)
    (g : ((cellWeight R s).X (-(m : ℤ))).obj a →ₗ[R]
      ((cellWeight R r).X (-(n : ℤ))).obj a →ₗ[R] N)
    (l : N ⟶ M) (c : ℤˣ) (h : ∀ (x : Cells I a n) (y : Cells J a m),
      l (g (cellWeightGen R s y) (cellWeightGen R r x)) =
      c • f (cellWeightGen R r x) (cellWeightGen R s y))
    (u : ((cellWeight R r).X (-(n : ℤ))).obj a) (v : ((cellWeight R s).X (-(m : ℤ))).obj a) :
    l (g v u) = c • f u v := by
  have he : ModuleCat.ofHom (g.flip.compr₂ l.hom) = ModuleCat.ofHom (c • f) := by
    apply cellWeight_gen_ext R r
    intro x
    have h₂ : ModuleCat.ofHom ((g.flip.compr₂ l.hom) (cellWeightGen R r x)) =
        ModuleCat.ofHom ((c • f) (cellWeightGen R r x)) :=
      cellWeight_gen_ext R s (fun y ↦ h x y)
    exact congrArg ModuleCat.Hom.hom h₂
  exact DFunLike.congr_fun (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) u) v

private theorem pairing_swap_nonpos (h : n + m = k)
    (u : ((cellWeight R r).X (-(n : ℤ))).obj a) (v : ((cellWeight R s).X (-(m : ℤ))).obj a) :
    ((restrictWeight R (sumLexOrder r s) (sumLexOrder s r)
        (Equiv.sumComm I J).toEmbedding).f (-(k : ℤ))).app a
      ((pairing R s r).mulAt a (-(m : ℤ)) (-(n : ℤ)) (-(k : ℤ)) (by omega) v u) =
    (-(n : ℤ) * -(m : ℤ)).negOnePow •
      (pairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega) u v := by
  have h' : m + n = k := (Nat.add_comm m n).trans h
  refine weight_swap_ext R r s (a := a) (n := n) (m := m)
    ((pairing R r s).mulAt a _ _ (-(k : ℤ)) (by omega))
    ((pairing R s r).mulAt a _ _ (-(k : ℤ)) (by omega))
    _ _ ?_ u v
  intro x y
  erw [pairing_mulAt_gen R s r h' y x, pairing_mulAt_gen R r s h x y]
  exact restrictWeight_swap_join R r s h h' x y

local notation "K(" t ")" => HomologicalComplex.extend (chains R t) ComplexShape.embeddingDownNat

private theorem weight_pos_eq_zero {i : ℤ} (hi : 0 < i)
    (u : ((K(r)).X i).obj a) : u = 0 := by
  have hz := (cellWeight R r).isZero_of_isStrictlyLE 0 i hi
  exact (ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp hz a)).elim u 0

private theorem pairing_swap (i j t : ℤ) (h : i + j = t) (h' : j + i = t)
    (u : ((K(r)).X i).obj a) (v : ((K(s)).X j).obj a) :
    ((restrictWeight R (sumLexOrder r s) (sumLexOrder s r)
        (Equiv.sumComm I J).toEmbedding).f t).app a
      ((pairing R s r).mulAt a j i t h' v u) =
    (i * j).negOnePow • (pairing R r s).mulAt a i j t h u v := by
  have hz := map_zero (((restrictWeight R (sumLexOrder r s) (sumLexOrder s r)
    (Equiv.sumComm I J).toEmbedding).f t).app a).hom
  rcases lt_or_ge 0 i with hi | hi
  · simp only [weight_pos_eq_zero R r hi u, map_zero, LinearMap.zero_apply, smul_zero]
    exact hz
  rcases lt_or_ge 0 j with hj | hj
  · simp only [weight_pos_eq_zero R s hj v, map_zero, LinearMap.zero_apply, smul_zero]
    exact hz
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hi
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hj
  obtain rfl : t = -((n + m : ℕ) : ℤ) := by omega
  exact pairing_swap_nonpos R r s rfl u v

end BlockOrder

attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

section Transport

variable (B : CommRingCat.{0}) (o : Orders) (I J : FintypeCat.{0})

-- Compose the restrictions before evaluating them. The block orders use the
-- sum Fintype and the diagram uses the Fintype chosen for the bundled sum.
private theorem blockIso_swap :
    (blockIso B o J I).hom ≫ (diagram B o).pull
        (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding =
    restrictWeight B (sumLexOrder (o I) (o J)) (sumLexOrder (o J) (o I))
        (Equiv.sumComm I J).toEmbedding ≫ (blockIso B o I J).hom := by
  have h₁ := @restrictWeight_comp (I ⊕ J) (J ⊕ I) (J ⊕ I)
    (@FintypeCat.fintype sumI(I,J)) (@FintypeCat.fintype sumI(J,I)) (instFintypeSum J I)
    B _ (o sumI(I,J)) (o sumI(J,I)) (sumLexOrder (o J) (o I))
    (Equiv.sumComm I J).toEmbedding (.refl _)
  have h₂ := @restrictWeight_comp (I ⊕ J) (I ⊕ J) (J ⊕ I)
    (@FintypeCat.fintype sumI(I,J)) (instFintypeSum I J) (instFintypeSum J I)
    B _ (o sumI(I,J)) (sumLexOrder (o I) (o J)) (sumLexOrder (o J) (o I))
    (.refl _) (Equiv.sumComm I J).toEmbedding
  exact h₁.trans h₂.symm

-- Apply the commuting square of restrictions to a pairing identity in a
-- common target degree.
private theorem post_swap {R : Type} [CommRing R]
    {K L M N M' N' : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ}
    (P : Pairing K L M) (Q : Pairing L K N) (e : M ≅ M') (f : N ≅ N')
    (l : N ⟶ M) (l' : N' ⟶ M') (he : f.hom ≫ l' = l ≫ e.hom)
    (a : SimplexCategory) (i j t : ℤ) (h : i + j = t) (h' : j + i = t)
    (u : (K.X i).obj a) (v : (L.X j).obj a)
    (hs : (l.f t).app a (Q.mulAt a j i t h' v u) =
      (i * j).negOnePow • P.mulAt a i j t h u v) :
    (l'.f t).app a ((Q.post f).mulAt a j i t h' v u) =
      (i * j).negOnePow • (P.post e).mulAt a i j t h u v := by
  rw [Pairing.post_mulAt, Pairing.post_mulAt, ← ModuleCat.comp_apply, ← NatTrans.comp_app,
    ← HomologicalComplex.comp_f, he, HomologicalComplex.comp_f, NatTrans.comp_app,
    ModuleCat.comp_apply, hs]
  simp only [Units.smul_def, map_zsmul]

private theorem products_swap_mulAt (a : SimplexCategory) (i j t : ℤ)
    (h : i + j = t) (h' : j + i = t)
    (u : (((diagram B o).K I).X i).obj a) (v : (((diagram B o).K J).X j).obj a) :
    (((diagram B o).pull (I := sumI(I,J)) (J := sumI(J,I))
        (Equiv.sumComm I J).toEmbedding).f t).app a
      (((products B o).pair J I).mulAt a j i t h' v u) =
    (i * j).negOnePow • ((products B o).pair I J).mulAt a i j t h u v := by
  exact post_swap (pairing B (o I) (o J)) (pairing B (o J) (o I))
    (blockIso B o I J) (blockIso B o J I)
    (restrictWeight B (sumLexOrder (o I) (o J)) (sumLexOrder (o J) (o I))
      (Equiv.sumComm I J).toEmbedding)
    ((diagram B o).pull (I := sumI(I,J)) (J := sumI(J,I)) (Equiv.sumComm I J).toEmbedding)
    (blockIso_swap B o I J) a i j t h h' u v (pairing_swap B (o I) (o J) i j t h h' u v)

private theorem signed_mulAt_heq {K L M : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} B) ℤ}
    (P : Pairing K L M) (a : SimplexCategory) (i j t : ℤ) (h : i + j = t)
    (u : (K.X i).obj a) (v : (L.X j).obj a) :
    HEq ((i * j).negOnePow • P.mulAt a i j t h u v)
      ((i * j).negOnePow • P.mul a i j u v) := by
  subst t
  rw [Pairing.mulAt_rfl]

end Transport

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: pulling the reversed product back along the block swap
gives the Koszul sign for the two cochain degrees, for any choice of orders.
This states `(products B o).Symmetric` in full because its defining module
does not expose the predicate's body. -/
theorem products_symmetric (B : CommRingCat.{0}) (o : Orders) :
    ∀ (I J : FintypeCat.{0}) (a : SimplexCategory) (i j : ℤ)
      (u : (((diagram B o).K I).X i).obj a) (v : (((diagram B o).K J).X j).obj a),
      HEq ((((diagram B o).pull (I := sumI(I,J)) (J := sumI(J,I))
        (Equiv.sumComm I J).toEmbedding).f _).app a (((products B o).pair J I).mul a j i v u))
        ((i * j).negOnePow • ((products B o).pair I J).mul a i j u v) := by
  intro I J a i j u v
  have h := products_swap_mulAt B o I J a i j (j + i) (add_comm i j) rfl u v
  rw [Pairing.mulAt_rfl] at h
  exact (heq_of_eq h).trans
    (signed_mulAt_heq B ((products B o).pair I J) a i j (j + i) (add_comm i j) u v)

end Masullo.ADII.Higher.Weighted.Cell
