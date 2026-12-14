module

public import Masullo.ArithmeticDeformations.II.Sec7e_CellProducts

/-!
# The unit for products of cell weights

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
The empty family is a cell in degree zero. Joining it to another cell
preserves the order of every coordinate, so the sign is one in block
order. Composing restrictions then gives the formula in the chosen order.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory

section Block

variable (R : Type) [CommRing R] {I J : Type} [Fintype I] [Fintype J]
  (r : LinearOrder I) (s : LinearOrder J) {a : SimplexCategory}

/-- For an order-preserving bijection, restriction just reindexes the coordinates.
It suffices to check the proposed linear map on the generators in degrees `-n`. -/
private theorem restrict_eq_of_reindex (e : I ≃ J) (ho : restrictOrder e.toEmbedding s = r)
    (f : ∀ i : ℤ, ((cellWeight R s).X i).obj a →ₗ[R] ((cellWeight R r).X i).obj a)
    (hf : ∀ (n : ℕ) (x : Cells J a n), ∃ y : Cells I a n,
      (∀ i, coord y i = coord x (e i)) ∧
      f (-(n : ℤ)) (cellWeightGen R s x) = cellWeightGen R r y)
    (i : ℤ) (w : ((cellWeight R s).X i).obj a) :
    ((restrictWeight R r s e.toEmbedding).f i).app a w = f i w := by
  have h : ((restrictWeight R r s e.toEmbedding).f i).app a = ModuleCat.ofHom (f i) := by
    rcases lt_or_ge 0 i with hi | hi
    · have hz := (cellWeight R s).isZero_of_isStrictlyLE 0 i hi
      exact ((Functor.isZero_iff _).mp hz a).eq_of_src _ _
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hi
    apply cellWeight_gen_ext R s
    intro x
    obtain ⟨y, hy, hfy⟩ := hf n x
    have hs : Supported e.toEmbedding x.1.val := fun j hj ↦ (hj (e.surjective j)).elim
    have he : restrictCell e.toEmbedding x hs = y := cells_ext fun j ↦ (hy j).symm
    rw [restrictWeight_gen R r s _ x hs, ho, koszul_refl, Int.cast_one, one_smul, he]
    exact hfy.symm
  rw [h]
  rfl

variable [IsEmpty I]

private theorem empty_left (z : Cells I a 0) (i : ℤ) (w : ((cellWeight R s).X i).obj a) :
    ((restrictWeight R (sumLexOrder r s) s (Equiv.emptySum I J).toEmbedding).f i).app a w =
      (pairing R r s).mulAt a 0 i i (zero_add i) (cellWeightGen R r z) w := by
  have h : Function.Surjective (Sum.inr : J → I ⊕ J) := (Equiv.emptySum I J).symm.surjective
  refine restrict_eq_of_reindex R (sumLexOrder r s) s (Equiv.emptySum I J) ?_
    (fun j ↦ (pairing R r s).mulAt a 0 j j (zero_add j) (cellWeightGen R r z)) ?_ i w
  · apply LinearOrder.ext_lt
    exact h.forall.mpr fun x ↦ h.forall.mpr fun y ↦ (@Sum.lex_inr_inr I r.lt J s.lt x y).symm
  · intro n x
    refine ⟨join (zero_add n) z x, ?_, pairing_mulAt_gen R r s (zero_add n) z x⟩
    exact h.forall.mpr fun _ ↦ rfl

private theorem empty_right (z : Cells I a 0) (i : ℤ) (w : ((cellWeight R s).X i).obj a) :
    ((restrictWeight R (sumLexOrder s r) s (Equiv.sumEmpty J I).toEmbedding).f i).app a w =
      (pairing R s r).mulAt a i 0 i (add_zero i) w (cellWeightGen R r z) := by
  have h : Function.Surjective (Sum.inl : J → J ⊕ I) := (Equiv.sumEmpty J I).symm.surjective
  refine restrict_eq_of_reindex R (sumLexOrder s r) s (Equiv.sumEmpty J I) ?_
    (fun j ↦ ((pairing R s r).mulAt a j 0 j (add_zero j)).flip (cellWeightGen R r z)) ?_ i w
  · apply LinearOrder.ext_lt
    exact h.forall.mpr fun x ↦ h.forall.mpr fun y ↦ (@Sum.lex_inl_inl J s.lt I r.lt x y).symm
  · intro n x
    refine ⟨join (add_zero n) x z, ?_, pairing_mulAt_gen R s r (add_zero n) x z⟩
    exact h.forall.mpr fun _ ↦ rfl

end Block

attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)

variable (B : CommRingCat.{0}) (o : Orders)

section Transport

-- The two copies of the sum use the enumeration from FintypeCat and the
-- sum enumeration, respectively. The change of order restricts along the identity.
private theorem pull_block (I J K : FintypeCat.{0}) (u : (I ⊕ J) ↪ K) :
    restrictWeight B (sumLexOrder (o I) (o J)) (o K) u ≫ (blockIso B o I J).hom =
      (diagram B o).pull (I := sumI(I,J)) (J := K) u :=
  @restrictWeight_comp (I ⊕ J) (I ⊕ J) K (@FintypeCat.fintype sumI(I,J))
    (inferInstance : Fintype (I ⊕ J)) _ B _
    (o sumI(I,J)) (sumLexOrder (o I) (o J)) (o K) (.refl _) u

private theorem unit_of_block (I J K : FintypeCat.{0}) (u : (I ⊕ J) ↪ K)
    (a : SimplexCategory) (i j k : ℤ) (h : i + j = k)
    (x : (((diagram B o).K I).X i).obj a) (y : (((diagram B o).K J).X j).obj a)
    (w : (((diagram B o).K K).X k).obj a)
    (hw : ((restrictWeight B (sumLexOrder (o I) (o J)) (o K) u).f k).app a w =
      (pairing B (o I) (o J)).mulAt a i j k h x y) :
    HEq ((((diagram B o).pull (I := sumI(I,J)) (J := K) u).f k).app a w)
      (((products B o).pair I J).mul a i j x y) := by
  refine HEq.trans (heq_of_eq ?_) (((products B o).pair I J).mulAt_heq a i j k h x y)
  rw [← pull_block B o I J K u]
  exact (congrArg (fun z ↦ ((blockIso B o I J).hom.f k).app a z) hw).trans
    ((pairing B (o I) (o J)).post_mulAt (blockIso B o I J) a i j k h x y).symm

private def emptyCell (E : FintypeCat.{0}) [IsEmpty E] (a : SimplexCategory) : Cells E a 0 :=
  ofCoords (fun i ↦ isEmptyElim i) (by simp only [Fintype.sum_empty])

end Transport

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the generator of the empty family augments to one. Multiplying
on either side by this generator gives pullback along the unit bijection. -/
theorem products_unital_explicit :
    ∀ a : SimplexCategory, ∃ e : (((diagram B o).K emptyI).X 0).obj a,
      (show B from (((diagram B o).ε emptyI).f 0).app a e) = 1 ∧
      ∀ (I : FintypeCat.{0}) (i : ℤ) (w : (((diagram B o).K I).X i).obj a),
        HEq ((((diagram B o).pull (I := sumI(emptyI,I)) (J := I)
          (Equiv.emptySum (Fin 0) I).toEmbedding).f i).app a w)
          (((products B o).pair emptyI I).mul a 0 i e w) ∧
        HEq ((((diagram B o).pull (I := sumI(I,emptyI)) (J := I)
          (Equiv.sumEmpty I (Fin 0)).toEmbedding).f i).app a w)
          (((products B o).pair I emptyI).mul a i 0 w e) := by
  intro a
  let _ : Fintype (Fin 0) := @FintypeCat.fintype emptyI
  let z := emptyCell emptyI a
  let e := cellWeightGen B (o emptyI) z
  refine ⟨e, weightAugmentation_gen B (o emptyI) z, ?_⟩
  intro I i w
  exact ⟨unit_of_block B o emptyI I I (Equiv.emptySum (Fin 0) I).toEmbedding a 0 i i
      (zero_add i) e w w (empty_left B (o emptyI) (o I) z i w),
    unit_of_block B o I emptyI I (Equiv.sumEmpty I (Fin 0)).toEmbedding a i 0 i
      (add_zero i) w e w (empty_right B (o emptyI) (o I) z i w)⟩

end Masullo.ADII.Higher.Weighted.Cell
