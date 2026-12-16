module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Base

/-! Complete I.3.5.5.1. Insert the fibre variables in the common block
without changing any of the repeated labels, including labels equal to
one of the fibre coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R]
variable (E : (smoothAlgebras R).FullSubcategory)

variable {e : ℕ} (L : RelFrame d e R E.obj)
local notation "F" => RelFrame.base L
local notation "G" => RelFrame.total L
local notation "B" => baseObject E.obj
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "k[" V "," a "]" => (SimplexCategory.len a + 1) * Finset.card (Subtype.val V)

open CategoryTheory.Limits ToricPresentation

theorem common_base (i : Fin d) :
    baseValue G (B) (Fin.castAdd e i) = baseValue F E i := by
  change MvPolynomial.aeval L.coords (MvPolynomial.X (Fin.castAdd e i)) = _
  rw [MvPolynomial.aeval_X, RelFrame.coords, Fin.append_left]
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Keep all the old
generators on passing to the larger common block. -/
@[expose] def labels (V : generators F E) : generators G (B) :=
  ⟨V.val, by
    apply top_unique
    refine (show ⊤ ≤ Algebra.adjoin ℤ (Set.range (baseValue F E) ∪ (V.val : Set E.obj))
      from V.property.ge).trans ?_
    apply Algebra.adjoin_mono
    exact Set.union_subset_union (Set.range_subset_iff.mpr
      (fun i => ⟨Fin.castAdd e i, common_base E L i⟩)) (Set.Subset.refl _)⟩

section
variable (V : generators L.base E) (a : SimplexCategory)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The map of variables
inserts a single common block between the base and moving coordinates. -/
@[expose] def insertIndex : Fin (d+k[V,a]) → Fin (d+e+k[V,a]) :=
  fun i => indices G (labels E L V) a (Sum.map (Fin.castAdd e) id ((indices F V a).symm i))

theorem insert_base (i : Fin d) :
    insertIndex E L V a (indices F V a (.inl i)) =
      indices G (labels E L V) a (.inl (Fin.castAdd e i)) := by
  rw [insertIndex, Equiv.symm_apply_apply]
  rfl

theorem insert_moving (j : Fin (a.len+1)) (v : V.val) :
    insertIndex E L V a (indices F V a (.inr (j,v))) =
      indices G (labels E L V) a (.inr (j,v)) := by
  rw [insertIndex, Equiv.symm_apply_apply]
  rfl

theorem insert_avoids (j : Fin e) (i : Fin (d+k[V,a])) :
    insertIndex E L V a i ≠ indices G (labels E L V) a (.inl (Fin.natAdd d j)) := by
  obtain ⟨i | ⟨s,v⟩,rfl⟩ := (indices F V a).surjective i
  · rw [insert_base]
    intro h
    have hh := congrArg Fin.val (Sum.inl.inj ((indices G (labels E L V) a).injective h))
    rw [Fin.val_castAdd, Fin.val_natAdd] at hh
    omega
  · rw [insert_moving]
    intro h
    cases (indices G (labels E L V) a).injective h

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The identity on E,
with the indicated inclusion of polynomial labels. -/
@[expose] def insertion : LabelledMap (presentation F V a) (presentation G (labels E L V) a) where
  φ := 𝟙 _
  v := insertIndex E L V a
  eval_eq i := by
    change Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.id ℤ E.obj)
      ((toric F V a).ε (MvPolynomial.X i)) =
      (toric G (labels E L V) a).ε (MvPolynomial.X (insertIndex E L V a i))
    rw [Algebra.TensorProduct.map_id, AlgHom.id_apply, toric_eval, toric_eval]
    obtain ⟨i | ⟨s,v⟩,rfl⟩ := (indices F V a).surjective i
    · rw [insert_base]
      have h₁ := evaluation_base F V a i
      have h₂ := evaluation_base G (labels E L V) a (Fin.castAdd e i)
      rw [basePolynomial, MvPolynomial.rename_X] at h₁ h₂
      exact h₁.trans ((congrArg (fun z : E.obj => (1 : S) ⊗ₜ[ℤ] z)
        (common_base E L i).symm).trans h₂.symm)
    · rw [insert_moving]
      exact (evaluation_Y F V a s v).trans (evaluation_Y G (labels E L V) a s v).symm

/-- The resulting map on the actual finite Habiro envelopes. -/
@[expose] def insertStage :
    (toric F V a).habiroEnvelope ⟶ (toric G (labels E L V) a).habiroEnvelope :=
  habiroEnvelopeMap (insertion E L V a).toPresentationMap

theorem insertStage_polynomial (p : P[d+k[V,a]]) :
    insertStage E L V a (coefficient F V a p) =
      coefficient G (labels E L V) a (MvPolynomial.rename (insertIndex E L V a) p) := by
  let u := insertion E L V a
  refine (habiroEnvelopeMap_apply (U := toric F V a) (V := toric G (labels E L V) a)
    u.toPresentationMap (algebraMap _ _ p)).trans ?_
  apply congrArg (toric G (labels E L V) a).toHabiroEnvelope
  refine (fractional_coeff (U := toric F V a) (U' := toric G (labels E L V) a)
    u.toPresentationMap p).trans ?_
  exact congrArg (algebraMap _ _) (RingHom.congr_fun u.toPresentationMap_toRingHom p)
end

section
variable {V W : generators L.base E} {a b : SimplexCategory}

private theorem labels_le (u : V ⟶ W) : labels E L V ≤ labels E L W := leOfHom u

private theorem insertion_square (u : V ⟶ W) (θ : a ⟶ b) :
    (insertion E L W b).comp (substitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ) =
    (substitution G (𝟙 (B)) (labels E L V) (labels E L W)
      (fun _ hv => leOfHom u hv) θ).comp (insertion E L V a) := by
  refine LabelledMap.ext rfl ?_
  change insertIndex E L W b ∘ reindex F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ =
    reindex G (𝟙 (B)) (labels E L V) (labels E L W) (fun _ hv => leOfHom u hv) θ ∘
      insertIndex E L V a
  funext k
  obtain ⟨i | ⟨s,v⟩,rfl⟩ := (indices F V a).surjective k
  · erw [Function.comp_apply, Function.comp_apply, reindex_base, insert_base, insert_base,
      reindex_base]
  · erw [Function.comp_apply, Function.comp_apply, reindex_Y, insert_moving, insert_moving,
      reindex_Y]
    rfl

theorem insertStage_natural (u : V ⟶ W) (θ : a ⟶ b) :
    envelopeMap F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ ≫ insertStage E L W b =
    insertStage E L V a ≫ envelopeMap G (𝟙 (B)) (labels E L V) (labels E L W)
      (fun _ hv => leOfHom u hv) θ := by
  have hs := congrArg LabelledMap.toPresentationMap (insertion_square E L u θ)
  rw [LabelledMap.toPresentationMap_comp, LabelledMap.toPresentationMap_comp] at hs
  let f := substitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ
  let g := substitution G (𝟙 (B)) (labels E L V) (labels E L W)
    (fun _ hv => leOfHom u hv) θ
  refine (habiroEnvelopeMap_comp (U := toric F V a) (V := toric F W b)
    (W := toric G (labels E L W) b) f.toPresentationMap
      (insertion E L W b).toPresentationMap).symm.trans ?_
  refine Eq.trans ?_ (habiroEnvelopeMap_comp (U := toric F V a)
    (V := toric G (labels E L V) a) (W := toric G (labels E L W) b)
      (insertion E L V a).toPresentationMap g.toPresentationMap)
  exact congrArg (fun t => habiroEnvelopeMap (U := toric F V a)
    (V := toric G (labels E L W) b) t) hs

end

/-- At each finite choice of moving labels the inclusion is cosimplicial. -/
@[expose] def insertDiagram (V : generators F E) : stage F V ⟶ stage G (labels E L V) where
  app := insertStage E L V
  naturality _ _ θ := insertStage_natural E L (𝟙 V) θ

private def insertCocone : Cocone (stages F E) where
  pt := nerve G (B)
  ι :=
    { app := fun V => insertDiagram E L V ≫ RelativeNerve.inclusion G (labels E L V)
      naturality := by
        intro V W u
        let v := homOfLE (labels_le E L u)
        have h : (stages F E).map u ≫ insertDiagram E L W =
            insertDiagram E L V ≫ (stages G (B)).map v := by
          apply NatTrans.ext
          funext a
          exact insertStage_natural E L u (𝟙 a)
        erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc, h, Category.assoc]
        exact congrArg (insertDiagram E L V ≫ ·) (transition_inclusion G v) }

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The original relative
nerve maps to the common chart before expansion. -/
def insertNerve : nerve F E ⟶ nerve G (B) :=
  colimit.desc (stages F E) (insertCocone E L)

theorem inclusion_insertNerve (V : generators F E) :
    RelativeNerve.inclusion F V ≫ insertNerve E L =
      insertDiagram E L V ≫ RelativeNerve.inclusion G (labels E L V) :=
  colimit.ι_desc (insertCocone E L) V

end Masullo.ADII.Scholze.RelativeTotal.Framed
