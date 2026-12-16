module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Filtered
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Taylor

/-! Complete I.3.5.5.1. Every finite set of moving generators can
be enlarged to contain the values of all the fibre coordinates. -/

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
local notation "k[" V "," a "]" => (SimplexCategory.len a + 1) * Finset.card (Subtype.val V)

open ToricPresentation MvPolynomial

section
variable (V : generators L.base E) (a : SimplexCategory)

local notation "U" => toric F V a
local notation "W" => toric G (labels E L V) a
local notation "b" => insertIndex E L V a
local notation "θ" => RelEmbedding.trans (Fin.natAddOrderEmb d (m := e)) (Fin.castAddOrderEmb k[V,a])

private theorem insert_injective : Function.Injective (b) := by
  intro s t h
  apply (indices F V a).symm.injective
  apply (Fin.castAdd_injective d e).sumMap Function.injective_id
  exact (indices G (labels E L V) a).injective h

private theorem insert_cover (x : Fin (d+e+k[V,a])) :
    x ∈ Set.range (b) ∨ x ∈ Set.range (θ) := by
  obtain ⟨i|⟨j,v⟩,rfl⟩ := (indices G (labels E L V) a).surjective x
  · obtain ⟨i|i,rfl⟩ := (finSumFinEquiv (m := d) (n := e)).surjective i
    · exact .inl ⟨_,insert_base E L V a i⟩
    · exact .inr ⟨i,rfl⟩
  · exact .inl ⟨_,insert_moving E L V a j v⟩

private theorem insert_eval (i : Fin (d+k[V,a])) :
    (W).ε (X ((b) i)) = (U).ε (X i) := by
  have he := (insertion E L V a).eval_eq i
  change Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.id ℤ E.obj)
    ((U).ε (X i)) = _ at he
  rw [Algebra.TensorProduct.map_id, AlgHom.id_apply] at he
  exact he.symm

private theorem moving_eval (j : Fin e) (hj : L.y (X j) ∈ V.val) :
    (U).ε (X (indices F V a (.inr (0,⟨_,hj⟩)))) = (W).ε (X ((θ) j)) := by
  have he := evaluation_base G (labels E L V) a (Fin.natAdd d j)
  rw [basePolynomial, MvPolynomial.rename_X] at he
  have hy : baseValue G (B) (Fin.natAdd d j) = L.y (X j) := by
    change MvPolynomial.aeval L.coords (X (Fin.natAdd d j)) = _
    rw [MvPolynomial.aeval_X, RelFrame.coords, Fin.append_right]
  rw [toric_eval, toric_eval]
  rw [hy] at he
  exact (evaluation_Y F V a 0 ⟨_,hj⟩).trans he.symm

private theorem fold_exists (hV : ∀ j, L.y (X j) ∈ V.val) (x : Fin (d+e+k[V,a])) :
    ∃ i, (U).ε (X i) = (W).ε (X x) ∧ ∀ t, (b) t = x → i = t := by
  rcases insert_cover E L V a x with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact ⟨i,(insert_eval E L V a i).symm,fun t ht => insert_injective E L V a ht.symm⟩
  · exact ⟨_,moving_eval E L V a j (hV j),
      fun t ht => False.elim (insert_avoids E L V a j t ht)⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. With the fibre values
among the moving coordinates, retraction onto the zeroth vertex gives
the finite presentation calculation in every simplex. -/
theorem stage_exact (hV : ∀ j, L.y (X j) ∈ V.val) : stageTest E L a V := by
  choose c hc using fold_exists E L V a hV
  exact selected_habiro (U) (W) (θ) (b) c (insert_eval E L V a) (fun x => (hc x).1)
    (fun i => (hc _).2 i rfl) (fun i j => insert_avoids E L V a j i)
    (insert_cover E L V a) (insertion E L V a).toPresentationMap
    (insertion E L V a).toPresentationMap_toRingHom

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The stages satisfying
the fibre calculation are cofinal in the relative nerve. -/
theorem cofinal_exact (a : SimplexCategory) (V : generators F E) :
    ∃ Z : generators F E, V ≤ Z ∧ stageTest E L a Z := by
  classical
  let t := V.val ∪ Finset.univ.image fun j => L.y (X j)
  have hV : V.val ⊆ t := Finset.subset_union_left
  have ht : Algebra.adjoin ℤ (Set.range (baseValue F E) ∪ (t : Set E.obj)) = ⊤ := by
    apply top_unique
    refine V.property.ge.trans (Algebra.adjoin_mono ?_)
    exact Set.union_subset_union (Set.Subset.refl _) hV
  exact ⟨⟨t,ht⟩,hV,stage_exact E L _ a (fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩

end Masullo.ADII.Scholze.RelativeTotal.Framed
