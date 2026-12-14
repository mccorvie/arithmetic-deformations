module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Core
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.PartI.Chapter1.TaylorModel.Totalization.OrdinalContractions_Imports

/-! Theorem I.1.6.4.3, p. 46. The two ordinal sum inclusions
in the resolution used by `limit_family_of_ordinalSum` admit strict retractions.
On alternating cochains the reverse composites are homotopic to the identity.
The simplicial parameter selects a segment of the varying block to collapse
onto the adjacent vertex of the fixed block. -/

public section
noncomputable section
namespace Masullo.ADII.Higher

open CategoryTheory AlgebraicTopology SimplexCategory
open scoped Simplicial
local notation "Δ" => SimplexCategory

section Blocks

variable {m n k : Δ}

/-- Concatenate two monotone maps whose images are ordered across the cut. -/
private def glue (f : m ⟶ k) (g : n ⟶ k)
    (h : ∀ i j, f.toOrderHom i ≤ g.toOrderHom j) : (ordinalSum.obj m).obj n ⟶ k := by
  have hlen : ((ordinalSum.obj m).obj n).len = m.len + n.len + 1 := by rw [ordinalSum_obj]
  refine Hom.mk ⟨fun i => if hi : i.val < m.len + 1 then f.toOrderHom ⟨i.val, hi⟩
    else g.toOrderHom ⟨i.val - (m.len + 1), by omega⟩, ?_⟩
  intro i j hij
  dsimp only
  split <;> split
  · exact f.toOrderHom.monotone hij
  · apply h
  · omega
  · exact g.toOrderHom.monotone (Nat.sub_le_sub_right hij _)

private lemma comp_apply (f : m ⟶ n) (g : n ⟶ k) (i) :
    (f ≫ g).toOrderHom i = g.toOrderHom (f.toOrderHom i) := rfl

private lemma glue_apply (f : m ⟶ k) (g : n ⟶ k) (h) (i) :
    (glue f g h).toOrderHom i =
      if hi : i.val < m.len + 1 then f.toOrderHom ⟨i.val, hi⟩
      else g.toOrderHom ⟨i.val - (m.len + 1), by
        have : ((ordinalSum.obj m).obj n).len = m.len + n.len + 1 := by rw [ordinalSum_obj]
        omega⟩ := rfl

private lemma first_glue (f : m ⟶ k) (g : n ⟶ k) (h) :
    firstBlock m n ≫ glue f g h = f := by
  ext i : 3
  rw [comp_apply, glue_apply, dite_eq_left (by rw [firstBlock_val]; exact i.isLt)]
  exact congrArg f.toOrderHom (Fin.ext (firstBlock_val m n i))

private lemma second_glue (f : m ⟶ k) (g : n ⟶ k) (h) :
    secondBlock m n ≫ glue f g h = g := by
  ext i : 3
  rw [comp_apply, glue_apply, dite_eq_right (by rw [secondBlock_val]; omega)]
  apply congrArg g.toOrderHom
  apply Fin.ext
  dsimp only
  rw [secondBlock_val, Nat.add_sub_cancel_left]

private lemma blocks_le (m n : Δ) (i j) :
    (firstBlock m n).toOrderHom i ≤ (secondBlock m n).toOrderHom j := by
  rw [Fin.le_def, firstBlock_val, secondBlock_val]
  omega

private lemma first_row (m : Δ) (f : n ⟶ k) :
    firstBlock m n ≫ (ordinalSum.obj m).map f = firstBlock m k := by
  simpa only [ordinalSum.map_id m, NatTrans.id_app, Category.id_comp] using firstBlock_map (𝟙 m) f

private lemma second_row (m : Δ) (f : n ⟶ k) :
    secondBlock m n ≫ (ordinalSum.obj m).map f = f ≫ secondBlock m k := by
  simpa only [ordinalSum.map_id m, NatTrans.id_app, Category.id_comp] using secondBlock_map (𝟙 m) f

private lemma first_col (m : Δ) (f : n ⟶ k) :
    firstBlock n m ≫ (ordinalSum.map f).app m = f ≫ firstBlock k m := by
  simpa only [(ordinalSum.obj k).map_id m, Category.comp_id] using firstBlock_map f (𝟙 m)

private lemma second_col (m : Δ) (f : n ⟶ k) :
    secondBlock n m ≫ (ordinalSum.map f).app m = secondBlock k m := by
  simpa only [(ordinalSum.obj k).map_id m, Category.comp_id, Category.id_comp] using
    secondBlock_map f (𝟙 m)

end Blocks

section Collapses

variable {n k : Δ}

private def frontCollapse (m n : Δ) : (ordinalSum.obj m).obj n ⟶ m :=
  glue (𝟙 m) (SimplexCategory.const n m (Fin.last m.len)) (by
    intro i j
    rw [const_apply, id_toOrderHom]
    exact Fin.le_last i)

private def backCollapse (m n : Δ) : (ordinalSum.obj m).obj n ⟶ n :=
  glue (SimplexCategory.const m n 0) (𝟙 n) (by
    intro i j
    rw [const_apply, id_toOrderHom]
    exact Fin.zero_le j)

private lemma frontCollapse_natural (m : Δ) (f : n ⟶ k) :
    (ordinalSum.obj m).map f ≫ frontCollapse m k = frontCollapse m n := by
  apply ordinalSum_hom_ext
  · rw [← Category.assoc, first_row, frontCollapse, frontCollapse, first_glue, first_glue]
  · rw [← Category.assoc, second_row, Category.assoc, frontCollapse, frontCollapse,
      second_glue, second_glue]
    rfl

private lemma backCollapse_natural (m : Δ) (f : n ⟶ k) :
    (ordinalSum.map f).app m ≫ backCollapse k m = backCollapse n m := by
  apply ordinalSum_hom_ext
  · rw [← Category.assoc, first_col, Category.assoc, backCollapse, backCollapse,
      first_glue, first_glue]
    rfl
  · rw [← Category.assoc, second_col, backCollapse, backCollapse, second_glue, second_glue]

end Collapses

variable {C : Type*} [Category* C] (X : Δ ⥤ C) (m : Δ)

/-- Retract a row by sending the entire second block to the last vertex of the first. -/
def frontRowRetraction : ordinalSum.obj m ⋙ X ⟶ (Functor.const Δ).obj (X.obj m) where
  app n := X.map (frontCollapse m n)
  naturality n k f := by
    change X.map ((ordinalSum.obj m).map f) ≫ X.map (frontCollapse m k) =
      X.map (frontCollapse m n) ≫ 𝟙 _
    rw [← X.map_comp, frontCollapse_natural, Category.comp_id]

/-- Retract a column by sending the entire first block to the first vertex of the second. -/
def backColumnRetraction : ordinalSum.flip.obj m ⋙ X ⟶ (Functor.const Δ).obj (X.obj m) where
  app n := X.map (backCollapse n m)
  naturality n k f := by
    change X.map ((ordinalSum.map f).app m) ≫ X.map (backCollapse k m) =
      X.map (backCollapse n m) ≫ 𝟙 _
    rw [← X.map_comp, backCollapse_natural, Category.comp_id]

/-- The row retraction fixes every vertex of the first block. -/
@[simp] theorem frontRow_retraction :
    frontRow X m ≫ frontRowRetraction X m = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  rw [NatTrans.comp_app, frontRow_app]
  change X.map _ ≫ X.map (frontCollapse m n) = 𝟙 (X.obj m)
  rw [← X.map_comp, frontCollapse, first_glue, X.map_id]

/-- The column retraction fixes every vertex of the second block. -/
@[simp] theorem backColumn_retraction :
    backColumn X m ≫ backColumnRetraction X m = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  rw [NatTrans.comp_app, backColumn_app]
  change X.map _ ≫ X.map (backCollapse n m) = 𝟙 (X.obj m)
  rw [← X.map_comp, backCollapse, second_glue, X.map_id]

section Interpolation

variable {n k l p : Δ}

/-- On the initial segment labelled zero use `a`, and on its complement use `b`.
The pointwise inequality makes the transition monotone. -/
private def interpolate (t : n ⟶ ⦋1⦌) (a b : n ⟶ k)
    (h : ∀ i, a.toOrderHom i ≤ b.toOrderHom i) : n ⟶ k :=
  Hom.mk {
    toFun i := if t.toOrderHom i = 0 then a.toOrderHom i else b.toOrderHom i
    monotone' := by
      intro i j hij
      dsimp only
      split <;> split
      · exact a.toOrderHom.monotone hij
      · exact (h i).trans (b.toOrderHom.monotone hij)
      · rename_i hi hj
        exact (hi (le_antisymm ((t.toOrderHom.monotone hij).trans_eq hj) (Fin.zero_le _))).elim
      · exact b.toOrderHom.monotone hij }

private lemma interpolate_apply (t : n ⟶ ⦋1⦌) (a b : n ⟶ k) (h) (i) :
    (interpolate t a b h).toOrderHom i =
      if t.toOrderHom i = 0 then a.toOrderHom i else b.toOrderHom i := rfl

private lemma interpolate_zero (a b : n ⟶ k) (h) :
    interpolate (SimplexCategory.const n ⦋1⦌ 0) a b h = a := by
  ext i : 3
  rw [interpolate_apply, const_apply, ite_eq_left rfl]

private lemma interpolate_one (a b : n ⟶ k) (h) :
    interpolate (SimplexCategory.const n ⦋1⦌ 1) a b h = b := by
  ext i : 3
  rw [interpolate_apply, const_apply, ite_eq_right (by decide)]

private lemma interpolate_natural {f : n ⟶ l} {g : k ⟶ p} {t : l ⟶ ⦋1⦌}
    {a b : n ⟶ k} {a' b' : l ⟶ p} {h h'}
    (ha : f ≫ a' = a ≫ g) (hb : f ≫ b' = b ≫ g) :
    f ≫ interpolate t a' b' h' = interpolate (f ≫ t) a b h ≫ g := by
  ext i : 3
  rw [comp_apply, comp_apply, interpolate_apply, interpolate_apply, comp_apply]
  split
  · exact congr_toOrderHom_apply ha i
  · exact congr_toOrderHom_apply hb i

end Interpolation

section Paths

variable {n k : Δ}

/-- Keep the first block, and collapse just the zero-labelled initial segment
of the second block onto the last vertex of the first. -/
private def frontPath (t : n ⟶ ⦋1⦌) : (ordinalSum.obj m).obj n ⟶ (ordinalSum.obj m).obj n :=
  glue (firstBlock m n)
    (interpolate t (SimplexCategory.const n m (Fin.last m.len) ≫ firstBlock m n)
      (secondBlock m n) (by
        intro j
        rw [comp_apply, const_apply]
        exact blocks_le m n _ j)) (by
      intro i j
      rw [interpolate_apply, comp_apply, const_apply]
      split
      · exact (firstBlock m n).toOrderHom.monotone (Fin.le_last i)
      · exact blocks_le m n i j)

/-- Keep the second block, and collapse just the one-labelled terminal segment
of the first block onto the first vertex of the second. -/
private def backPath (t : n ⟶ ⦋1⦌) : (ordinalSum.obj n).obj m ⟶ (ordinalSum.obj n).obj m :=
  glue (interpolate t (firstBlock n m) (SimplexCategory.const n m 0 ≫ secondBlock n m) (by
      intro i
      rw [comp_apply, const_apply]
      exact blocks_le n m i _))
    (secondBlock n m) (by
      intro i j
      rw [interpolate_apply, comp_apply, const_apply]
      split
      · exact blocks_le n m i j
      · exact (secondBlock n m).toOrderHom.monotone (Fin.zero_le j))

private lemma frontPath_natural (f : n ⟶ k) (t : k ⟶ ⦋1⦌) :
    (ordinalSum.obj m).map f ≫ frontPath m t =
      frontPath m (f ≫ t) ≫ (ordinalSum.obj m).map f := by
  apply ordinalSum_hom_ext
  · rw [← Category.assoc, first_row, ← Category.assoc, frontPath, frontPath, first_glue,
      first_glue, first_row]
  · rw [← Category.assoc, second_row, Category.assoc, ← Category.assoc (secondBlock m n),
      frontPath, frontPath, second_glue, second_glue]
    apply interpolate_natural
    · rw [Category.assoc, first_row, ← Category.assoc]
      rfl
    · exact (second_row m f).symm

private lemma backPath_natural (f : n ⟶ k) (t : k ⟶ ⦋1⦌) :
    (ordinalSum.map f).app m ≫ backPath m t =
      backPath m (f ≫ t) ≫ (ordinalSum.map f).app m := by
  apply ordinalSum_hom_ext
  · rw [← Category.assoc, first_col, Category.assoc, ← Category.assoc (firstBlock n m),
      backPath, backPath, first_glue, first_glue]
    apply interpolate_natural
    · exact (first_col m f).symm
    · rw [Category.assoc, second_col, ← Category.assoc]
      rfl
  · rw [← Category.assoc, second_col, ← Category.assoc, backPath, backPath, second_glue,
      second_glue, second_col]

private lemma frontPath_zero (n : Δ) :
    frontPath m (SimplexCategory.const n ⦋1⦌ 0) = frontCollapse m n ≫ firstBlock m n := by
  apply ordinalSum_hom_ext
  · rw [frontPath, first_glue, ← Category.assoc, frontCollapse, first_glue, Category.id_comp]
  · rw [frontPath, second_glue, interpolate_zero, ← Category.assoc (secondBlock m n),
      frontCollapse, second_glue]

private lemma frontPath_one (n : Δ) :
    frontPath m (SimplexCategory.const n ⦋1⦌ 1) = 𝟙 _ := by
  apply ordinalSum_hom_ext
  · rw [frontPath, first_glue, Category.comp_id]
  · rw [frontPath, second_glue, interpolate_one, Category.comp_id]

private lemma backPath_zero (n : Δ) :
    backPath m (SimplexCategory.const n ⦋1⦌ 0) = 𝟙 _ := by
  apply ordinalSum_hom_ext
  · rw [backPath, first_glue, interpolate_zero, Category.comp_id]
  · rw [backPath, second_glue, Category.comp_id]

private lemma backPath_one (n : Δ) :
    backPath m (SimplexCategory.const n ⦋1⦌ 1) = backCollapse n m ≫ secondBlock n m := by
  apply ordinalSum_hom_ext
  · rw [backPath, first_glue, interpolate_one, ← Category.assoc (firstBlock n m),
      backCollapse, first_glue]
  · rw [backPath, second_glue, ← Category.assoc, backCollapse, second_glue, Category.id_comp]

end Paths

variable [Preadditive C]

local notation "Alt" => alternatingCofaceMapComplex C

section Alternating

/-- A simplicial family of endomorphisms of the indexing ordinals induces
a homotopy after applying `X` and taking alternating cofaces. -/
private lemma homotopy_of_path (Y : Δ ⥤ Δ) (a b : Y ⋙ X ⟶ Y ⋙ X)
    (path : ∀ {n : Δ}, (n ⟶ ⦋1⦌) → (Y.obj n ⟶ Y.obj n))
    (naturality : ∀ {n k : Δ} (f : n ⟶ k) (t : k ⟶ ⦋1⦌),
      Y.map f ≫ path t = path (f ≫ t) ≫ Y.map f)
    (zero : ∀ n, X.map (path (SimplexCategory.const n ⦋1⦌ 0)) = a.app n)
    (one : ∀ n, X.map (path (SimplexCategory.const n ⦋1⦌ 1)) = b.app n) :
    Nonempty (Homotopy ((Alt).map a) ((Alt).map b)) := by
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨fun _ t => X.map (path (SSet.stdSimplex.objEquiv t)),
    ?_, zero, one⟩
  intro n k f t
  simpa only [X.map_comp] using! congrArg X.map (naturality f (SSet.stdSimplex.objEquiv t))

end Alternating

/-- The row inclusion followed by its retraction is the identity on alternating cochains. -/
theorem frontRow_retraction_alternating :
    (Alt).map (frontRow X m) ≫ (Alt).map (frontRowRetraction X m) = 𝟙 _ := by
  rw [← (Alt).map_comp, frontRow_retraction, (Alt).map_id]

/-- The column inclusion followed by its retraction is the identity on alternating cochains. -/
theorem backColumn_retraction_alternating :
    (Alt).map (backColumn X m) ≫ (Alt).map (backColumnRetraction X m) = 𝟙 _ := by
  rw [← (Alt).map_comp, backColumn_retraction, (Alt).map_id]

/-- The reverse composite on alternating row cochains is homotopic to the identity. -/
def frontRowHomotopy :
    Homotopy ((Alt).map (frontRowRetraction X m) ≫ (Alt).map (frontRow X m)) (𝟙 _) := by
  apply Classical.choice
  rw [← (Alt).map_comp, ← (Alt).map_id]
  refine homotopy_of_path X (ordinalSum.obj m) _ _ (frontPath m) (frontPath_natural m) ?_ ?_
  · intro n
    rw [frontPath_zero, X.map_comp, NatTrans.comp_app, frontRow_app]
    rfl
  · intro n
    rw [frontPath_one]
    exact X.map_id _

/-- The reverse composite on alternating column cochains is homotopic to the identity.
The terminal-segment collapse runs from the identity to the composite, so we
reverse the induced homotopy. -/
def backColumnHomotopy :
    Homotopy ((Alt).map (backColumnRetraction X m) ≫ (Alt).map (backColumn X m)) (𝟙 _) := by
  apply Homotopy.symm
  apply Classical.choice
  rw [← (Alt).map_comp, ← (Alt).map_id]
  refine homotopy_of_path X (ordinalSum.flip.obj m) _ _ (backPath m) (backPath_natural m) ?_ ?_
  · intro n
    rw [backPath_zero]
    exact X.map_id _
  · intro n
    rw [backPath_one, X.map_comp, NatTrans.comp_app, backColumn_app]
    rfl

end Masullo.ADII.Higher
