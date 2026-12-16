module

public import Masullo.AppendixA.Relative.Construction.Renaming

/-! The recursive formula for the Alexander–Whitney cup product. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory AlgebraicTopology SimplexCategory
open scoped Simplicial

variable {B : Type} [CommRing B] (X : CosimplicialObject (CommAlgCat.{0} B))
variable {p q n : ℕ}

/-- Cup along the contiguous front and back faces of a simplex. -/
@[expose] def cup (h : p+q=n) (x : X.obj ⦋p⦌) (y : X.obj ⦋q⦌) : X.obj ⦋n⦌ :=
  (X.map (front h)).hom x * (X.map (back h)).hom y

theorem back_head (q : ℕ) : back (show 0+q=q from zero_add q) = 𝟙 ⦋q⦌ := by
  ext k : 3
  apply Fin.ext
  exact Nat.zero_add k.val

theorem cup_first (h : p+q=n) (x : X.obj ⦋p⦌) (y : X.obj ⦋q⦌) :
    cup X (show p+1+q=n+1 by omega) (X.δ 0 x) y = X.δ 0 (cup X h x y) := by
  unfold cup
  change (X.map _).hom ((X.map (δ 0)).hom x) * _ = (X.map (δ 0)).hom (_ * _)
  rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← CommAlgCat.hom_comp, ← CommAlgCat.hom_comp, ← CommAlgCat.hom_comp,
    ← X.map_comp, ← X.map_comp, ← X.map_comp]
  have he : front h ≫ δ 0 = δ 0 ≫ front (show p+1+q=n+1 by omega) := front_left h 0
  have he' : back h ≫ δ 0 = back (show p+1+q=n+1 by omega) := back_left h 0
  rw [he, he']

end Masullo.ADI.Scholze.Construction.AW
