module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherCech

/-! Complete II.3.8.4.1. The obstruction to a relative lift dies on Čech total
complexes when it dies on the cover and lower degrees are settled. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
universe u

open CategoryTheory Limits Generic
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe v

variable {W : Type (u+1)} [Category.{u} W] [HasColimits W]
    {F G : W ⥤ CochainComplex AddCommGrpCat.{v} ℕ} (f : F ⟶ G)

/-- For a pair admitting a primitive on a cover, a primitive exists
on its total complex under the lower-degree inductive hypotheses. -/
public theorem solved_total (a : Arrow W) (n : ℕ)
    (hinj : ∀ R, ∀ w : (F.obj R).X 0, (F.obj R).d 0 1 w = 0 →
      (f.app R).f 0 w = 0 → w = 0)
    (lower : ∀ R j, j < n → ∀ (s : (F.obj R).X (j+1)) (t : (G.obj R).X j),
      (F.obj R).d (j+1) (j+2) s = 0 →
      (f.app R).f (j+1) s = (G.obj R).d j (j+1) t →
      ∃ w : (F.obj R).X j, (F.obj R).d j (j+1) w = s ∧ ∃ z : (G.obj R).X (j-1),
        (f.app R).f j w = t + (G.obj R).d (j-1) j z)
    (x : (F.obj a.left).X (n+1)) (y : (G.obj a.left).X n) (h : Solved f a.hom n x y) :
    ∃ u : ((totalCochains _).obj (a.cechConerve ⋙ F)).X n,
      ((totalCochains _).obj (a.cechConerve ⋙ F)).d n (n+1) u =
        (totalAugmentation (aug F a)).f (n+1) x ∧
      ∃ v : ((totalCochains _).obj (a.cechConerve ⋙ G)).X (n-1),
        ((totalCochains _).map (Functor.whiskerLeft a.cechConerve f)).f n u =
          (totalAugmentation (aug G a)).f n y +
          ((totalCochains _).obj (a.cechConerve ⋙ G)).d (n-1) n v :=
  on_total (aug F a) (aug G a) (Functor.whiskerLeft a.cechConerve f) n
    (fun i ↦ hinj (a.cechConerve.obj ⦋i⦌)) (fun i ↦ lower (a.cechConerve.obj ⦋i⦌))
    x y (vertex f a n x y h)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
