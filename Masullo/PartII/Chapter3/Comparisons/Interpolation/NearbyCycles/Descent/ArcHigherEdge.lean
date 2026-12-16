module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherFill

/-! Complete II.3.8.4.1. A primitive on the first restriction gives one for the
augmented pair on total complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
universe u

open CategoryTheory HomologicalComplex₂ AlgebraicTopology Generic
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

variable {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    {D E : SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u} ℕ}
    (a : (Functor.const SimplexCategory).obj K ⟶ D)
    (b : (Functor.const SimplexCategory).obj L ⟶ E) (g : D ⟶ E)

private theorem closed (q : ℕ) (x : K.X q) :
    ((doubleComplex D).d 0 1).f q ((a.app ⦋0⦌).f q x) = 0 := by
  have e := (rowAugmentation a q).comm 0 1
  rw [rowAugmentation_f_zero, HomologicalComplex.single_obj_d, Limits.zero_comp] at e
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x

/-- A relative primitive for one pair after restriction to cosimplicial
degree zero extends to the simple complex if the map has the lifting
property at lower degrees and is injective on zero cycles everywhere. -/
public theorem on_total (n : ℕ)
    (hinj : ∀ i, ∀ w : (D.obj ⦋i⦌).X 0, (D.obj ⦋i⦌).d 0 1 w = 0 →
      (g.app ⦋i⦌).f 0 w = 0 → w = 0)
    (lower : ∀ i j, j < n → ∀ (s : (D.obj ⦋i⦌).X (j+1)) (t : (E.obj ⦋i⦌).X j),
      (D.obj ⦋i⦌).d (j+1) (j+2) s = 0 →
      (g.app ⦋i⦌).f (j+1) s = (E.obj ⦋i⦌).d j (j+1) t →
      ∃ w : (D.obj ⦋i⦌).X j, (D.obj ⦋i⦌).d j (j+1) w = s ∧ ∃ z : (E.obj ⦋i⦌).X (j-1),
        (g.app ⦋i⦌).f j w = t + (E.obj ⦋i⦌).d (j-1) j z)
    (x : K.X (n+1)) (y : L.X n)
    (h : ∃ u : (D.obj ⦋0⦌).X n, (D.obj ⦋0⦌).d n (n+1) u = (a.app ⦋0⦌).f (n+1) x ∧
      ∃ v : (E.obj ⦋0⦌).X (n-1),
        (g.app ⦋0⦌).f n u = (b.app ⦋0⦌).f n y + (E.obj ⦋0⦌).d (n-1) n v) :
    ∃ u : ((totalCochains _).obj D).X n,
      ((totalCochains _).obj D).d n (n+1) u = (totalAugmentation a).f (n+1) x ∧
      ∃ v : ((totalCochains _).obj E).X (n-1),
        ((totalCochains _).map g).f n u = (totalAugmentation b).f n y +
          ((totalCochains _).obj E).d (n-1) n v := by
  obtain ⟨u, hu, v, hv⟩ := h
  let m : doubleComplex D ⟶ doubleComplex E := (alternatingCofaceMapComplex _).map g
  have h' := fill m (Nat.zero_add n) hinj lower _ _ (closed a (n+1) x) (closed b n y)
    u hu v hv
  unfold Filled at h'
  rw [pow_zero, one_smul] at h'
  rw [totalAugmentation_f, totalAugmentation_f]
  exact h'

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
