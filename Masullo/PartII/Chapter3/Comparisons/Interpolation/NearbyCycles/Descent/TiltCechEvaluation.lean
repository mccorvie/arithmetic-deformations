module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechComplex

/-! Complete II.3.8.4.1. Pointwise computation and naturality of
the Čech coboundary. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

variable {A B : C ⥤ AddCommGrpCat.{u+1}}

/-- Compute the differential before taking any cohomology. -/
public theorem PowersOf.diff_apply (A : C ⥤ AddCommGrpCat.{u+1}) (n : ℕ)
    (x : A.obj (D.obj n)) :
    D.diff A n x = ∑ i, (-1 : ℤ)^i.val • A.map (D.face n i) x := by
  simp only [diff, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]

/-- A natural transformation commutes with the Čech differential. -/
public theorem PowersOf.diff_map (v : A ⟶ B) (n : ℕ) (x : A.obj (D.obj n)) :
    v.app (D.obj (n+1)) (D.diff A n x) = D.diff B n (v.app (D.obj n) x) := by
  rw [D.diff_apply, D.diff_apply]
  change (v.app _).hom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^i.val • ·) (ConcreteCategory.congr_hom (v.naturality (D.face n i)) x)

private def ev (A : C ⥤ AddCommGrpCat.{u+1}) {Z T : C} (t : Z ⟶ T) :
    (families A).obj Z →+ A.obj T where
  toFun w := w T t
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluate an alternating sum of families at one index. -/
public theorem PowersOf.families_apply (A : C ⥤ AddCommGrpCat.{u+1}) (n : ℕ)
    (w : (families A).obj (D.obj n)) (T : C) (t : D.obj (n+1) ⟶ T) :
    D.diff (families A) n w T t = ∑ i, (-1 : ℤ)^i.val • w T (D.face n i ≫ t) := by
  change ev A t (D.diff (families A) n w) = _
  rw [D.diff_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
