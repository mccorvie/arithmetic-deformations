module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestSections
public import Mathlib.CategoryTheory.Abelian.Injective.Basic

/-! Complete II.3.8.4.1. Apply Hom into an injective object to
the augmentation of any simplicial resolution. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u

open HomologicalComplex
variable {B : Type*} [Category.{u} B] [Abelian B] (J : B)

/-- Apply additive Yoneda to the opposite of a nonnegative chain complex. -/
@[expose] public def dual (K : ChainComplex B ℕ) : CochainComplex AddCommGrpCat.{u} ℕ :=
  ((preadditiveYoneda.obj J).mapHomologicalComplex _).obj K.op

/-- The map on cochains induced by a chain map. -/
@[expose] public def dualMap {K L : ChainComplex B ℕ} (f : K ⟶ L) : dual J L ⟶ dual J K :=
  ((preadditiveYoneda.obj J).mapHomologicalComplex _).map ((opFunctor _ _).map f.op)

/-- A quasi-isomorphism remains a quasi-isomorphism under Hom into J. -/
public theorem dual_quasiIso [Injective J] {K L : ChainComplex B ℕ} (f : K ⟶ L)
    [QuasiIso f] : QuasiIso (dualMap J f) := by
  have : (preadditiveYoneda.obj J).PreservesHomology := by
    change (preadditiveYonedaObj J ⋙ forget₂ _ AddCommGrpCat.{u}).PreservesHomology
    infer_instance
  exact quasiIso_map_of_preservesHomology ((opFunctor _ _).map f.op) (preadditiveYoneda.obj J)

private theorem dual_single_zero (X : B) (n : ℕ) (hn : n ≠ 0) :
    IsZero ((dual J ((ChainComplex.single₀ B).obj X)).X n) :=
  (preadditiveYoneda.obj J).map_isZero
    (isZero_single_obj_X (.down ℕ) 0 X n hn).op

/-- In degree zero Hom from the single complex is ordinary Hom. -/
public def dualSingle {A : AddCommGrpCat.{u}} {X : B}
    (e : A ≅ (preadditiveYoneda.obj J).obj (op X)) :
    (CochainComplex.single₀ _).obj A ≅ dual J ((ChainComplex.single₀ B).obj X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ match n with
    | 0 => e
    | n+1 => (isZero_single_obj_X (.up ℕ) 0 A _ (Nat.succ_ne_zero n)).iso
        (dual_single_zero J X _ (Nat.succ_ne_zero n))) (by
      rintro i _ rfl
      exact (dual_single_zero J X (i+1) (Nat.succ_ne_zero i)).eq_of_tgt _ _)

/-- Degree-zero compatibility of the preceding identification. -/
public theorem dualSingle_zero {A : AddCommGrpCat.{u}} {X : B}
    (e : A ≅ (preadditiveYoneda.obj J).obj (op X)) :
    (dualSingle J e).hom.f 0 = e.hom := by rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
