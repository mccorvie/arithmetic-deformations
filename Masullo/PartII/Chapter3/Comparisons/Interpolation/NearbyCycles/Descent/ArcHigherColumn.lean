module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal
public import Mathlib.Algebra.Category.Grp.Abelian

/-! Complete II.3.8.4.1. Column formulas in the total complex of a first-quadrant
bicomplex of abelian groups. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
universe u

open CategoryTheory HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

variable {B C : HomologicalComplex₂ AddCommGrpCat.{u} upN upN}

/-- Inclusion of a column component on the indicated diagonal. -/
@[expose] public def put (B : HomologicalComplex₂ AddCommGrpCat.{u} upN upN) {p q n : ℕ} (h : p + q = n) :
    (B.X p).X q ⟶ (B.total upN).X n :=
  B.ιTotal upN p q n h

/-- The horizontal contribution has sign one. The vertical one alternates
with the column index. -/
public theorem put_d (B : HomologicalComplex₂ AddCommGrpCat.{u} upN upN) {p q n : ℕ} (h : p + q = n) (u : (B.X p).X q) :
    (B.total upN).d n (n+1) (put B h u) =
      put B (show p+1+q = n+1 by omega) ((B.d p (p+1)).f q u) +
      (-1 : ℤ)^p • put B (show p+(q+1) = n+1 by omega) ((B.X p).d q (q+1) u) := by
  have e : put B h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ put B (show p+1+q = n+1 by omega) +
      ((-1 : ℤˣ)^p) • ((B.X p).d q (q+1) ≫
        put B (show p+(q+1) = n+1 by omega)) := by
    unfold put
    rw [total_d, Preadditive.comp_add, B.ι_D₁, B.ι_D₂,
      B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) (show p+1+q = n+1 by omega),
      B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) (show p+(q+1) = n+1 by omega)]
    exact congrArg (· + _) (one_smul ℤˣ _)
  have he := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) u
  rw [Units.smul_def, Units.val_pow_eq_pow_val] at he
  exact he

/-- A map of total complexes acts column by column. -/
public theorem put_map (g : B ⟶ C) {p q n : ℕ} (h : p + q = n) (u : (B.X p).X q) :
    (total.map g upN).f n (put B h u) = put C h ((g.f p).f q u) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (ιTotal_map B C g upN p q n h)) u

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
