module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherSplice

/-! Complete II.3.8.4.1. Elimination of successive Čech columns. Only lower
cohomological degrees are used after solving the first restriction. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
universe u

open CategoryTheory HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

variable {B C : HomologicalComplex₂ AddCommGrpCat.{u} upN upN}

private theorem hh (B : HomologicalComplex₂ AddCommGrpCat.{u} upN upN)
    (p q : ℕ) (u : (B.X p).X q) :
    (B.d (p+1) (p+2)).f q ((B.d p (p+1)).f q u) = 0 :=
  DFunLike.congr_fun (congrArg (fun m ↦ AddCommGrpCat.Hom.hom (m.f q))
    (B.d_comp_d p (p+1) (p+2))) u

private theorem hd (B : HomologicalComplex₂ AddCommGrpCat.{u} upN upN)
    (p q : ℕ) (u : (B.X p).X q) :
    (B.X (p+1)).d q (q+1) ((B.d p (p+1)).f q u) =
      (B.d p (p+1)).f (q+1) ((B.X p).d q (q+1) u) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((B.d p (p+1)).comm q (q+1))) u

private theorem hg (g : B ⟶ C) (p q : ℕ) (u : (B.X p).X q) :
    (g.f (p+1)).f q ((B.d p (p+1)).f q u) =
      (C.d p (p+1)).f q ((g.f p).f q u) :=
  DFunLike.congr_fun (congrArg (fun m ↦ AddCommGrpCat.Hom.hom (m.f q))
    (g.comm p (p+1)).symm) u

/-- At the bottom of a diagonal the remaining horizontal obstruction
vanishes by injectivity on zero cycles. -/
public theorem last (g : B ⟶ C) {p n : ℕ} (h : p+0 = n)
    (hinj : ∀ w : (B.X (p+1)).X 0, (B.X (p+1)).d 0 1 w = 0 →
      (g.f (p+1)).f 0 w = 0 → w = 0)
    (x : (B.X p).X 1) (y : (C.X p).X 0)
    (hx : (B.d p (p+1)).f 1 x = 0) (hy : (C.d p (p+1)).f 0 y = 0)
    (u : (B.X p).X 0) (hu : (B.X p).d 0 1 u = x) (hv : (g.f p).f 0 u = y) :
    Filled g h x y := by
  have hz := hinj ((B.d p (p+1)).f 0 u)
    (by rw [hd, hu, hx]) (by rw [hg, hv, hy])
  refine ⟨put B h u, ?_, 0, ?_⟩
  · rw [put_d, hz, map_zero, zero_add, hu]
  · rw [put_map, hv, map_zero, add_zero]

/-- Solve a relative cocycle supported on one column. The initial vertical
solution is supplied only for this pair. Each move to the right reduces
the required vertical lifting degree by one. -/
public theorem fill (g : B ⟶ C) {p q n : ℕ} (h : p+q = n)
    (hinj : ∀ i, ∀ w : (B.X i).X 0, (B.X i).d 0 1 w = 0 →
      (g.f i).f 0 w = 0 → w = 0)
    (lower : ∀ i j, j < q → ∀ (a : (B.X i).X (j+1)) (b : (C.X i).X j),
      (B.X i).d (j+1) (j+2) a = 0 → (g.f i).f (j+1) a = (C.X i).d j (j+1) b →
      ∃ w : (B.X i).X j, (B.X i).d j (j+1) w = a ∧ ∃ z : (C.X i).X (j-1),
        (g.f i).f j w = b + (C.X i).d (j-1) j z)
    (x : (B.X p).X (q+1)) (y : (C.X p).X q)
    (hx : (B.d p (p+1)).f (q+1) x = 0) (hy : (C.d p (p+1)).f q y = 0)
    (u : (B.X p).X q) (hu : (B.X p).d q (q+1) u = x)
    (v : (C.X p).X (q-1)) (hv : (g.f p).f q u = y + (C.X p).d (q-1) q v) :
    Filled g h x y := by
  induction q generalizing p with
  | zero =>
    rw [(C.X p).shape 0 0 (by decide), AddCommGrpCat.zero_apply, add_zero] at hv
    exact last g h (hinj _) x y hx hy u hu hv
  | succ q ih =>
    change (C.X p).X q at v
    apply splice g h u v hu hv
    obtain ⟨w, hw, z, hz⟩ := lower (p+1) q (Nat.lt_succ_self _)
      ((B.d p (p+1)).f (q+1) u) ((C.d p (p+1)).f q v)
      (by rw [hd, hu, hx]) (by rw [hg, hv, map_add, hy, zero_add, hd]; rfl)
    exact ih (by omega) (fun i j hj ↦ lower i j (Nat.lt_succ_of_lt hj)) _ _
      (hh B p _ u) (hh C p _ v) w hw z hz

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
