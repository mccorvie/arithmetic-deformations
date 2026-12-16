module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherColumn

/-! Complete II.3.8.4.1. Combining primitives on adjacent columns of the Čech
complex, with the alternating vertical signs. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
universe u

open CategoryTheory HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

variable {B C : HomologicalComplex₂ AddCommGrpCat.{u} upN upN}

private theorem sign_twice {A : Type*} [AddCommGroup A] (p : ℕ) (a : A) :
    (-1 : ℤ)^p • ((-1 : ℤ)^p • a) = a := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

private theorem adj_sign {A : Type*} [AddCommGroup A] (p : ℕ) (a : A) :
    (-1 : ℤ)^p • ((-1 : ℤ)^(p+1) • a) = -a := by
  rw [pow_succ, mul_neg_one, neg_smul, smul_neg, sign_twice]

/-- The two equations for a relative primitive in the total complex.
The sign on the first datum accounts for the vertical differential. -/
@[expose] public def Filled (g : B ⟶ C) {p q n : ℕ} (h : p+q = n)
    (x : (B.X p).X (q+1)) (y : (C.X p).X q) : Prop :=
  ∃ u : (B.total upN).X n, (B.total upN).d n (n+1) u =
    (-1 : ℤ)^p • put B (show p+(q+1) = n+1 by omega) x ∧
    ∃ v : (C.total upN).X (n-1),
      (total.map g upN).f n u = put C h y + (C.total upN).d (n-1) n v

/-- A vertical primitive can be corrected by solving the same problem
for the horizontal images one step to the right. -/
public theorem splice (g : B ⟶ C) {p q n : ℕ} (h : p+(q+1) = n)
    {x : (B.X p).X (q+2)} {y : (C.X p).X (q+1)}
    (u : (B.X p).X (q+1)) (v : (C.X p).X q)
    (hu : (B.X p).d (q+1) (q+2) u = x)
    (hv : (g.f p).f (q+1) u = y + (C.X p).d q (q+1) v)
    (hr : Filled g (show p+1+q = n by omega)
      ((B.d p (p+1)).f (q+1) u) ((C.d p (p+1)).f q v)) : Filled g h x y := by
  subst n
  unfold Filled at hr ⊢
  rw [show p + (q+1) - 1 = p + q by omega] at hr ⊢
  obtain ⟨w, hw, z, hz⟩ := hr
  refine ⟨put B (p := p) (q := q+1) rfl u + (-1 : ℤ)^p • w, ?_, (-1 : ℤ)^p • (put C (p := p) (q := q) rfl v + z), ?_⟩
  · rw [map_add, map_zsmul, put_d, hu, hw, adj_sign]
    abel
  · rw [map_add, map_zsmul, put_map, hv, map_add, hz, map_zsmul, map_add]
    erw [put_d C (p := p) (q := q) rfl v]
    rw [smul_add, smul_add, smul_add, sign_twice]
    abel

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcHigher
